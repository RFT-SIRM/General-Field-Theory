import GeneralFieldTheory.GasketTriangleGeometry
import EvgenyTheorem.EdgeSplit
import EvgenyTheorem.SGStruct
import EvgenyTheorem.FluxSplit
import EvgenyTheorem.GlueCornerGeom

namespace GeneralFieldTheory

open EvgenyTheorem

/-- Every edge of the gasket graph has one of the six lattice directions. -/
theorem EdgeB_direction (m : ℕ) :
    ∀ x y X Y : ℕ, EdgeB m x y X Y = true →
      (X = x + 1 ∧ Y = y) ∨ (x = X + 1 ∧ y = Y) ∨ (X = x ∧ Y = y + 1) ∨
      (x = X ∧ y = Y + 1) ∨ (X = x + 1 ∧ y = Y + 1) ∨ (x = X + 1 ∧ Y = y + 1) := by
  induction m with
  | zero =>
      intro x y X Y h
      simp [EdgeB] at h
      omega
  | succ m ih =>
      intro x y X Y h
      have h' : EdgeB (m + 1) (x, y).1 (x, y).2 (X, Y).1 (X, Y).2 = true := h
      rcases (EdgeB_succ_DABC m (x, y) (X, Y)).1 h' with hA | hB | hC
      · unfold DA at hA
        obtain ⟨_, _, _, _, h5⟩ := hA
        exact ih x y X Y h5
      · unfold DB at hB
        obtain ⟨h1, h2, h3, h4, h5⟩ := hB
        have := ih (x - 2 ^ m) y (X - 2 ^ m) Y h5
        omega
      · unfold DC at hC
        obtain ⟨h1, h2, h3, h4, h5⟩ := hC
        have := ih x (y - 2 ^ m) X (Y - 2 ^ m) h5
        omega

/-- Along an edge the second coordinate changes by at most one. -/
theorem EdgeB_y_step (m : ℕ) {x y X Y : ℕ} (h : EdgeB m x y X Y = true) :
    Y = y ∨ Y = y + 1 ∨ y = Y + 1 := by
  rcases EdgeB_direction m x y X Y h with h | h | h | h | h | h <;> omega

/-- Every horizontal unit edge of the gasket graph is a flux edge. -/
theorem horizontal_edge_flux (m : ℕ) :
    ∀ x y : ℕ, EdgeB m x y (x + 1) y = true →
      ((x, y), (x + 1, y)) ∈ fluxEdges m := by
  induction m with
  | zero =>
      intro x y h
      simp [EdgeB] at h
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx
      subst hy
      have hf : (((0, 0), (1, 0), (0, 1)) : Face) ∈ facesExact 0 := by
        simp [facesExact]
      have hm := mem_flux_of_face hf
      first
        | exact hm
        | simpa [fluxEdge] using hm
  | succ m ih =>
      intro x y h
      have h' : EdgeB (m + 1) (x, y).1 (x, y).2 (x + 1, y).1 (x + 1, y).2 = true := h
      have hne : ((x, y) : Point) ≠ (x + 1, y) := by
        intro h0
        have := congrArg Prod.fst h0
        change x = x + 1 at this
        omega
      rcases (EdgeB_succ_DABC m (x, y) (x + 1, y)).1 h' with hA | hB | hC
      · unfold DA at hA
        obtain ⟨h1, h2, h3, h4, h5⟩ := hA
        have hmem := ih x y h5
        have hs := EdgeB_mem m _ _ _ _ h5
        exact (shiftA_mem_fluxEdges_succ_iff
          ((mem_vertexOrder_iff m (x, y)).2 hs.1)
          ((mem_vertexOrder_iff m (x + 1, y)).2 hs.2) hne).2 hmem
      · unfold DB at hB
        obtain ⟨h1, h2, h3, h4, h5⟩ := hB
        have e : x + 1 - 2 ^ m = x - 2 ^ m + 1 := by omega
        have h5' : EdgeB m (x - 2 ^ m) y (x + 1 - 2 ^ m) y = true := h5
        rw [e] at h5'
        have hmem := ih (x - 2 ^ m) y h5'
        have hs := EdgeB_mem m _ _ _ _ h5'
        have hne' : ((x - 2 ^ m, y) : Point) ≠ (x - 2 ^ m + 1, y) := by
          intro h0
          have := congrArg Prod.fst h0
          change x - 2 ^ m = x - 2 ^ m + 1 at this
          omega
        have heq : shiftEdge (2 ^ m) 1 0 ((x - 2 ^ m, y), (x - 2 ^ m + 1, y)) =
            ((x, y), (x + 1, y)) := by
          apply Prod.ext
          · apply Prod.ext
            · change x - 2 ^ m + 1 * 2 ^ m = x
              omega
            · change y + 0 * 2 ^ m = y
              omega
          · apply Prod.ext
            · change x - 2 ^ m + 1 + 1 * 2 ^ m = x + 1
              omega
            · change y + 0 * 2 ^ m = y
              omega
        rw [← heq]
        exact (shiftB_mem_fluxEdges_succ_iff
          ((mem_vertexOrder_iff m (x - 2 ^ m, y)).2 hs.1)
          ((mem_vertexOrder_iff m (x - 2 ^ m + 1, y)).2 hs.2) hne').2 hmem
      · unfold DC at hC
        obtain ⟨h1, h2, h3, h4, h5⟩ := hC
        have hmem := ih x (y - 2 ^ m) h5
        have hs := EdgeB_mem m _ _ _ _ h5
        have hne' : ((x, y - 2 ^ m) : Point) ≠ (x + 1, y - 2 ^ m) := by
          intro h0
          have := congrArg Prod.fst h0
          change x = x + 1 at this
          omega
        have heq : shiftEdge (2 ^ m) 0 1 ((x, y - 2 ^ m), (x + 1, y - 2 ^ m)) =
            ((x, y), (x + 1, y)) := by
          apply Prod.ext
          · apply Prod.ext
            · change x + 0 * 2 ^ m = x
              omega
            · change y - 2 ^ m + 1 * 2 ^ m = y
              omega
          · apply Prod.ext
            · change x + 1 + 0 * 2 ^ m = x + 1
              omega
            · change y - 2 ^ m + 1 * 2 ^ m = y
              omega
        rw [← heq]
        exact (shiftC_mem_fluxEdges_succ_iff
          ((mem_vertexOrder_iff m (x, y - 2 ^ m)).2 hs.1)
          ((mem_vertexOrder_iff m (x + 1, y - 2 ^ m)).2 hs.2) hne').2 hmem

theorem isFluxPair_of_horizontal (m : ℕ) {a b : Point}
    (h : EdgeB m a.1 a.2 b.1 b.2 = true) (hh : a.1 + 1 = b.1 ∧ a.2 = b.2) :
    IsFluxPair m a b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨h1, h2⟩ := hh
  change a1 + 1 = b1 at h1
  change a2 = b2 at h2
  subst h1
  subst h2
  left
  exact horizontal_edge_flux m a1 a2 h

/-- Existence part of Statement T: every triangle contains a flux edge. -/
theorem triangle_has_flux_pair {m : ℕ} {p q r : Point}
    (hpq : EdgeB m p.1 p.2 q.1 q.2 = true)
    (hqr : EdgeB m q.1 q.2 r.1 r.2 = true)
    (hrp : EdgeB m r.1 r.2 p.1 p.2 = true) :
    IsFluxPair m p q ∨ IsFluxPair m q r ∨ IsFluxPair m r p := by
  have e1 := EdgeB_y_step m hpq
  have e2 := EdgeB_y_step m hqr
  have e3 := EdgeB_y_step m hrp
  have hy : q.2 = p.2 ∨ r.2 = q.2 ∨ p.2 = r.2 := by omega
  have hqp : EdgeB m q.1 q.2 p.1 p.2 = true :=
    (EdgeB_symm m q.1 q.2 p.1 p.2).trans hpq
  have hrq : EdgeB m r.1 r.2 q.1 q.2 = true :=
    (EdgeB_symm m r.1 r.2 q.1 q.2).trans hqr
  have hpr : EdgeB m p.1 p.2 r.1 r.2 = true :=
    (EdgeB_symm m p.1 p.2 r.1 r.2).trans hrp
  rcases hy with h | h | h
  · have d := EdgeB_direction m p.1 p.2 q.1 q.2 hpq
    have hh : (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (q.1 + 1 = p.1 ∧ q.2 = p.2) := by
      omega
    rcases hh with hh | hh
    · exact Or.inl (isFluxPair_of_horizontal m hpq hh)
    · exact Or.inl (Or.symm (isFluxPair_of_horizontal m hqp hh))
  · have d := EdgeB_direction m q.1 q.2 r.1 r.2 hqr
    have hh : (q.1 + 1 = r.1 ∧ q.2 = r.2) ∨ (r.1 + 1 = q.1 ∧ r.2 = q.2) := by
      omega
    rcases hh with hh | hh
    · exact Or.inr (Or.inl (isFluxPair_of_horizontal m hqr hh))
    · exact Or.inr (Or.inl (Or.symm (isFluxPair_of_horizontal m hrq hh)))
  · have d := EdgeB_direction m r.1 r.2 p.1 p.2 hrp
    have hh : (r.1 + 1 = p.1 ∧ r.2 = p.2) ∨ (p.1 + 1 = r.1 ∧ p.2 = r.2) := by
      omega
    rcases hh with hh | hh
    · exact Or.inr (Or.inr (isFluxPair_of_horizontal m hrp hh))
    · exact Or.inr (Or.inr (Or.symm (isFluxPair_of_horizontal m hpr hh)))

/--
Statement T: every triangle of the pinned gasket graph contains exactly one
flux edge.
-/
theorem statementT_exactly_one {m : ℕ} {p q r : Point}
    (hpq : EdgeB m p.1 p.2 q.1 q.2 = true)
    (hqr : EdgeB m q.1 q.2 r.1 r.2 = true)
    (hrp : EdgeB m r.1 r.2 p.1 p.2 = true)
    (hne_pq : p ≠ q) (hne_qr : q ≠ r) (hne_rp : r ≠ p) :
    (IsFluxPair m p q ∧ ¬ IsFluxPair m q r ∧ ¬ IsFluxPair m r p) ∨
    (¬ IsFluxPair m p q ∧ IsFluxPair m q r ∧ ¬ IsFluxPair m r p) ∨
    (¬ IsFluxPair m p q ∧ ¬ IsFluxPair m q r ∧ IsFluxPair m r p) := by
  have hno := no_two_flux_pairs_in_triangle hpq hqr hrp hne_pq hne_qr hne_rp
  rcases triangle_has_flux_pair hpq hqr hrp with h | h | h
  · left
    exact ⟨h, fun h' => hno (Or.inl ⟨h, h'⟩),
      fun h' => hno (Or.inr (Or.inr ⟨h', h⟩))⟩
  · right
    left
    exact ⟨fun h' => hno (Or.inl ⟨h', h⟩), h,
      fun h' => hno (Or.inr (Or.inl ⟨h, h'⟩))⟩
  · right
    right
    exact ⟨fun h' => hno (Or.inr (Or.inr ⟨h, h'⟩)),
      fun h' => hno (Or.inr (Or.inl ⟨h', h⟩)), h⟩

end GeneralFieldTheory
