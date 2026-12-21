import GeneralFieldTheory.GlueACLocal
import EvgenyTheorem.GlueCornerGeom

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

theorem vIdx_le_iff_lt_of_ne {n : ℕ} {P Q : Point} (hP : P ∈ vertexOrder n)
    (hQ : Q ∈ vertexOrder n) (h : P ≠ Q) :
    vIdx n P ≤ vIdx n Q ↔ vIdx n P < vIdx n Q := by
  constructor
  · intro hle
    rcases Nat.lt_or_ge (vIdx n P) (vIdx n Q) with hlt | hge
    · exact hlt
    · exact absurd (vIdx_injective_on_vertexOrder n hP hQ (le_antisymm hle hge)) h
  · exact Nat.le_of_lt

theorem vIdx_copyB_le_iff (m : ℕ) {a b : Point} (ha : a ∈ vertexOrder m)
    (hb : b ∈ vertexOrder m) (hab : a ≠ b) :
    vIdx (m + 1) (shiftPoint (2 ^ m) 1 0 a) ≤
        vIdx (m + 1) (shiftPoint (2 ^ m) 1 0 b) ↔
      vIdx m a ≤ vIdx m b :=
  levelOrientation_copyB_iff m ⟨a, List.mem_toFinset.mpr ha⟩
    ⟨b, List.mem_toFinset.mpr hb⟩ (fun h => hab (congrArg Subtype.val h))

/--
The flip of a horizontal pair in copy C at level `m + 1` coincides with the flip
of its B-image in copy C at level `m + 2`.
-/
theorem flipC_compat (m : ℕ) (hm : 1 ≤ m) {a b : Point}
    (ha : a ∈ vertexOrder m) (hb : b ∈ vertexOrder m)
    (h1 : b.1 = a.1 + 1) (h2 : b.2 = a.2) :
    vIdx (m + 1) (shiftPoint (2 ^ m) 0 1 b) <
        vIdx (m + 1) (shiftPoint (2 ^ m) 0 1 a) ↔
      vIdx (m + 1 + 1) (shiftPoint (2 ^ (m + 1)) 0 1 (shiftPoint (2 ^ m) 1 0 b)) <
        vIdx (m + 1 + 1)
          (shiftPoint (2 ^ (m + 1)) 0 1 (shiftPoint (2 ^ m) 1 0 a)) := by
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have haB : shiftPoint (2 ^ m) 1 0 a ∈ vertexOrder (m + 1) :=
    (mem_vertexOrder_succ_iff m _).2
      (Or.inr (Or.inl (List.mem_map.2 ⟨a, ha, rfl⟩)))
  have hbB : shiftPoint (2 ^ m) 1 0 b ∈ vertexOrder (m + 1) :=
    (mem_vertexOrder_succ_iff m _).2
      (Or.inr (Or.inl (List.mem_map.2 ⟨b, hb, rfl⟩)))
  have h1' : (shiftPoint (2 ^ m) 1 0 b).1 = (shiftPoint (2 ^ m) 1 0 a).1 + 1 := by
    change b.1 + 1 * 2 ^ m = a.1 + 1 * 2 ^ m + 1
    omega
  have h2' : (shiftPoint (2 ^ m) 1 0 b).2 = (shiftPoint (2 ^ m) 1 0 a).2 := by
    change b.2 + 0 * 2 ^ m = a.2 + 0 * 2 ^ m
    omega
  have hab : a ≠ b := by
    intro h
    rw [h] at h1
    omega
  have e1 := C_flip_iff hm ha hb h1 h2
  have e2 := C_flip_iff (m := m + 1) (by omega) haB hbB h1' h2'
  have hle := vIdx_copyB_le_iff m ha hb hab
  have e3 : vIdx (m + 1) (shiftPoint (2 ^ m) 1 0 b) <
        vIdx (m + 1) (shiftPoint (2 ^ m) 1 0 a) ↔ vIdx m b < vIdx m a := by
    constructor
    · intro h
      by_contra hn
      exact absurd (hle.2 (not_lt.mp hn)) (not_le.mpr h)
    · intro h
      by_contra hn
      exact absurd (hle.1 (not_lt.mp hn)) (not_le.mpr h)
  have e4 : shiftPoint (2 ^ m) 1 0 b = ((2 ^ (m + 1), 0) : Point) ↔
      b = ((2 ^ m, 0) : Point) := by
    constructor
    · intro h
      have f1 : b.1 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.fst h
      have f2 : b.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd h
      exact Prod.ext (by change b.1 = 2 ^ m; omega)
        (by change b.2 = 0; omega)
    · intro h
      rw [h]
      apply Prod.ext
      · change 2 ^ m + 1 * 2 ^ m = 2 ^ (m + 1)
        omega
      · change 0 + 0 * 2 ^ m = 0
        omega
  rw [e1, e2, e3, e4]

/-- The order of a flux pair under copy C agrees at levels `m + 1` and `m + 2`. -/
theorem orient_pair_C (m : ℕ) (hm : 1 ≤ m) {p q : Point}
    (hp : p ∈ vertexOrder m) (hq : q ∈ vertexOrder m) (hpq : p ≠ q)
    (hflux : sortedPointEdge p q ∈ fluxEdges m) :
    vIdx (m + 1) (shiftPoint (2 ^ m) 0 1 p) ≤
        vIdx (m + 1) (shiftPoint (2 ^ m) 0 1 q) ↔
      vIdx (m + 1 + 1) (shiftPoint (2 ^ (m + 1)) 0 1 (shiftPoint (2 ^ m) 1 0 p)) ≤
        vIdx (m + 1 + 1)
          (shiftPoint (2 ^ (m + 1)) 0 1 (shiftPoint (2 ^ m) 1 0 q)) := by
  have hBp : shiftPoint (2 ^ m) 1 0 p ∈ vertexOrder (m + 1) :=
    (mem_vertexOrder_succ_iff m _).2
      (Or.inr (Or.inl (List.mem_map.2 ⟨p, hp, rfl⟩)))
  have hBq : shiftPoint (2 ^ m) 1 0 q ∈ vertexOrder (m + 1) :=
    (mem_vertexOrder_succ_iff m _).2
      (Or.inr (Or.inl (List.mem_map.2 ⟨q, hq, rfl⟩)))
  have hCp : shiftPoint (2 ^ m) 0 1 p ∈ vertexOrder (m + 1) :=
    (mem_vertexOrder_succ_iff m _).2
      (Or.inr (Or.inr (List.mem_map.2 ⟨p, hp, rfl⟩)))
  have hCq : shiftPoint (2 ^ m) 0 1 q ∈ vertexOrder (m + 1) :=
    (mem_vertexOrder_succ_iff m _).2
      (Or.inr (Or.inr (List.mem_map.2 ⟨q, hq, rfl⟩)))
  have hC'p : shiftPoint (2 ^ (m + 1)) 0 1 (shiftPoint (2 ^ m) 1 0 p) ∈
      vertexOrder (m + 1 + 1) :=
    (mem_vertexOrder_succ_iff (m + 1) _).2
      (Or.inr (Or.inr (List.mem_map.2 ⟨_, hBp, rfl⟩)))
  have hC'q : shiftPoint (2 ^ (m + 1)) 0 1 (shiftPoint (2 ^ m) 1 0 q) ∈
      vertexOrder (m + 1 + 1) :=
    (mem_vertexOrder_succ_iff (m + 1) _).2
      (Or.inr (Or.inr (List.mem_map.2 ⟨_, hBq, rfl⟩)))
  have hne1 : shiftPoint (2 ^ m) 0 1 p ≠ shiftPoint (2 ^ m) 0 1 q := fun h =>
    hpq (shiftPoint_injective _ _ _ h)
  have hne2 : shiftPoint (2 ^ (m + 1)) 0 1 (shiftPoint (2 ^ m) 1 0 p) ≠
      shiftPoint (2 ^ (m + 1)) 0 1 (shiftPoint (2 ^ m) 1 0 q) := fun h =>
    hpq (shiftPoint_injective _ _ _ (shiftPoint_injective _ _ _ h))
  unfold sortedPointEdge at hflux
  by_cases hle : p ≤ q
  · rw [if_pos hle] at hflux
    obtain ⟨f1, f2⟩ := flux_horizontal hflux
    have f1' : p.1 + 1 = q.1 := f1
    have f2' : p.2 = q.2 := f2
    rw [← not_lt, ← not_lt]
    exact not_congr (flipC_compat m hm hp hq f1'.symm f2'.symm)
  · rw [if_neg hle] at hflux
    obtain ⟨f1, f2⟩ := flux_horizontal hflux
    have f1' : q.1 + 1 = p.1 := f1
    have f2' : q.2 = p.2 := f2
    rw [vIdx_le_iff_lt_of_ne hCp hCq hne1, vIdx_le_iff_lt_of_ne hC'p hC'q hne2]
    exact flipC_compat m hm hq hp f1'.symm f2'.symm

/--
The transport block of copy C at level `m + 1` equals the transport block at
level `m + 2` of the copy C of the B-images, including the flipped flux edge.
-/
theorem transport_psiBC_CC (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (hax2 : ∀ k, ax (3 ^ m + k) = ax k)
    (hax3 : ∀ k, ax (2 * 3 ^ (m + 1) + k) = ax k) (x x' : Pt m) (hne : x ≠ x') :
    pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
        (copyC m x) (copyC m x') =
      pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
        (copyC (m + 1) (copyB m x)) (copyC (m + 1) (copyB m x')) := by
  have hp : x.1 ∈ vertexOrder m := List.mem_toFinset.mp x.2
  have hq : x'.1 ∈ vertexOrder m := List.mem_toFinset.mp x'.2
  have hne0 : x.1 ≠ x'.1 := fun h => hne (Subtype.ext h)
  have hneB : copyB m x ≠ copyB m x' := fun h => hne (copyB_injective m h)
  have hneC : copyC m x ≠ copyC m x' := fun h => hne (copyC_injective m h)
  have hneCB : copyC (m + 1) (copyB m x) ≠ copyC (m + 1) (copyB m x') :=
    fun h => hneB (copyC_injective (m + 1) h)
  by_cases hE : ptAdj m x x'
  · have hE1 : ptAdj (m + 1) (copyC m x) (copyC m x') :=
      (ptAdj_copyC_iff m x x').2 hE
    have hE2 : ptAdj (m + 1 + 1) (copyC (m + 1) (copyB m x))
        (copyC (m + 1) (copyB m x')) :=
      (ptAdj_copyC_iff (m + 1) _ _).2 ((ptAdj_copyB_iff m x x').2 hE)
    have hneC1 : (copyC m x).1 ≠ (copyC m x').1 := fun h =>
      hneC (Subtype.ext h)
    have hneC2 : (copyC (m + 1) (copyB m x)).1 ≠
        (copyC (m + 1) (copyB m x')).1 := fun h => hneCB (Subtype.ext h)
    rw [pointBlockTransport_edge_rep (m + 1) θ ax (levelOrientation (m + 1))
        (copyC m x) (copyC m x') hneC1 hE1,
      pointBlockTransport_edge_rep (m + 1 + 1) θ ax
        (levelOrientation (m + 1 + 1)) (copyC (m + 1) (copyB m x))
        (copyC (m + 1) (copyB m x')) hneC2 hE2]
    obtain ⟨h1, h2, h3⟩ := sortedPointEdge_props hp hq hne0
    have hs1 : sortedPointEdge (copyC m x).1 (copyC m x').1 =
        shiftEdge (2 ^ m) 0 1 (sortedPointEdge x.1 x'.1) :=
      sortedPointEdge_shift (2 ^ m) 0 1 x.1 x'.1
    have hU1 : edgeUnitaryWithAxis (m + 1) θ ax
        (sortedPointEdge (copyC m x).1 (copyC m x').1) =
        edgeUnitaryWithAxis m θ ax (sortedPointEdge x.1 x'.1) := by
      rw [hs1]
      exact U_succ_C θ ax hax1 (sortedPointEdge x.1 x'.1) h1 h2 h3
    have hs2 : sortedPointEdge (copyB m x).1 (copyB m x').1 =
        shiftEdge (2 ^ m) 1 0 (sortedPointEdge x.1 x'.1) :=
      sortedPointEdge_shift (2 ^ m) 1 0 x.1 x'.1
    have hUB : edgeUnitaryWithAxis (m + 1) θ ax
        (sortedPointEdge (copyB m x).1 (copyB m x').1) =
        edgeUnitaryWithAxis m θ ax (sortedPointEdge x.1 x'.1) := by
      rw [hs2]
      exact U_succ_B θ ax hax2 (sortedPointEdge x.1 x'.1) h1 h2 h3
    have hpB : (copyB m x).1 ∈ vertexOrder (m + 1) :=
      List.mem_toFinset.mp (copyB m x).2
    have hqB : (copyB m x').1 ∈ vertexOrder (m + 1) :=
      List.mem_toFinset.mp (copyB m x').2
    have hneB0 : (copyB m x).1 ≠ (copyB m x').1 := fun h =>
      hneB (Subtype.ext h)
    obtain ⟨g1, g2, g3⟩ := sortedPointEdge_props hpB hqB hneB0
    have hs3 : sortedPointEdge (copyC (m + 1) (copyB m x)).1
        (copyC (m + 1) (copyB m x')).1 =
        shiftEdge (2 ^ (m + 1)) 0 1
          (sortedPointEdge (copyB m x).1 (copyB m x').1) :=
      sortedPointEdge_shift (2 ^ (m + 1)) 0 1 _ _
    have hU2 : edgeUnitaryWithAxis (m + 1 + 1) θ ax
        (sortedPointEdge (copyC (m + 1) (copyB m x)).1
          (copyC (m + 1) (copyB m x')).1) =
        edgeUnitaryWithAxis m θ ax (sortedPointEdge x.1 x'.1) := by
      rw [hs3, U_succ_C θ ax hax3 (sortedPointEdge (copyB m x).1
        (copyB m x').1) g1 g2 g3]
      exact hUB
    rw [hU1, hU2]
    by_cases hflux : sortedPointEdge x.1 x'.1 ∈ fluxEdges m
    · have hiff := orient_pair_C m hm hp hq hne0 hflux
      by_cases horient : levelOrientation (m + 1) (copyC m x).1 (copyC m x').1
      · have h2' : levelOrientation (m + 1 + 1) (copyC (m + 1) (copyB m x)).1
            (copyC (m + 1) (copyB m x')).1 := hiff.1 horient
        rw [if_pos horient, if_pos h2']
      · have h2' : ¬ levelOrientation (m + 1 + 1) (copyC (m + 1) (copyB m x)).1
            (copyC (m + 1) (copyB m x')).1 := fun h => horient (hiff.2 h)
        rw [if_neg horient, if_neg h2']
    · have hEU : edgeUnitaryWithAxis m θ ax (sortedPointEdge x.1 x'.1) = 1 := by
        unfold edgeUnitaryWithAxis
        exact if_neg hflux
      rw [hEU]
      simp
  · have hE1 : ¬ ptAdj (m + 1) (copyC m x) (copyC m x') := fun h =>
      hE ((ptAdj_copyC_iff m x x').1 h)
    have hE2 : ¬ ptAdj (m + 1 + 1) (copyC (m + 1) (copyB m x))
        (copyC (m + 1) (copyB m x')) := fun h =>
      hE ((ptAdj_copyB_iff m x x').1 ((ptAdj_copyC_iff (m + 1) _ _).1 h))
    rw [pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
        (levelOrientation (m + 1)) _ _ hneC hE1,
      pointBlockTransport_eq_zero_of_not_adj (m + 1 + 1) θ ax
        (levelOrientation (m + 1 + 1)) _ _ hneCB hE2]

end GeneralFieldTheory
