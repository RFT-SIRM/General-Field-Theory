import GeneralFieldTheory.CopyC

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The three corners of `SG(m)`. -/
def IsCorner (m : ℕ) (b : Pt m) : Prop :=
  b.1 = (0, 0) ∨ b.1 = (2 ^ m, 0) ∨ b.1 = (0, 2 ^ m)

/-- Vertices of `SG(m)` that are more than `r` steps away from all corners. -/
noncomputable def farFinset (m r : ℕ) : Finset (Pt m) := by
  classical
  exact Finset.univ.filter fun x =>
    ∀ i ≤ r, ∀ b : Pt m, IsCorner m b → ¬ ReachIn (ptAdj m) x i b

theorem mem_farFinset {m r : ℕ} {x : Pt m} :
    x ∈ farFinset m r ↔
      ∀ i ≤ r, ∀ b : Pt m, IsCorner m b → ¬ ReachIn (ptAdj m) x i b := by
  classical
  unfold farFinset
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem not_corner_of_mem_farFinset {m r : ℕ} {x : Pt m}
    (hx : x ∈ farFinset m r) (hc : IsCorner m x) : False :=
  (mem_farFinset.1 hx) 0 (Nat.zero_le _) x hc
    ((reachIn_zero (ptAdj m) x x).2 rfl)

/-- A point lying in the images of copies A and B is the glue point `(2^m, 0)`. -/
theorem eq_corner_of_copyA_eq_copyB (m : ℕ) (x x' : Pt m)
    (h : copyA m x = copyB m x') : x.1 = (2 ^ m, 0) := by
  have hsum := vertexOrder_sum_le m x.1 (List.mem_toFinset.mp x.2)
  have h' : x.1 = shiftPoint (2 ^ m) 1 0 x'.1 := congrArg Subtype.val h
  have e1 := congrArg Prod.fst h'
  have e2 := congrArg Prod.snd h'
  simp only [shiftPoint] at e1 e2
  exact Prod.ext (by change x.1.1 = 2 ^ m; omega)
    (by change x.1.2 = 0; omega)

/-- A point lying in the images of copies A and C is the glue point `(0, 2^m)`. -/
theorem eq_corner_of_copyA_eq_copyC (m : ℕ) (x x' : Pt m)
    (h : copyA m x = copyC m x') : x.1 = (0, 2 ^ m) := by
  have hsum := vertexOrder_sum_le m x.1 (List.mem_toFinset.mp x.2)
  have h' : x.1 = shiftPoint (2 ^ m) 0 1 x'.1 := congrArg Subtype.val h
  have e1 := congrArg Prod.fst h'
  have e2 := congrArg Prod.snd h'
  simp only [shiftPoint] at e1 e2
  exact Prod.ext (by change x.1.1 = 0; omega)
    (by change x.1.2 = 2 ^ m; omega)

/-- A point lying in the images of copies B and C comes from `(0, 2^m)`. -/
theorem eq_corner_of_copyB_eq_copyC (m : ℕ) (x x' : Pt m)
    (h : copyB m x = copyC m x') : x.1 = (0, 2 ^ m) := by
  have hsum := vertexOrder_sum_le m x.1 (List.mem_toFinset.mp x.2)
  have h' : shiftPoint (2 ^ m) 1 0 x.1 = shiftPoint (2 ^ m) 0 1 x'.1 :=
    congrArg Subtype.val h
  have e1 := congrArg Prod.fst h'
  have e2 := congrArg Prod.snd h'
  simp only [shiftPoint] at e1 e2
  exact Prod.ext (by change x.1.1 = 0; omega)
    (by change x.1.2 = 2 ^ m; omega)

theorem disjoint_far_AB (m r : ℕ) :
    Disjoint ((farFinset m r).image (copyA m))
      ((farFinset m r).image (copyB m)) := by
  rw [Finset.disjoint_left]
  intro y hyA hyB
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hyA
  obtain ⟨x', _, hxy'⟩ := Finset.mem_image.1 hyB
  have hc := eq_corner_of_copyA_eq_copyB m x x' (hxy.trans hxy'.symm)
  exact not_corner_of_mem_farFinset hx (Or.inr (Or.inl hc))

theorem disjoint_far_AC (m r : ℕ) :
    Disjoint ((farFinset m r).image (copyA m))
      ((farFinset m r).image (copyC m)) := by
  rw [Finset.disjoint_left]
  intro y hyA hyC
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hyA
  obtain ⟨x', _, hxy'⟩ := Finset.mem_image.1 hyC
  have hc := eq_corner_of_copyA_eq_copyC m x x' (hxy.trans hxy'.symm)
  exact not_corner_of_mem_farFinset hx (Or.inr (Or.inr hc))

theorem disjoint_far_BC (m r : ℕ) :
    Disjoint ((farFinset m r).image (copyB m))
      ((farFinset m r).image (copyC m)) := by
  rw [Finset.disjoint_left]
  intro y hyB hyC
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hyB
  obtain ⟨x', _, hxy'⟩ := Finset.mem_image.1 hyC
  have hc := eq_corner_of_copyB_eq_copyC m x x' (hxy.trans hxy'.symm)
  exact not_corner_of_mem_farFinset hx (Or.inr (Or.inr hc))

/-- The union of the images of the far set under the three copies. -/
noncomputable def farImageUnion (m r : ℕ) : Finset (Pt (m + 1)) :=
  (farFinset m r).image (copyA m) ∪ (farFinset m r).image (copyB m) ∪
    (farFinset m r).image (copyC m)

theorem sum_succ_far_decomp (m r : ℕ) (f : Pt (m + 1) → ℂ) :
    ∑ y, f y =
      (∑ x ∈ farFinset m r, f (copyA m x)) +
        (∑ x ∈ farFinset m r, f (copyB m x)) +
        (∑ x ∈ farFinset m r, f (copyC m x)) +
        ∑ y ∈ (farImageUnion m r)ᶜ, f y := by
  have hAB := disjoint_far_AB m r
  have hAC := disjoint_far_AC m r
  have hBC := disjoint_far_BC m r
  have hABC : Disjoint
      ((farFinset m r).image (copyA m) ∪ (farFinset m r).image (copyB m))
      ((farFinset m r).image (copyC m)) :=
    Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  have e1 : ∑ y ∈ (farFinset m r).image (copyA m), f y =
      ∑ x ∈ farFinset m r, f (copyA m x) := by
    apply Finset.sum_image
    intro a _ b _ h
    exact copyA_injective m h
  have e2 : ∑ y ∈ (farFinset m r).image (copyB m), f y =
      ∑ x ∈ farFinset m r, f (copyB m x) := by
    apply Finset.sum_image
    intro a _ b _ h
    exact copyB_injective m h
  have e3 : ∑ y ∈ (farFinset m r).image (copyC m), f y =
      ∑ x ∈ farFinset m r, f (copyC m x) := by
    apply Finset.sum_image
    intro a _ b _ h
    exact copyC_injective m h
  have hU : ∑ y ∈ farImageUnion m r, f y =
      (∑ x ∈ farFinset m r, f (copyA m x)) +
        (∑ x ∈ farFinset m r, f (copyB m x)) +
        ∑ x ∈ farFinset m r, f (copyC m x) := by
    unfold farImageUnion
    rw [Finset.sum_union hABC, Finset.sum_union hAB, e1, e2, e3]
  rw [← hU]
  exact (Finset.sum_add_sum_compl (farImageUnion m r) f).symm

/-- The sum of local defects over `SG(m+1)` splits into three equal far parts. -/
theorem defect_succ_decomposition (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k r : ℕ)
    (hk : k ≤ 2 * r + 1) :
    ∑ y : Pt (m + 1), localDefect (m + 1) θ k y =
      3 * ∑ x ∈ farFinset m r, localDefect m θ k x +
        ∑ y ∈ (farImageUnion m r)ᶜ, localDefect (m + 1) θ k y := by
  rw [sum_succ_far_decomp m r (localDefect (m + 1) θ k)]
  have hA : ∑ x ∈ farFinset m r, localDefect (m + 1) θ k (copyA m x) =
      ∑ x ∈ farFinset m r, localDefect m θ k x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hf := mem_farFinset.1 hx
    exact localDefect_copyA m θ k x r
      (fun i hi b hb => hf i hi b (Or.inr hb)) hk
  have hB : ∑ x ∈ farFinset m r, localDefect (m + 1) θ k (copyB m x) =
      ∑ x ∈ farFinset m r, localDefect m θ k x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hf := mem_farFinset.1 hx
    exact localDefect_copyB m hm θ k x r
      (fun i hi b hb => hf i hi b
        (hb.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr h)))) hk
  have hC : ∑ x ∈ farFinset m r, localDefect (m + 1) θ k (copyC m x) =
      ∑ x ∈ farFinset m r, localDefect m θ k x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hf := mem_farFinset.1 hx
    exact localDefect_copyC m hm θ k x r
      (fun i hi b hb => hf i hi b
        (hb.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h)))) hk
  rw [hA, hB, hC]
  ring

/--
Identity (1) of the level recurrence: the defect at level `m + 1` minus three
times the defect at level `m` equals the difference of the near-corner sums.
-/
theorem defect_recurrence_identity (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k r : ℕ)
    (hk : k ≤ 2 * r + 1) :
    (Matrix.trace (HC (m + 1) θ ^ k) - Matrix.trace (HCprime (m + 1) θ ^ k)) -
        3 * (Matrix.trace (HC m θ ^ k) - Matrix.trace (HCprime m θ ^ k)) =
      (∑ y ∈ (farImageUnion m r)ᶜ, localDefect (m + 1) θ k y) -
        3 * ∑ x ∈ (farFinset m r)ᶜ, localDefect m θ k x := by
  rw [trace_defect_eq_sum_localDefect (m + 1) θ k,
    trace_defect_eq_sum_localDefect m θ k,
    defect_succ_decomposition m hm θ k r hk]
  have h2 := Finset.sum_add_sum_compl (farFinset m r) (localDefect m θ k)
  rw [← h2]
  ring

end GeneralFieldTheory
