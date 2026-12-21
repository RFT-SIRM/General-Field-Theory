import GeneralFieldTheory.GlueBCClosure

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-! ### Entries of the block connection -/

theorem entry_glueBC_BB (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hB1 : ∀ k, ax (3 ^ m + k) = ax k) (hC1 : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (hB2 : ∀ k, ax (3 ^ (m + 1) + k) = ax k) (x x' : Pt m)
    (hx2 : 1 ≤ x.1.2) (hx'2 : 1 ≤ x'.1.2) :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyB m x) (copyB m x') =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiBC m (copyB m x)) (psiBC m (copyB m x')) := by
  by_cases hxx : x = x'
  · subst hxx
    simp [blockConnection, degree_psiBC_B m x hx2]
  · have hne : copyB m x ≠ copyB m x' := fun h => hxx (copyB_injective m h)
    have hne2 : psiBC m (copyB m x) ≠ psiBC m (copyB m x') := by
      intro h
      rw [psiBC_copyB, psiBC_copyB] at h
      exact hxx (copyC_injective m (copyB_injective (m + 1) h))
    have ht := transport_psiBC_BB m θ ax hB1 hC1 hB2 x x' hxx hx2 hx'2
    simp [blockConnection, hne, hne2, ht]

theorem entry_glueBC_CC (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (ax : ℕ → Axis)
    (hB1 : ∀ k, ax (3 ^ m + k) = ax k) (hC1 : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (hC2 : ∀ k, ax (2 * 3 ^ (m + 1) + k) = ax k) (x x' : Pt m)
    (hx1 : 1 ≤ x.1.1) :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyC m x) (copyC m x') =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiBC m (copyC m x)) (psiBC m (copyC m x')) := by
  by_cases hxx : x = x'
  · subst hxx
    simp [blockConnection, degree_psiBC_C m x hx1]
  · have hne : copyC m x ≠ copyC m x' := fun h => hxx (copyC_injective m h)
    have hne2 : copyC (m + 1) (copyB m x) ≠ copyC (m + 1) (copyB m x') := fun h =>
      hxx (copyB_injective m (copyC_injective (m + 1) h))
    have ht := transport_psiBC_CC m hm θ ax hC1 hB1 hC2 x x' hxx
    rw [psiBC_copyC, psiBC_copyC]
    simp [blockConnection, hne, hne2, ht]

theorem not_adj_B_C (m : ℕ) (x x' : Pt m) (hx0 : x.1 ≠ (0, 0))
    (hxY : x.1 ≠ (0, 2 ^ m)) (hx'X : x'.1 ≠ (2 ^ m, 0)) :
    ¬ ptAdj (m + 1) (copyB m x) (copyC m x') := by
  intro h
  have hs := vertexOrder_sum_le m x'.1 (List.mem_toFinset.mp x'.2)
  have hjB : ¬ ∃ w ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 w = (copyC m x').1 := by
    rintro ⟨w, hw, hwe⟩
    have hsw := vertexOrder_sum_le m w hw
    have f1 : w.1 + 1 * 2 ^ m = x'.1.1 + 0 * 2 ^ m := congrArg Prod.fst hwe
    have f2 : w.2 + 0 * 2 ^ m = x'.1.2 + 1 * 2 ^ m := congrArg Prod.snd hwe
    apply hx'X
    exact Prod.ext (by change x'.1.1 = 2 ^ m; omega)
      (by change x'.1.2 = 0; omega)
  rcases ptAdj_boundary_copyB m (copyB m x) (copyC m x') h
      ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩ hjB with hb | hb
  · have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
    have e2 : x.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd hb
    apply hx0
    exact Prod.ext (by change x.1.1 = 0; omega) (by change x.1.2 = 0; omega)
  · have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
    have e2 : x.1.2 + 0 * 2 ^ m = 2 ^ m := congrArg Prod.snd hb
    apply hxY
    exact Prod.ext (by change x.1.1 = 0; omega)
      (by change x.1.2 = 2 ^ m; omega)

theorem entry_glueBC_BC (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (x x' : Pt m)
    (hx2 : 1 ≤ x.1.2) (hxY : x.1 ≠ (0, 2 ^ m)) (hx'X : x'.1 ≠ (2 ^ m, 0))
    (hij : copyB m x ≠ copyC m x') :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyB m x) (copyC m x') =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiBC m (copyB m x)) (psiBC m (copyC m x')) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hx0 : x.1 ≠ (0, 0) := by
    intro h
    have e : x.1.2 = 0 := congrArg Prod.snd h
    omega
  have hu0 : (copyC m x).1 ≠ (0, 0) := by
    intro h
    have e : x.1.2 + 1 * 2 ^ m = 0 := congrArg Prod.snd h
    omega
  have huY : (copyC m x).1 ≠ (0, 2 ^ (m + 1)) := by
    intro h
    have e1 : x.1.1 + 0 * 2 ^ m = 0 := congrArg Prod.fst h
    have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.snd h
    apply hxY
    exact Prod.ext (by change x.1.1 = 0; omega)
      (by change x.1.2 = 2 ^ m; omega)
  have hu'X : (copyB m x').1 ≠ (2 ^ (m + 1), 0) := by
    intro h
    have e1 : x'.1.1 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.fst h
    have e2 : x'.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd h
    apply hx'X
    exact Prod.ext (by change x'.1.1 = 2 ^ m; omega)
      (by change x'.1.2 = 0; omega)
  have hij2 : copyB (m + 1) (copyC m x) ≠ copyC (m + 1) (copyB m x') := fun h =>
    huY (eq_corner_of_copyB_eq_copyC (m + 1) _ _ h)
  have hz1 := pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
    (levelOrientation (m + 1)) _ _ hij (not_adj_B_C m x x' hx0 hxY hx'X)
  have hz2 := pointBlockTransport_eq_zero_of_not_adj (m + 1 + 1) θ ax
    (levelOrientation (m + 1 + 1)) _ _ hij2
    (not_adj_B_C (m + 1) (copyC m x) (copyB m x') hu0 huY hu'X)
  rw [psiBC_copyB, psiBC_copyC]
  simp [blockConnection, hij, hij2, hz1, hz2]

theorem entry_glueBC_CB (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (x x' : Pt m)
    (hx2 : 1 ≤ x.1.2) (hxY : x.1 ≠ (0, 2 ^ m)) (hx'X : x'.1 ≠ (2 ^ m, 0))
    (hij : copyC m x' ≠ copyB m x) :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyC m x') (copyB m x) =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiBC m (copyC m x')) (psiBC m (copyB m x)) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hx0 : x.1 ≠ (0, 0) := by
    intro h
    have e : x.1.2 = 0 := congrArg Prod.snd h
    omega
  have hu0 : (copyC m x).1 ≠ (0, 0) := by
    intro h
    have e : x.1.2 + 1 * 2 ^ m = 0 := congrArg Prod.snd h
    omega
  have huY : (copyC m x).1 ≠ (0, 2 ^ (m + 1)) := by
    intro h
    have e1 : x.1.1 + 0 * 2 ^ m = 0 := congrArg Prod.fst h
    have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.snd h
    apply hxY
    exact Prod.ext (by change x.1.1 = 0; omega)
      (by change x.1.2 = 2 ^ m; omega)
  have hu'X : (copyB m x').1 ≠ (2 ^ (m + 1), 0) := by
    intro h
    have e1 : x'.1.1 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.fst h
    have e2 : x'.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd h
    apply hx'X
    exact Prod.ext (by change x'.1.1 = 2 ^ m; omega)
      (by change x'.1.2 = 0; omega)
  have hij2 : copyC (m + 1) (copyB m x') ≠ copyB (m + 1) (copyC m x) := fun h =>
    huY (eq_corner_of_copyB_eq_copyC (m + 1) _ _ h.symm)
  have hz1 := pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
    (levelOrientation (m + 1)) _ _ hij
    (fun h => not_adj_B_C m x x' hx0 hxY hx'X (ptAdj_symm h))
  have hz2 := pointBlockTransport_eq_zero_of_not_adj (m + 1 + 1) θ ax
    (levelOrientation (m + 1 + 1)) _ _ hij2
    (fun h => not_adj_B_C (m + 1) (copyC m x) (copyB m x') hu0 huY hu'X
      (ptAdj_symm h))
  rw [psiBC_copyB, psiBC_copyC]
  simp [blockConnection, hij, hij2, hz1, hz2]

/-! ### The local statement -/

abbrev Rep3BC (m : ℕ) (a : Pt (m + 1)) : Prop :=
  (∃ x : Pt m, a = copyB m x ∧ 1 ≤ x.1.2 ∧ x.1 ≠ (0, 2 ^ m)) ∨
  (∃ x : Pt m, a = copyC m x ∧ 1 ≤ x.1.1 ∧ x.1 ≠ (2 ^ m, 0)) ∨
  a = gBC m

theorem ball_to_glueBC (m r : ℕ) (y a : Pt (m + 1))
    (hy : ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (gBC m) j y)
    (ha : ∃ n ≤ r, ReachIn (ptAdj (m + 1)) y n a) :
    ∃ n ≤ 2 * r, ReachIn (ptAdj (m + 1)) (gBC m) n a := by
  obtain ⟨j, hj, hjy⟩ := hy
  obtain ⟨n, hn, hna⟩ := ha
  exact ⟨j + n, by omega, reachIn_add (ptAdj (m + 1)) hjy hna⟩

theorem rep3_glueBC (m : ℕ) (hm : 2 ≤ m) (r : ℕ) (hr : 4 * r < 2 ^ m)
    (a : Pt (m + 1))
    (ha : ∃ n ≤ 2 * r, ReachIn (ptAdj (m + 1)) (gBC m) n a) : Rep3BC m a := by
  obtain ⟨n, hn, hreach⟩ := ha
  have hN : 2 * (2 * r) < 2 ^ m := by omega
  rcases reach_glueBC_split m hm (2 * r) hN n hn a hreach with
    ⟨j, hj, x, hxa, hxr⟩ | ⟨j, hj, x, hxa, hxr⟩
  · have hb := reachIn_coord_bound m (cornerY m) j x hxr
    have e : (cornerY m).1.2 = 2 ^ m := rfl
    by_cases hxY : x.1 = (0, 2 ^ m)
    · right
      right
      have hx : x = cornerY m := Subtype.ext hxY
      calc a = copyB m x := hxa.symm
        _ = copyB m (cornerY m) := by rw [hx]
        _ = gBC m := rfl
    · left
      refine ⟨x, hxa.symm, ?_, hxY⟩
      omega
  · have hb := reachIn_coord_bound m (cornerX m) j x hxr
    have e : (cornerX m).1.1 = 2 ^ m := rfl
    by_cases hxX : x.1 = (2 ^ m, 0)
    · right
      right
      have hx : x = cornerX m := Subtype.ext hxX
      calc a = copyC m x := hxa.symm
        _ = copyC m (cornerX m) := by rw [hx]
        _ = gBC m := (gBC_eq_copyC m).symm
    · right
      left
      refine ⟨x, hxa.symm, ?_, hxX⟩
      omega

theorem psiBC_coord_copyB (m : ℕ) (x : Pt m) :
    (psiBC m (copyB m x)).1 =
      ((copyB m x).1.1 + 2 ^ m, (copyB m x).1.2 + 2 ^ m) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  rw [psiBC_copyB]
  exact Prod.ext
    (by change x.1.1 + 0 * 2 ^ m + 1 * 2 ^ (m + 1) = x.1.1 + 1 * 2 ^ m + 2 ^ m
        omega)
    (by change x.1.2 + 1 * 2 ^ m + 0 * 2 ^ (m + 1) = x.1.2 + 0 * 2 ^ m + 2 ^ m
        omega)

theorem psiBC_coord_copyC (m : ℕ) (x : Pt m) :
    (psiBC m (copyC m x)).1 =
      ((copyC m x).1.1 + 2 ^ m, (copyC m x).1.2 + 2 ^ m) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  rw [psiBC_copyC]
  exact Prod.ext
    (by change x.1.1 + 1 * 2 ^ m + 0 * 2 ^ (m + 1) = x.1.1 + 0 * 2 ^ m + 2 ^ m
        omega)
    (by change x.1.2 + 0 * 2 ^ m + 1 * 2 ^ (m + 1) = x.1.2 + 1 * 2 ^ m + 2 ^ m
        omega)

theorem psiBC_coord_of_rep3 (m : ℕ) (a : Pt (m + 1)) (h : Rep3BC m a) :
    (psiBC m a).1 = (a.1.1 + 2 ^ m, a.1.2 + 2 ^ m) := by
  rcases h with ⟨x, rfl, _⟩ | ⟨x, rfl, _⟩ | rfl
  · exact psiBC_coord_copyB m x
  · exact psiBC_coord_copyC m x
  · exact psiBC_coord_copyB m (cornerY m)

/-- Locality of the diagonal block near the glue vertex of copies B and C. -/
theorem blockConnection_pow_diag_glueBC
    (m : ℕ) (hm : 2 ≤ m) (θ : ℝ) (ax : ℕ → Axis)
    (hB1 : ∀ k, ax (3 ^ m + k) = ax k) (hC1 : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (hB2 : ∀ k, ax (3 ^ (m + 1) + k) = ax k)
    (hC2 : ∀ k, ax (2 * 3 ^ (m + 1) + k) = ax k)
    (r : ℕ) (hr : 4 * r < 2 ^ m) (y : Pt (m + 1))
    (hy : ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (gBC m) j y)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))) ^ k)
          y y =
      (blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax
          (levelOrientation (m + 1 + 1))) ^ k) (psiBC m y) (psiBC m y) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hY2 : 1 ≤ (cornerY m).1.2 := by
    change 1 ≤ 2 ^ m
    omega
  have hX1 : 1 ≤ (cornerX m).1.1 := by
    change 1 ≤ 2 ^ m
    omega
  have hrep : ∀ a, (∃ n ≤ r, ReachIn (ptAdj (m + 1)) y n a) → Rep3BC m a :=
    fun a ha => rep3_glueBC m hm r hr a (ball_to_glueBC m r y a hy ha)
  refine pow_diag_eq_of_closure_embedding (ptAdj (m + 1)) (ptAdj (m + 1 + 1))
    (fun _ _ h => ptAdj_symm h) (fun _ _ h => ptAdj_symm h) y (psiBC m)
    (fun i j h => blockConnection_support_ptAdj (m + 1) θ ax
      (levelOrientation (m + 1)) i j h)
    (fun i j h => blockConnection_support_ptAdj (m + 1 + 1) θ ax
      (levelOrientation (m + 1 + 1)) i j h) r ?_ ?_ ?_ k hk
  · rintro v v' hv hv' h
    have c1 := psiBC_coord_of_rep3 m v (hrep v hv)
    have c2 := psiBC_coord_of_rep3 m v' (hrep v' hv')
    have h' : (psiBC m v).1 = (psiBC m v').1 := congrArg Subtype.val h
    rw [c1, c2] at h'
    have f1 := congrArg Prod.fst h'
    have f2 := congrArg Prod.snd h'
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  · rintro a ⟨n, hn, hreach⟩ w hw
    rcases hrep a ⟨n, by omega, hreach⟩ with
      ⟨x, rfl, hx2, hxY⟩ | ⟨x, rfl, hx1, hxX⟩ | rfl
    · rw [psiBC_copyB] at hw
      obtain ⟨x2, hadj, hx2'⟩ := closure_glueBC_B m x hx2 hxY w hw
      exact ⟨copyB m x2, (ptAdj_copyB_iff m x x2).2 hadj, by
        rw [psiBC_copyB, hx2']⟩
    · rw [psiBC_copyC] at hw
      obtain ⟨x2, hadj, hx2'⟩ := closure_glueBC_C m x hx1 hxX w hw
      exact ⟨copyC m x2, (ptAdj_copyC_iff m x x2).2 hadj, by
        rw [psiBC_copyC, hx2']⟩
    · rw [psiBC_gBC] at hw
      exact closure_glueBC_glue m hm w hw
  · rintro i j ⟨ni, hni, hi⟩ ⟨nj, hnj, hj⟩
    rcases hrep i ⟨ni, hni, hi⟩ with
      ⟨x, rfl, hx2, hxY⟩ | ⟨x, rfl, hx1, hxX⟩ | rfl <;>
    rcases hrep j ⟨nj, hnj, hj⟩ with
      ⟨x', rfl, hx'2, hx'Y⟩ | ⟨x', rfl, hx'1, hx'X⟩ | rfl
    · exact entry_glueBC_BB m θ ax hB1 hC1 hB2 x x' hx2 hx'2
    · exact entry_glueBC_BC m θ ax x x' hx2 hxY hx'X
        (fun h => hxY (eq_corner_of_copyB_eq_copyC m x x' h))
    · exact entry_glueBC_BB m θ ax hB1 hC1 hB2 x (cornerY m) hx2 hY2
    · exact entry_glueBC_CB m θ ax x' x hx'2 hx'Y hxX
        (fun h => hx'Y (eq_corner_of_copyB_eq_copyC m x' x h.symm))
    · exact entry_glueBC_CC m (by omega) θ ax hB1 hC1 hC2 x x' hx1
    · rw [gBC_eq_copyC m]
      exact entry_glueBC_CC m (by omega) θ ax hB1 hC1 hC2 x (cornerX m) hx1
    · exact entry_glueBC_BB m θ ax hB1 hC1 hB2 (cornerY m) x' hY2 hx'2
    · rw [gBC_eq_copyC m]
      exact entry_glueBC_CC m (by omega) θ ax hB1 hC1 hC2 (cornerX m) x' hX1
    · exact entry_glueBC_BB m θ ax hB1 hC1 hB2 (cornerY m) (cornerY m) hY2 hY2

/-- Local defects near the glue vertex of copies B and C agree at consecutive levels. -/
theorem localDefect_glueBC
    (m : ℕ) (hm : 2 ≤ m) (θ : ℝ) (k r : ℕ) (hr : 4 * r < 2 ^ m)
    (hk : k ≤ 2 * r + 1) (y : Pt (m + 1))
    (hy : ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (gBC m) j y) :
    localDefect (m + 1 + 1) θ k (psiBC m y) = localDefect (m + 1) θ k y := by
  unfold localDefect
  rw [← blockConnection_pow_diag_glueBC m hm θ faceAxis
      (fun j => faceAxis_shift_by_three_pow m j (by omega))
      (faceAxis_shift2 m (by omega))
      (fun j => faceAxis_shift_by_three_pow (m + 1) j (by omega))
      (faceAxis_shift2 (m + 1) (by omega)) r hr y hy k hk,
    ← blockConnection_pow_diag_glueBC m hm θ (fun _ => 2) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) r hr y hy k hk]

end GeneralFieldTheory
