import GeneralFieldTheory.GlueACClosure

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-! ### Entries of the block connection -/

theorem entry_glueAC_AA (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (2 * 3 ^ m + k) = ax k) (x x' : Pt m)
    (hx2 : 1 ≤ x.1.2) (hx'2 : 1 ≤ x'.1.2) :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyA m x) (copyA m x') =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiAC m (copyA m x)) (psiAC m (copyA m x')) := by
  by_cases hxx : x = x'
  · subst hxx
    simp [blockConnection, degree_psiAC_A m x hx2]
  · have hne : copyA m x ≠ copyA m x' := fun h => hxx (copyA_injective m h)
    have hne2 : psiAC m (copyA m x) ≠ psiAC m (copyA m x') := by
      intro h
      rw [psiAC_copyA, psiAC_copyA] at h
      exact hxx (copyC_injective m (copyA_injective (m + 1) h))
    have ht := transport_psiAC_AA m θ ax hax1 x x' hxx hx2 hx'2
    simp [blockConnection, hne, hne2, ht]

theorem entry_glueAC_CC (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (hax2 : ∀ k, ax (2 * 3 ^ (m + 1) + k) = ax k) (x x' : Pt m)
    (hx : x.1.1 < 2 ^ m) (hy : x.1.2 < 2 ^ m) (hx' : x'.1.1 < 2 ^ m) :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyC m x) (copyC m x') =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiAC m (copyC m x)) (psiAC m (copyC m x')) := by
  by_cases hxx : x = x'
  · subst hxx
    simp [blockConnection, degree_psiAC_C m x hx hy]
  · have hne : copyC m x ≠ copyC m x' := fun h => hxx (copyC_injective m h)
    have hne2 : psiAC m (copyC m x) ≠ psiAC m (copyC m x') := by
      intro h
      rw [psiAC_copyC, psiAC_copyC] at h
      exact hxx (copyA_injective m (copyC_injective (m + 1) h))
    have ht := transport_psiAC_CC m θ ax hax1 hax2 x x' hxx hx hx'
    simp [blockConnection, hne, hne2, ht]

theorem not_adj_A_C (m : ℕ) (x x' : Pt m) (hxX : x.1 ≠ (2 ^ m, 0))
    (hxY : x.1 ≠ (0, 2 ^ m)) (hx'0 : x'.1 ≠ (0, 0)) :
    ¬ ptAdj (m + 1) (copyA m x) (copyC m x') := by
  intro h
  have hjA : (copyC m x').1 ∉ vertexOrder m := by
    intro hmem
    have hsum := vertexOrder_sum_le m _ hmem
    have hsum' : x'.1.1 + 0 * 2 ^ m + (x'.1.2 + 1 * 2 ^ m) ≤ 2 ^ m := hsum
    apply hx'0
    exact Prod.ext (by change x'.1.1 = 0; omega)
      (by change x'.1.2 = 0; omega)
  rcases ptAdj_boundary_copyA m (copyA m x) (copyC m x') h
      (List.mem_toFinset.mp x.2) hjA with hb | hb
  · exact hxX hb
  · exact hxY hb

theorem entry_glueAC_AC (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (x x' : Pt m)
    (hx2 : 1 ≤ x.1.2) (hxY : x.1 ≠ (0, 2 ^ m)) (hx'0 : x'.1 ≠ (0, 0))
    (hij : copyA m x ≠ copyC m x') :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyA m x) (copyC m x') =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiAC m (copyA m x)) (psiAC m (copyC m x')) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hxX : x.1 ≠ (2 ^ m, 0) := by
    intro h
    have e : x.1.2 = 0 := congrArg Prod.snd h
    omega
  have hX' : (copyC m x).1 ≠ (2 ^ (m + 1), 0) := by
    intro h
    have e2 : x.1.2 + 1 * 2 ^ m = 0 := congrArg Prod.snd h
    omega
  have hY' : (copyC m x).1 ≠ (0, 2 ^ (m + 1)) := by
    intro h
    have e1 : x.1.1 + 0 * 2 ^ m = 0 := congrArg Prod.fst h
    have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.snd h
    apply hxY
    exact Prod.ext (by change x.1.1 = 0; omega)
      (by change x.1.2 = 2 ^ m; omega)
  have hij2 : copyA (m + 1) (copyC m x) ≠ copyC (m + 1) (copyA m x') := fun h =>
    hY' (eq_corner_of_copyA_eq_copyC (m + 1) _ _ h)
  have hz1 := pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
    (levelOrientation (m + 1)) _ _ hij (not_adj_A_C m x x' hxX hxY hx'0)
  have hz2 := pointBlockTransport_eq_zero_of_not_adj (m + 1 + 1) θ ax
    (levelOrientation (m + 1 + 1)) _ _ hij2
    (not_adj_A_C (m + 1) (copyC m x) (copyA m x') hX' hY' hx'0)
  rw [psiAC_copyA, psiAC_copyC]
  simp [blockConnection, hij, hij2, hz1, hz2]

theorem entry_glueAC_CA (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (x x' : Pt m)
    (hx2 : 1 ≤ x.1.2) (hxY : x.1 ≠ (0, 2 ^ m)) (hx'0 : x'.1 ≠ (0, 0))
    (hij : copyC m x' ≠ copyA m x) :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyC m x') (copyA m x) =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiAC m (copyC m x')) (psiAC m (copyA m x)) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hxX : x.1 ≠ (2 ^ m, 0) := by
    intro h
    have e : x.1.2 = 0 := congrArg Prod.snd h
    omega
  have hX' : (copyC m x).1 ≠ (2 ^ (m + 1), 0) := by
    intro h
    have e2 : x.1.2 + 1 * 2 ^ m = 0 := congrArg Prod.snd h
    omega
  have hY' : (copyC m x).1 ≠ (0, 2 ^ (m + 1)) := by
    intro h
    have e1 : x.1.1 + 0 * 2 ^ m = 0 := congrArg Prod.fst h
    have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.snd h
    apply hxY
    exact Prod.ext (by change x.1.1 = 0; omega)
      (by change x.1.2 = 2 ^ m; omega)
  have hij2 : copyC (m + 1) (copyA m x') ≠ copyA (m + 1) (copyC m x) := fun h =>
    hY' (eq_corner_of_copyA_eq_copyC (m + 1) _ _ h.symm)
  have hz1 := pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
    (levelOrientation (m + 1)) _ _ hij
    (fun h => not_adj_A_C m x x' hxX hxY hx'0 (ptAdj_symm h))
  have hz2 := pointBlockTransport_eq_zero_of_not_adj (m + 1 + 1) θ ax
    (levelOrientation (m + 1 + 1)) _ _ hij2
    (fun h => not_adj_A_C (m + 1) (copyC m x) (copyA m x') hX' hY' hx'0
      (ptAdj_symm h))
  rw [psiAC_copyA, psiAC_copyC]
  simp [blockConnection, hij, hij2, hz1, hz2]

/-! ### The local statement -/

/-- A vertex near the glue vertex is on the A side, the C side, or the glue vertex. -/
abbrev Rep3AC (m : ℕ) (a : Pt (m + 1)) : Prop :=
  (∃ x : Pt m, a = copyA m x ∧ 1 ≤ x.1.2 ∧ x.1 ≠ (0, 2 ^ m)) ∨
  (∃ x : Pt m, a = copyC m x ∧ x.1 ≠ (0, 0) ∧ x.1.1 < 2 ^ m ∧ x.1.2 < 2 ^ m) ∨
  a = gAC m

theorem ball_to_glueAC (m r : ℕ) (y a : Pt (m + 1))
    (hy : ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (gAC m) j y)
    (ha : ∃ n ≤ r, ReachIn (ptAdj (m + 1)) y n a) :
    ∃ n ≤ 2 * r, ReachIn (ptAdj (m + 1)) (gAC m) n a := by
  obtain ⟨j, hj, hjy⟩ := hy
  obtain ⟨n, hn, hna⟩ := ha
  exact ⟨j + n, by omega, reachIn_add (ptAdj (m + 1)) hjy hna⟩

theorem rep3_glueAC (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : 4 * r < 2 ^ m)
    (a : Pt (m + 1))
    (ha : ∃ n ≤ 2 * r, ReachIn (ptAdj (m + 1)) (gAC m) n a) : Rep3AC m a := by
  obtain ⟨n, hn, hreach⟩ := ha
  have hN : 2 * (2 * r) < 2 ^ m := by omega
  rcases reach_glueAC_split m hm (2 * r) hN n hn a hreach with
    ⟨j, hj, x, hxa, hxr⟩ | ⟨j, hj, x, hxa, hxr⟩
  · have hb := reachIn_coord_bound m (cornerY m) j x hxr
    have e : (cornerY m).1.2 = 2 ^ m := rfl
    by_cases hxY : x.1 = (0, 2 ^ m)
    · right
      right
      have hx : x = cornerY m := Subtype.ext hxY
      calc a = copyA m x := hxa.symm
        _ = copyA m (cornerY m) := by rw [hx]
        _ = gAC m := rfl
    · left
      refine ⟨x, hxa.symm, ?_, hxY⟩
      omega
  · have hb := reachIn_coord_bound m (cornerO m) j x hxr
    have e1 : (cornerO m).1.1 = 0 := rfl
    have e2 : (cornerO m).1.2 = 0 := rfl
    by_cases hx0 : x.1 = (0, 0)
    · right
      right
      have hx : x = cornerO m := Subtype.ext hx0
      calc a = copyC m x := hxa.symm
        _ = copyC m (cornerO m) := by rw [hx]
        _ = gAC m := (gAC_eq_copyC m).symm
    · right
      left
      refine ⟨x, hxa.symm, hx0, ?_, ?_⟩
      · omega
      · omega

theorem psiAC_coord_copyA (m : ℕ) (x : Pt m) :
    (psiAC m (copyA m x)).1 =
      ((copyA m x).1.1, (copyA m x).1.2 + 2 ^ m) := by
  rw [psiAC_copyA]
  exact Prod.ext (by change x.1.1 + 0 * 2 ^ m = x.1.1; omega)
    (by change x.1.2 + 1 * 2 ^ m = x.1.2 + 2 ^ m; omega)

theorem psiAC_coord_copyC (m : ℕ) (x : Pt m) :
    (psiAC m (copyC m x)).1 =
      ((copyC m x).1.1, (copyC m x).1.2 + 2 ^ m) := by
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  rw [psiAC_copyC]
  exact Prod.ext
    (by change x.1.1 + 0 * 2 ^ (m + 1) = x.1.1 + 0 * 2 ^ m; omega)
    (by change x.1.2 + 1 * 2 ^ (m + 1) = x.1.2 + 1 * 2 ^ m + 2 ^ m; omega)

theorem psiAC_coord_of_rep3 (m : ℕ) (a : Pt (m + 1)) (h : Rep3AC m a) :
    (psiAC m a).1 = (a.1.1, a.1.2 + 2 ^ m) := by
  rcases h with ⟨x, rfl, _⟩ | ⟨x, rfl, _⟩ | rfl
  · exact psiAC_coord_copyA m x
  · exact psiAC_coord_copyC m x
  · exact psiAC_coord_copyA m (cornerY m)

theorem faceAxis_shift2 (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    faceAxis (2 * 3 ^ m + k) = faceAxis k := by
  have h1 := faceAxis_shift_by_three_pow m (3 ^ m + k) hm
  have h2 := faceAxis_shift_by_three_pow m k hm
  have e : 2 * 3 ^ m + k = 3 ^ m + (3 ^ m + k) := by ring
  rw [e, h1, h2]

/-- Locality of the diagonal block near the glue vertex of copies A and C. -/
theorem blockConnection_pow_diag_glueAC
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (hax2 : ∀ k, ax (2 * 3 ^ (m + 1) + k) = ax k)
    (r : ℕ) (hr : 4 * r < 2 ^ m) (y : Pt (m + 1))
    (hy : ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (gAC m) j y)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))) ^ k)
          y y =
      (blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax
          (levelOrientation (m + 1 + 1))) ^ k) (psiAC m y) (psiAC m y) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hY2 : 1 ≤ (cornerY m).1.2 := by
    change 1 ≤ 2 ^ m
    omega
  have hO1 : (cornerO m).1.1 < 2 ^ m := by
    change 0 < 2 ^ m
    omega
  have hO2 : (cornerO m).1.2 < 2 ^ m := by
    change 0 < 2 ^ m
    omega
  have hrep : ∀ a, (∃ n ≤ r, ReachIn (ptAdj (m + 1)) y n a) → Rep3AC m a :=
    fun a ha => rep3_glueAC m hm r hr a (ball_to_glueAC m r y a hy ha)
  refine pow_diag_eq_of_closure_embedding (ptAdj (m + 1)) (ptAdj (m + 1 + 1))
    (fun _ _ h => ptAdj_symm h) (fun _ _ h => ptAdj_symm h) y (psiAC m)
    (fun i j h => blockConnection_support_ptAdj (m + 1) θ ax
      (levelOrientation (m + 1)) i j h)
    (fun i j h => blockConnection_support_ptAdj (m + 1 + 1) θ ax
      (levelOrientation (m + 1 + 1)) i j h) r ?_ ?_ ?_ k hk
  · rintro v v' hv hv' h
    have c1 := psiAC_coord_of_rep3 m v (hrep v hv)
    have c2 := psiAC_coord_of_rep3 m v' (hrep v' hv')
    have h' : (psiAC m v).1 = (psiAC m v').1 := congrArg Subtype.val h
    rw [c1, c2] at h'
    have f1 := congrArg Prod.fst h'
    have f2 := congrArg Prod.snd h'
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  · rintro a ⟨n, hn, hreach⟩ w hw
    rcases hrep a ⟨n, by omega, hreach⟩ with
      ⟨x, rfl, hx2, hxY⟩ | ⟨x, rfl, hx0, hxb1, hxb2⟩ | rfl
    · rw [psiAC_copyA] at hw
      obtain ⟨x2, hadj, hx2'⟩ := closure_glueAC_A m x hx2 hxY w hw
      exact ⟨copyA m x2, (ptAdj_copyA_iff m x x2).2 hadj, by
        rw [psiAC_copyA, hx2']⟩
    · have hxX : x.1 ≠ (2 ^ m, 0) := by
        intro h
        have e : x.1.1 = 2 ^ m := congrArg Prod.fst h
        omega
      have hxY : x.1 ≠ (0, 2 ^ m) := by
        intro h
        have e : x.1.2 = 2 ^ m := congrArg Prod.snd h
        omega
      rw [psiAC_copyC] at hw
      obtain ⟨x2, hadj, hx2'⟩ := closure_glueAC_C m x hx0 hxX hxY w hw
      exact ⟨copyC m x2, (ptAdj_copyC_iff m x x2).2 hadj, by
        rw [psiAC_copyC, hx2']⟩
    · rw [psiAC_gAC] at hw
      exact closure_glueAC_glue m hm w hw
  · rintro i j ⟨ni, hni, hi⟩ ⟨nj, hnj, hj⟩
    rcases hrep i ⟨ni, hni, hi⟩ with
      ⟨x, rfl, hx2, hxY⟩ | ⟨x, rfl, hx0, hxb1, hxb2⟩ | rfl <;>
    rcases hrep j ⟨nj, hnj, hj⟩ with
      ⟨x', rfl, hx'2, hx'Y⟩ | ⟨x', rfl, hx'0, hx'b1, hx'b2⟩ | rfl
    · exact entry_glueAC_AA m θ ax hax1 x x' hx2 hx'2
    · exact entry_glueAC_AC m θ ax x x' hx2 hxY hx'0
        (fun h => hxY (eq_corner_of_copyA_eq_copyC m x x' h))
    · exact entry_glueAC_AA m θ ax hax1 x (cornerY m) hx2 hY2
    · exact entry_glueAC_CA m θ ax x' x hx'2 hx'Y hx0
        (fun h => hx'Y (eq_corner_of_copyA_eq_copyC m x' x h.symm))
    · exact entry_glueAC_CC m θ ax hax1 hax2 x x' hxb1 hxb2 hx'b1
    · rw [gAC_eq_copyC m]
      exact entry_glueAC_CC m θ ax hax1 hax2 x (cornerO m) hxb1 hxb2 hO1
    · exact entry_glueAC_AA m θ ax hax1 (cornerY m) x' hY2 hx'2
    · rw [gAC_eq_copyC m]
      exact entry_glueAC_CC m θ ax hax1 hax2 (cornerO m) x' hO1 hO2 hx'b1
    · exact entry_glueAC_AA m θ ax hax1 (cornerY m) (cornerY m) hY2 hY2

/-- Local defects near the glue vertex of copies A and C agree at consecutive levels. -/
theorem localDefect_glueAC
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k r : ℕ) (hr : 4 * r < 2 ^ m)
    (hk : k ≤ 2 * r + 1) (y : Pt (m + 1))
    (hy : ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (gAC m) j y) :
    localDefect (m + 1 + 1) θ k (psiAC m y) = localDefect (m + 1) θ k y := by
  unfold localDefect
  rw [← blockConnection_pow_diag_glueAC m hm θ faceAxis
      (faceAxis_shift2 m hm) (faceAxis_shift2 (m + 1) (by omega)) r hr y hy k hk,
    ← blockConnection_pow_diag_glueAC m hm θ (fun _ => 2) (fun _ => rfl)
      (fun _ => rfl) r hr y hy k hk]

end GeneralFieldTheory
