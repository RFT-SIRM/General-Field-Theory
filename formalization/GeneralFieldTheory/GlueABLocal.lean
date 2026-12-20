import GeneralFieldTheory.GlueABEntries

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- A vertex near the glue vertex is on the A side, on the B side, or the glue vertex. -/
abbrev Rep3 (m : ℕ) (a : Pt (m + 1)) : Prop :=
  (∃ x : Pt m, a = copyA m x ∧ 1 ≤ x.1.1 ∧ x.1 ≠ (2 ^ m, 0)) ∨
  (∃ x : Pt m, a = copyB m x ∧ x.1 ≠ (0, 0) ∧ x.1.1 < 2 ^ m ∧ x.1.2 < 2 ^ m) ∨
  a = gAB m

theorem ball_to_glue (m r : ℕ) (y a : Pt (m + 1))
    (hy : ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (gAB m) j y)
    (ha : ∃ n ≤ r, ReachIn (ptAdj (m + 1)) y n a) :
    ∃ n ≤ 2 * r, ReachIn (ptAdj (m + 1)) (gAB m) n a := by
  obtain ⟨j, hj, hjy⟩ := hy
  obtain ⟨n, hn, hna⟩ := ha
  exact ⟨j + n, by omega, reachIn_add (ptAdj (m + 1)) hjy hna⟩

theorem rep3_glueAB (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : 4 * r < 2 ^ m)
    (a : Pt (m + 1))
    (ha : ∃ n ≤ 2 * r, ReachIn (ptAdj (m + 1)) (gAB m) n a) : Rep3 m a := by
  obtain ⟨n, hn, hreach⟩ := ha
  have hN : 2 * (2 * r) < 2 ^ m := by omega
  rcases reach_glueAB_split m hm (2 * r) hN n hn a hreach with
    ⟨j, hj, x, hxa, hxr⟩ | ⟨j, hj, x, hxa, hxr⟩
  · have hb := reachIn_coord_bound m (cornerX m) j x hxr
    have e : (cornerX m).1.1 = 2 ^ m := rfl
    by_cases hxX : x.1 = (2 ^ m, 0)
    · right
      right
      have hx : x = cornerX m := Subtype.ext hxX
      calc a = copyA m x := hxa.symm
        _ = copyA m (cornerX m) := by rw [hx]
        _ = gAB m := rfl
    · left
      refine ⟨x, hxa.symm, ?_, hxX⟩
      omega
  · have hb := reachIn_coord_bound m (cornerO m) j x hxr
    have e1 : (cornerO m).1.1 = 0 := rfl
    have e2 : (cornerO m).1.2 = 0 := rfl
    by_cases hx0 : x.1 = (0, 0)
    · right
      right
      have hx : x = cornerO m := Subtype.ext hx0
      calc a = copyB m x := hxa.symm
        _ = copyB m (cornerO m) := by rw [hx]
        _ = gAB m := (gAB_eq_copyB m).symm
    · right
      left
      refine ⟨x, hxa.symm, hx0, ?_, ?_⟩
      · omega
      · omega

theorem psiAB_coord_copyA (m : ℕ) (x : Pt m) :
    (psiAB m (copyA m x)).1 =
      ((copyA m x).1.1 + 2 ^ m, (copyA m x).1.2) := by
  rw [psiAB_copyA]
  exact Prod.ext (by change x.1.1 + 1 * 2 ^ m = x.1.1 + 2 ^ m; omega)
    (by change x.1.2 + 0 * 2 ^ m = x.1.2; omega)

theorem psiAB_coord_copyB (m : ℕ) (x : Pt m) :
    (psiAB m (copyB m x)).1 =
      ((copyB m x).1.1 + 2 ^ m, (copyB m x).1.2) := by
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  rw [psiAB_copyB]
  exact Prod.ext
    (by change x.1.1 + 1 * 2 ^ (m + 1) = x.1.1 + 1 * 2 ^ m + 2 ^ m; omega)
    (by change x.1.2 + 0 * 2 ^ (m + 1) = x.1.2 + 0 * 2 ^ m; omega)

theorem psiAB_coord_of_rep3 (m : ℕ) (a : Pt (m + 1)) (h : Rep3 m a) :
    (psiAB m a).1 = (a.1.1 + 2 ^ m, a.1.2) := by
  rcases h with ⟨x, rfl, _⟩ | ⟨x, rfl, _⟩ | rfl
  · exact psiAB_coord_copyA m x
  · exact psiAB_coord_copyB m x
  · exact psiAB_coord_copyA m (cornerX m)

/-- Locality of the diagonal block near the glue vertex of copies A and B. -/
theorem blockConnection_pow_diag_glueAB
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (3 ^ m + k) = ax k)
    (hax2 : ∀ k, ax (3 ^ (m + 1) + k) = ax k)
    (r : ℕ) (hr : 4 * r < 2 ^ m) (y : Pt (m + 1))
    (hy : ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (gAB m) j y)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))) ^ k)
          y y =
      (blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax
          (levelOrientation (m + 1 + 1))) ^ k) (psiAB m y) (psiAB m y) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hX1 : 1 ≤ (cornerX m).1.1 := by
    change 1 ≤ 2 ^ m
    omega
  have hO1 : (cornerO m).1.1 < 2 ^ m := by
    change 0 < 2 ^ m
    omega
  have hO2 : (cornerO m).1.2 < 2 ^ m := by
    change 0 < 2 ^ m
    omega
  have hrep : ∀ a, (∃ n ≤ r, ReachIn (ptAdj (m + 1)) y n a) → Rep3 m a :=
    fun a ha => rep3_glueAB m hm r hr a (ball_to_glue m r y a hy ha)
  refine pow_diag_eq_of_closure_embedding (ptAdj (m + 1)) (ptAdj (m + 1 + 1))
    (fun _ _ h => ptAdj_symm h) (fun _ _ h => ptAdj_symm h) y (psiAB m)
    (fun i j h => blockConnection_support_ptAdj (m + 1) θ ax
      (levelOrientation (m + 1)) i j h)
    (fun i j h => blockConnection_support_ptAdj (m + 1 + 1) θ ax
      (levelOrientation (m + 1 + 1)) i j h) r ?_ ?_ ?_ k hk
  · rintro v v' hv hv' h
    have c1 := psiAB_coord_of_rep3 m v (hrep v hv)
    have c2 := psiAB_coord_of_rep3 m v' (hrep v' hv')
    have h' : (psiAB m v).1 = (psiAB m v').1 := congrArg Subtype.val h
    rw [c1, c2] at h'
    have f1 := congrArg Prod.fst h'
    have f2 := congrArg Prod.snd h'
    exact Subtype.ext (Prod.ext (by change v.1.1 = v'.1.1; omega)
      (by change v.1.2 = v'.1.2; omega))
  · rintro a ⟨n, hn, hreach⟩ w hw
    rcases hrep a ⟨n, by omega, hreach⟩ with
      ⟨x, rfl, hx1, hxX⟩ | ⟨x, rfl, hx0, hxb1, hxb2⟩ | rfl
    · rw [psiAB_copyA] at hw
      obtain ⟨x2, hadj, hx2⟩ := closure_glueAB_A m x hx1 hxX w hw
      exact ⟨copyA m x2, (ptAdj_copyA_iff m x x2).2 hadj, by
        rw [psiAB_copyA, hx2]⟩
    · have hxX : x.1 ≠ (2 ^ m, 0) := by
        intro h
        have e : x.1.1 = 2 ^ m := congrArg Prod.fst h
        omega
      have hxY : x.1 ≠ (0, 2 ^ m) := by
        intro h
        have e : x.1.2 = 2 ^ m := congrArg Prod.snd h
        omega
      rw [psiAB_copyB] at hw
      obtain ⟨x2, hadj, hx2⟩ := closure_glueAB_B m x hx0 hxX hxY w hw
      exact ⟨copyB m x2, (ptAdj_copyB_iff m x x2).2 hadj, by
        rw [psiAB_copyB, hx2]⟩
    · rw [psiAB_gAB] at hw
      exact closure_glueAB_glue m hm w hw
  · rintro i j ⟨ni, hni, hi⟩ ⟨nj, hnj, hj⟩
    rcases hrep i ⟨ni, hni, hi⟩ with
      ⟨x, rfl, hx1, hxX⟩ | ⟨x, rfl, hx0, hxb1, hxb2⟩ | rfl <;>
    rcases hrep j ⟨nj, hnj, hj⟩ with
      ⟨x', rfl, hx'1, hx'X⟩ | ⟨x', rfl, hx'0, hx'b1, hx'b2⟩ | rfl
    · exact entry_glueAB_AA m θ ax hax1 x x' hx1
    · exact entry_glueAB_AB m θ ax x x' hx1 hxX hx'0
        (fun h => hxX (eq_corner_of_copyA_eq_copyB m x x' h))
    · exact entry_glueAB_AA m θ ax hax1 x (cornerX m) hx1
    · exact entry_glueAB_BA m θ ax x' x hx'1 hx'X hx0
        (fun h => hx'X (eq_corner_of_copyA_eq_copyB m x' x h.symm))
    · exact entry_glueAB_BB m θ ax hax1 hax2 x x' hxb1 hxb2
    · rw [gAB_eq_copyB m]
      exact entry_glueAB_BB m θ ax hax1 hax2 x (cornerO m) hxb1 hxb2
    · exact entry_glueAB_AA m θ ax hax1 (cornerX m) x' hX1
    · rw [gAB_eq_copyB m]
      exact entry_glueAB_BB m θ ax hax1 hax2 (cornerO m) x' hO1 hO2
    · exact entry_glueAB_AA m θ ax hax1 (cornerX m) (cornerX m) hX1

/-- Local defects near the glue vertex of copies A and B agree at consecutive levels. -/
theorem localDefect_glueAB
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k r : ℕ) (hr : 4 * r < 2 ^ m)
    (hk : k ≤ 2 * r + 1) (y : Pt (m + 1))
    (hy : ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (gAB m) j y) :
    localDefect (m + 1 + 1) θ k (psiAB m y) = localDefect (m + 1) θ k y := by
  unfold localDefect
  rw [← blockConnection_pow_diag_glueAB m hm θ faceAxis
      (fun j => faceAxis_shift_by_three_pow m j hm)
      (fun j => faceAxis_shift_by_three_pow (m + 1) j (by omega)) r hr y hy k hk,
    ← blockConnection_pow_diag_glueAB m hm θ (fun _ => 2) (fun _ => rfl)
      (fun _ => rfl) r hr y hy k hk]

end GeneralFieldTheory
