import GeneralFieldTheory.ClosureLocality
import GeneralFieldTheory.GlueSplit

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The corner `(0, 0)` has degree two at every level. -/
theorem pdeg_cornerO_two (m : ℕ) : pdeg m ((0, 0) : Point) = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hp : ((0, 0) : Point) ∈ vertexOrder m := origin_mem_vertexOrder m
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hpX : ((0, 0) : Point) ≠ ((2 ^ m, 0) : Point) := by
        intro h
        have hx := congrArg Prod.fst h
        change 0 = 2 ^ m at hx
        omega
      have hpY : ((0, 0) : Point) ≠ ((0, 2 ^ m) : Point) := by
        intro h
        have hy := congrArg Prod.snd h
        change 0 = 2 ^ m at hy
        omega
      exact (pdeg_succ_A_local m hp hpX hpY).trans ih

/-- The corner `(2 ^ m, 0)` has degree two at every level. -/
theorem pdeg_cornerX_two (m : ℕ) : pdeg m ((2 ^ m, 0) : Point) = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hp : ((2 ^ m, 0) : Point) ∈ vertexOrder m :=
        xcorner_mem_vertexOrder m
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hp0 : ((2 ^ m, 0) : Point) ≠ (0, 0) := by
        intro h
        have hx := congrArg Prod.fst h
        change 2 ^ m = 0 at hx
        omega
      have hpY : ((2 ^ m, 0) : Point) ≠ ((0, 2 ^ m) : Point) := by
        intro h
        have hx := congrArg Prod.fst h
        change 2 ^ m = 0 at hx
        omega
      have hshift : ((2 ^ (m + 1), 0) : Point) =
          shiftPoint (2 ^ m) 1 0 ((2 ^ m, 0) : Point) := by
        have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
          rw [pow_succ]
          ring
        apply Prod.ext
        · change 2 ^ (m + 1) = 2 ^ m + 1 * 2 ^ m
          omega
        · change 0 = 0 + 0 * 2 ^ m
          omega
      calc
        pdeg (m + 1) ((2 ^ (m + 1), 0) : Point) =
            pdeg (m + 1) (shiftPoint (2 ^ m) 1 0 ((2 ^ m, 0) : Point)) := by
              rw [hshift]
        _ = pdeg m ((2 ^ m, 0) : Point) :=
          pdeg_succ_B_local m hp hp0 hpY
        _ = 2 := ih

/-- The glue vertex of copies A and B has degree four at every level. -/
theorem pdeg_glueAB (m : ℕ) : pdeg (m + 1) ((2 ^ m, 0) : Point) = 4 := by
  have h := pdeg_succ m ((2 ^ m, 0) : Point)
  have h1 : pdeg m ((2 ^ m, 0) : Point) = 2 := pdeg_cornerX_two m
  have h2 : pdeg m ((0, 0) : Point) = 2 := pdeg_cornerO_two m
  have c1 := xcorner_mem_vertexOrder m
  have c2 := origin_mem_vertexOrder m
  have c3 : ¬ (2 ^ m ≤ 0) := by
    have := Nat.two_pow_pos m
    omega
  simp [List.mem_toFinset, c1, c2, c3, h1, h2] at h
  omega

theorem pointBlockDegree_gAB (m : ℕ) :
    pointBlockDegree (m + 1) (gAB m) = 4 := by
  unfold pointBlockDegree
  change ((pdeg (m + 1) ((2 ^ m, 0) : Point) : ℕ) : ℂ) = 4
  rw [pdeg_glueAB]
  norm_num

/-- The degrees at the glue vertices of consecutive levels agree. -/
theorem pointBlockDegree_gAB_succ (m : ℕ) :
    pointBlockDegree (m + 1 + 1) (gAB (m + 1)) =
      pointBlockDegree (m + 1) (gAB m) := by
  rw [pointBlockDegree_gAB (m + 1), pointBlockDegree_gAB m]

open Classical in
/--
The translation by `2 ^ m` in the first coordinate from `SG(m+1)` to `SG(m+2)`,
defined where the translated point exists and arbitrarily elsewhere.
-/
noncomputable def psiAB (m : ℕ) (y : Pt (m + 1)) : Pt (m + 2) :=
  if h : ((y.1.1 + 2 ^ m, y.1.2) : Point) ∈ vertexOrder (m + 2) then
    ⟨(y.1.1 + 2 ^ m, y.1.2), List.mem_toFinset.mpr h⟩
  else cornerO (m + 2)

theorem psiAB_eq_of_coord (m : ℕ) (y : Pt (m + 1)) (z : Pt (m + 2))
    (h : z.1 = (y.1.1 + 2 ^ m, y.1.2)) : psiAB m y = z := by
  unfold psiAB
  have hm : ((y.1.1 + 2 ^ m, y.1.2) : Point) ∈ vertexOrder (m + 2) := by
    rw [← h]
    exact List.mem_toFinset.mp z.2
  rw [dif_pos hm]
  exact Subtype.ext h.symm

/-- On the image of copy A the translation is `copyA ∘ copyB`. -/
theorem psiAB_copyA (m : ℕ) (x : Pt m) :
    psiAB m (copyA m x) = copyA (m + 1) (copyB m x) := by
  apply psiAB_eq_of_coord
  apply Prod.ext
  · change x.1.1 + 1 * 2 ^ m = x.1.1 + 2 ^ m
    omega
  · change x.1.2 + 0 * 2 ^ m = x.1.2
    omega

/-- On the image of copy B the translation is `copyB ∘ copyA`. -/
theorem psiAB_copyB (m : ℕ) (x : Pt m) :
    psiAB m (copyB m x) = copyB (m + 1) (copyA m x) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  apply psiAB_eq_of_coord
  apply Prod.ext
  · change x.1.1 + 1 * 2 ^ (m + 1) = x.1.1 + 1 * 2 ^ m + 2 ^ m
    omega
  · change x.1.2 + 0 * 2 ^ (m + 1) = x.1.2 + 0 * 2 ^ m
    omega

theorem copyB_cornerX_eq (m : ℕ) : copyB m (cornerX m) = cornerX (m + 1) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  apply Subtype.ext
  apply Prod.ext
  · change 2 ^ m + 1 * 2 ^ m = 2 ^ (m + 1)
    omega
  · change 0 + 0 * 2 ^ m = 0
    omega

/-- The translation sends the glue vertex of level `m+1` to that of level `m+2`. -/
theorem psiAB_gAB (m : ℕ) : psiAB m (gAB m) = gAB (m + 1) := by
  unfold gAB
  rw [psiAB_copyA, copyB_cornerX_eq]

end GeneralFieldTheory
