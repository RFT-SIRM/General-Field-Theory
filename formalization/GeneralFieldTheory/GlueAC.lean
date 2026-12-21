import GeneralFieldTheory.CopyCExt

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The glue vertex of copies A and C in `SG(m+1)`. -/
def gAC (m : ℕ) : Pt (m + 1) := copyA m (cornerY m)

theorem gAC_eq_copyC (m : ℕ) : gAC m = copyC m (cornerO m) := by
  apply Subtype.ext
  apply Prod.ext
  · change 0 = 0 + 0 * 2 ^ m
    omega
  · change 2 ^ m = 0 + 1 * 2 ^ m
    omega

theorem pointBlockDegree_gAC (m : ℕ) : pointBlockDegree (m + 1) (gAC m) = 4 := by
  unfold pointBlockDegree
  change ((pdeg (m + 1) ((0, 2 ^ m) : Point) : ℕ) : ℂ) = 4
  rw [pdeg_glueAC]
  norm_num

theorem pointBlockDegree_gAC_succ (m : ℕ) :
    pointBlockDegree (m + 1 + 1) (gAC (m + 1)) =
      pointBlockDegree (m + 1) (gAC m) := by
  rw [pointBlockDegree_gAC (m + 1), pointBlockDegree_gAC m]

/-- A neighbour of the glue vertex `gAC` is not a point of copy B. -/
theorem no_B_neighbor_gAC (m : ℕ) (hm : 1 ≤ m) (v : Pt (m + 1))
    (h : ptAdj (m + 1) (gAC m) v) :
    ¬ ∃ w ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 w = v.1 := by
  rintro ⟨w, hw, hwe⟩
  have hstep := EdgeB_step_bound (m + 1) (gAC m).1 v.1 h
  have e1 : (gAC m).1.1 = 0 := rfl
  have f1 : w.1 + 1 * 2 ^ m = v.1.1 := congrArg Prod.fst hwe
  have h2 : 2 ≤ 2 ^ m :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

/--
Walks of length at most `N` from the glue vertex `gAC` stay inside copy A or
copy C, and the last part of the walk lifts to a walk from the corresponding
corner of `SG(m)`.
-/
theorem reach_glueAC_split (m : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : 2 * N < 2 ^ m) :
    ∀ n ≤ N, ∀ v : Pt (m + 1), ReachIn (ptAdj (m + 1)) (gAC m) n v →
      (∃ j ≤ n, ∃ x : Pt m, copyA m x = v ∧
          ReachIn (ptAdj m) (cornerY m) j x) ∨
      (∃ j ≤ n, ∃ x : Pt m, copyC m x = v ∧
          ReachIn (ptAdj m) (cornerO m) j x) := by
  intro n
  induction n with
  | zero =>
      intro _ v hv
      left
      refine ⟨0, le_refl _, cornerY m, ?_, (reachIn_zero (ptAdj m) _ _).2 rfl⟩
      exact ((reachIn_zero (ptAdj (m + 1)) (gAC m) v).1 hv).symm
  | succ n ih =>
      intro hn v hv
      obtain ⟨u, hu, hadj⟩ := (reachIn_succ (ptAdj (m + 1)) (gAC m) n v).1 hv
      rcases ih (by omega) u hu with
        ⟨j, hj, x, hxu, hreach⟩ | ⟨j, hj, x, hxu, hreach⟩
      · subst hxu
        by_cases hvA : v.1 ∈ vertexOrder m
        · obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyA m x' = v :=
            ⟨⟨v.1, List.mem_toFinset.mpr hvA⟩, Subtype.ext rfl⟩
          left
          refine ⟨j + 1, by omega, x', hx',
            (reachIn_succ (ptAdj m) (cornerY m) j x').2 ⟨x, hreach, ?_⟩⟩
          rw [← ptAdj_copyA_iff, hx']
          exact hadj
        · have hbd := ptAdj_boundary_copyA m (copyA m x) v hadj
            (List.mem_toFinset.mp x.2) hvA
          rcases hbd with hX | hY
          · exfalso
            have hb := reachIn_coord_bound m (cornerY m) j x hreach
            have e : x.1.1 = 2 ^ m := congrArg Prod.fst hX
            have eY : (cornerY m).1.1 = 0 := rfl
            omega
          · have hxY : x = cornerY m := Subtype.ext hY
            subst hxY
            have hadj' : ptAdj (m + 1) (gAC m) v := hadj
            have hnB := no_B_neighbor_gAC m hm v hadj'
            have hvmem : v.1 ∈ vertexOrder (m + 1) := List.mem_toFinset.mp v.2
            rcases (mem_vertexOrder_succ_iff m v.1).1 hvmem with hA' | hB' | hC'
            · exact absurd hA' hvA
            · exact absurd (List.mem_map.1 hB') hnB
            · obtain ⟨w, hw, hwe⟩ := List.mem_map.1 hC'
              obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyC m x' = v :=
                ⟨⟨w, List.mem_toFinset.mpr hw⟩, Subtype.ext hwe⟩
              right
              refine ⟨1, by omega, x', hx',
                (reachIn_succ (ptAdj m) (cornerO m) 0 x').2
                  ⟨cornerO m, (reachIn_zero (ptAdj m) _ _).2 rfl, ?_⟩⟩
              rw [← ptAdj_copyC_iff, hx', ← gAC_eq_copyC]
              exact hadj'
      · subst hxu
        by_cases hvC : ∃ w ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 w = v.1
        · obtain ⟨w, hw, hwe⟩ := hvC
          obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyC m x' = v :=
            ⟨⟨w, List.mem_toFinset.mpr hw⟩, Subtype.ext hwe⟩
          right
          refine ⟨j + 1, by omega, x', hx',
            (reachIn_succ (ptAdj m) (cornerO m) j x').2 ⟨x, hreach, ?_⟩⟩
          rw [← ptAdj_copyC_iff, hx']
          exact hadj
        · have hbd := ptAdj_boundary_copyC m (copyC m x) v hadj
            ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩ hvC
          rcases hbd with hY | hXY
          · have e1 : x.1.1 + 0 * 2 ^ m = 0 := congrArg Prod.fst hY
            have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hY
            have hxO : x = cornerO m :=
              Subtype.ext (Prod.ext (by change x.1.1 = 0; omega)
                (by change x.1.2 = 0; omega))
            subst hxO
            have hadj' : ptAdj (m + 1) (gAC m) v := by
              rw [gAC_eq_copyC]
              exact hadj
            have hnB := no_B_neighbor_gAC m hm v hadj'
            have hvmem : v.1 ∈ vertexOrder (m + 1) := List.mem_toFinset.mp v.2
            rcases (mem_vertexOrder_succ_iff m v.1).1 hvmem with hA' | hB' | hC'
            · obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyA m x' = v :=
                ⟨⟨v.1, List.mem_toFinset.mpr hA'⟩, Subtype.ext rfl⟩
              left
              refine ⟨1, by omega, x', hx',
                (reachIn_succ (ptAdj m) (cornerY m) 0 x').2
                  ⟨cornerY m, (reachIn_zero (ptAdj m) _ _).2 rfl, ?_⟩⟩
              rw [← ptAdj_copyA_iff, hx']
              exact hadj'
            · exact absurd (List.mem_map.1 hB') hnB
            · exact absurd (List.mem_map.1 hC') hvC
          · exfalso
            have hb := reachIn_coord_bound m (cornerO m) j x hreach
            have e1 : x.1.1 + 0 * 2 ^ m = 2 ^ m := congrArg Prod.fst hXY
            have eO : (cornerO m).1.1 = 0 := rfl
            omega

open Classical in
/--
The translation by `2 ^ m` in the second coordinate from `SG(m+1)` to `SG(m+2)`,
defined where the translated point exists and arbitrarily elsewhere.
-/
noncomputable def psiAC (m : ℕ) (y : Pt (m + 1)) : Pt (m + 2) :=
  if h : ((y.1.1, y.1.2 + 2 ^ m) : Point) ∈ vertexOrder (m + 2) then
    ⟨(y.1.1, y.1.2 + 2 ^ m), List.mem_toFinset.mpr h⟩
  else cornerO (m + 2)

theorem psiAC_eq_of_coord (m : ℕ) (y : Pt (m + 1)) (z : Pt (m + 2))
    (h : z.1 = (y.1.1, y.1.2 + 2 ^ m)) : psiAC m y = z := by
  unfold psiAC
  have hm : ((y.1.1, y.1.2 + 2 ^ m) : Point) ∈ vertexOrder (m + 2) := by
    rw [← h]
    exact List.mem_toFinset.mp z.2
  rw [dif_pos hm]
  exact Subtype.ext h.symm

theorem psiAC_copyA (m : ℕ) (x : Pt m) :
    psiAC m (copyA m x) = copyA (m + 1) (copyC m x) := by
  apply psiAC_eq_of_coord
  apply Prod.ext
  · change x.1.1 + 0 * 2 ^ m = x.1.1
    omega
  · change x.1.2 + 1 * 2 ^ m = x.1.2 + 2 ^ m
    omega

theorem psiAC_copyC (m : ℕ) (x : Pt m) :
    psiAC m (copyC m x) = copyC (m + 1) (copyA m x) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  apply psiAC_eq_of_coord
  apply Prod.ext
  · change x.1.1 + 0 * 2 ^ (m + 1) = x.1.1 + 0 * 2 ^ m
    omega
  · change x.1.2 + 1 * 2 ^ (m + 1) = x.1.2 + 1 * 2 ^ m + 2 ^ m
    omega

theorem copyC_cornerY_eq (m : ℕ) : copyC m (cornerY m) = cornerY (m + 1) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  apply Subtype.ext
  apply Prod.ext
  · change 0 + 0 * 2 ^ m = 0
    omega
  · change 2 ^ m + 1 * 2 ^ m = 2 ^ (m + 1)
    omega

/-- The translation sends the glue vertex of level `m+1` to that of level `m+2`. -/
theorem psiAC_gAC (m : ℕ) : psiAC m (gAC m) = gAC (m + 1) := by
  unfold gAC
  rw [psiAC_copyA, copyC_cornerY_eq]

end GeneralFieldTheory
