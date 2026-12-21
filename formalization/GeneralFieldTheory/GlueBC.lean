import GeneralFieldTheory.FlipCompat

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The glue vertex of copies B and C in `SG(m+1)`. -/
def gBC (m : ℕ) : Pt (m + 1) := copyB m (cornerY m)

theorem gBC_eq_copyC (m : ℕ) : gBC m = copyC m (cornerX m) := by
  apply Subtype.ext
  apply Prod.ext
  · change 0 + 1 * 2 ^ m = 2 ^ m + 0 * 2 ^ m
    omega
  · change 2 ^ m + 0 * 2 ^ m = 0 + 1 * 2 ^ m
    omega

/-- The glue vertex of copies B and C has degree four at every level. -/
theorem pdeg_glueBC (m : ℕ) : pdeg (m + 1) ((2 ^ m, 2 ^ m) : Point) = 4 := by
  have h := pdeg_succ m ((2 ^ m, 2 ^ m) : Point)
  have h1 : pdeg m ((0, 2 ^ m) : Point) = 2 := pdeg_cornerY_two m
  have h2 : pdeg m ((2 ^ m, 0) : Point) = 2 := pdeg_cornerX_two m
  have c1 := ycorner_mem_vertexOrder m
  have c2 := xcorner_mem_vertexOrder m
  have c3 : ((2 ^ m, 2 ^ m) : Point) ∉ vertexOrder m := by
    intro hmem
    have hs := vertexOrder_sum_le m _ hmem
    have hpos := Nat.two_pow_pos m
    change 2 ^ m + 2 ^ m ≤ 2 ^ m at hs
    omega
  simp [List.mem_toFinset, c1, c2, c3, h1, h2] at h
  omega

theorem pointBlockDegree_gBC (m : ℕ) : pointBlockDegree (m + 1) (gBC m) = 4 := by
  have hco : (gBC m).1 = ((2 ^ m, 2 ^ m) : Point) := by
    apply Prod.ext
    · change 0 + 1 * 2 ^ m = 2 ^ m
      omega
    · change 2 ^ m + 0 * 2 ^ m = 2 ^ m
      omega
  unfold pointBlockDegree
  change ((pdeg (m + 1) (gBC m).1 : ℕ) : ℂ) = 4
  rw [hco, pdeg_glueBC]
  norm_num

theorem pointBlockDegree_gBC_succ (m : ℕ) :
    pointBlockDegree (m + 1 + 1) (gBC (m + 1)) =
      pointBlockDegree (m + 1) (gBC m) := by
  rw [pointBlockDegree_gBC (m + 1), pointBlockDegree_gBC m]

/-- A neighbour of the glue vertex `gBC` is not a point of copy A. -/
theorem no_A_neighbor_gBC (m : ℕ) (hm : 2 ≤ m) (v : Pt (m + 1))
    (h : ptAdj (m + 1) (gBC m) v) : v.1 ∉ vertexOrder m := by
  intro hv
  have hsum := vertexOrder_sum_le m v.1 hv
  have hstep := EdgeB_step_bound (m + 1) (gBC m).1 v.1 h
  have e1 : (gBC m).1.1 = 2 ^ m := by
    change 0 + 1 * 2 ^ m = 2 ^ m
    omega
  have e2 : (gBC m).1.2 = 2 ^ m := by
    change 2 ^ m + 0 * 2 ^ m = 2 ^ m
    omega
  have h4 : 4 ≤ 2 ^ m :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

/--
Walks of length at most `N` from the glue vertex `gBC` stay inside copy B or
copy C, and the last part of the walk lifts to a walk from the corresponding
corner of `SG(m)`.
-/
theorem reach_glueBC_split (m : ℕ) (hm : 2 ≤ m) (N : ℕ) (hN : 2 * N < 2 ^ m) :
    ∀ n ≤ N, ∀ v : Pt (m + 1), ReachIn (ptAdj (m + 1)) (gBC m) n v →
      (∃ j ≤ n, ∃ x : Pt m, copyB m x = v ∧
          ReachIn (ptAdj m) (cornerY m) j x) ∨
      (∃ j ≤ n, ∃ x : Pt m, copyC m x = v ∧
          ReachIn (ptAdj m) (cornerX m) j x) := by
  intro n
  induction n with
  | zero =>
      intro _ v hv
      left
      refine ⟨0, le_refl _, cornerY m, ?_, (reachIn_zero (ptAdj m) _ _).2 rfl⟩
      exact ((reachIn_zero (ptAdj (m + 1)) (gBC m) v).1 hv).symm
  | succ n ih =>
      intro hn v hv
      obtain ⟨u, hu, hadj⟩ := (reachIn_succ (ptAdj (m + 1)) (gBC m) n v).1 hv
      rcases ih (by omega) u hu with
        ⟨j, hj, x, hxu, hreach⟩ | ⟨j, hj, x, hxu, hreach⟩
      · subst hxu
        by_cases hvB : ∃ w ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 w = v.1
        · obtain ⟨w, hw, hwe⟩ := hvB
          obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyB m x' = v :=
            ⟨⟨w, List.mem_toFinset.mpr hw⟩, Subtype.ext hwe⟩
          left
          refine ⟨j + 1, by omega, x', hx',
            (reachIn_succ (ptAdj m) (cornerY m) j x').2 ⟨x, hreach, ?_⟩⟩
          rw [← ptAdj_copyB_iff, hx']
          exact hadj
        · have hbd := ptAdj_boundary_copyB m (copyB m x) v hadj
            ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩ hvB
          rcases hbd with hX | hY
          · exfalso
            have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hX
            have e2 : x.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd hX
            have hb := reachIn_coord_bound m (cornerY m) j x hreach
            have eY : (cornerY m).1.2 = 2 ^ m := rfl
            omega
          · have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hY
            have e2 : x.1.2 + 0 * 2 ^ m = 2 ^ m := congrArg Prod.snd hY
            have hxY : x = cornerY m :=
              Subtype.ext (Prod.ext (by change x.1.1 = 0; omega)
                (by change x.1.2 = 2 ^ m; omega))
            subst hxY
            have hadj' : ptAdj (m + 1) (gBC m) v := hadj
            have hnA := no_A_neighbor_gBC m hm v hadj'
            have hvmem : v.1 ∈ vertexOrder (m + 1) := List.mem_toFinset.mp v.2
            rcases (mem_vertexOrder_succ_iff m v.1).1 hvmem with hA' | hB' | hC'
            · exact absurd hA' hnA
            · exact absurd (List.mem_map.1 hB') hvB
            · obtain ⟨w, hw, hwe⟩ := List.mem_map.1 hC'
              obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyC m x' = v :=
                ⟨⟨w, List.mem_toFinset.mpr hw⟩, Subtype.ext hwe⟩
              right
              refine ⟨1, by omega, x', hx',
                (reachIn_succ (ptAdj m) (cornerX m) 0 x').2
                  ⟨cornerX m, (reachIn_zero (ptAdj m) _ _).2 rfl, ?_⟩⟩
              rw [← ptAdj_copyC_iff, hx', ← gBC_eq_copyC]
              exact hadj'
      · subst hxu
        by_cases hvC : ∃ w ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 w = v.1
        · obtain ⟨w, hw, hwe⟩ := hvC
          obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyC m x' = v :=
            ⟨⟨w, List.mem_toFinset.mpr hw⟩, Subtype.ext hwe⟩
          right
          refine ⟨j + 1, by omega, x', hx',
            (reachIn_succ (ptAdj m) (cornerX m) j x').2 ⟨x, hreach, ?_⟩⟩
          rw [← ptAdj_copyC_iff, hx']
          exact hadj
        · have hbd := ptAdj_boundary_copyC m (copyC m x) v hadj
            ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩ hvC
          rcases hbd with hY | hXY
          · exfalso
            have e1 : x.1.1 + 0 * 2 ^ m = 0 := congrArg Prod.fst hY
            have hb := reachIn_coord_bound m (cornerX m) j x hreach
            have eX : (cornerX m).1.1 = 2 ^ m := rfl
            omega
          · have e1 : x.1.1 + 0 * 2 ^ m = 2 ^ m := congrArg Prod.fst hXY
            have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hXY
            have hxX : x = cornerX m :=
              Subtype.ext (Prod.ext (by change x.1.1 = 2 ^ m; omega)
                (by change x.1.2 = 0; omega))
            subst hxX
            have hadj' : ptAdj (m + 1) (gBC m) v := by
              rw [gBC_eq_copyC]
              exact hadj
            have hnA := no_A_neighbor_gBC m hm v hadj'
            have hvmem : v.1 ∈ vertexOrder (m + 1) := List.mem_toFinset.mp v.2
            rcases (mem_vertexOrder_succ_iff m v.1).1 hvmem with hA' | hB' | hC'
            · exact absurd hA' hnA
            · obtain ⟨w, hw, hwe⟩ := List.mem_map.1 hB'
              obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyB m x' = v :=
                ⟨⟨w, List.mem_toFinset.mpr hw⟩, Subtype.ext hwe⟩
              left
              refine ⟨1, by omega, x', hx',
                (reachIn_succ (ptAdj m) (cornerY m) 0 x').2
                  ⟨cornerY m, (reachIn_zero (ptAdj m) _ _).2 rfl, ?_⟩⟩
              rw [← ptAdj_copyB_iff, hx']
              exact hadj'
            · exact absurd (List.mem_map.1 hC') hvC

open Classical in
/--
The translation by `(2 ^ m, 2 ^ m)` from `SG(m+1)` to `SG(m+2)`, defined where
the translated point exists and arbitrarily elsewhere.
-/
noncomputable def psiBC (m : ℕ) (y : Pt (m + 1)) : Pt (m + 2) :=
  if h : ((y.1.1 + 2 ^ m, y.1.2 + 2 ^ m) : Point) ∈ vertexOrder (m + 2) then
    ⟨(y.1.1 + 2 ^ m, y.1.2 + 2 ^ m), List.mem_toFinset.mpr h⟩
  else cornerO (m + 2)

theorem psiBC_eq_of_coord (m : ℕ) (y : Pt (m + 1)) (z : Pt (m + 2))
    (h : z.1 = (y.1.1 + 2 ^ m, y.1.2 + 2 ^ m)) : psiBC m y = z := by
  unfold psiBC
  have hm : ((y.1.1 + 2 ^ m, y.1.2 + 2 ^ m) : Point) ∈ vertexOrder (m + 2) := by
    rw [← h]
    exact List.mem_toFinset.mp z.2
  rw [dif_pos hm]
  exact Subtype.ext h.symm

theorem psiBC_copyB (m : ℕ) (x : Pt m) :
    psiBC m (copyB m x) = copyB (m + 1) (copyC m x) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  apply psiBC_eq_of_coord
  apply Prod.ext
  · change x.1.1 + 0 * 2 ^ m + 1 * 2 ^ (m + 1) = x.1.1 + 1 * 2 ^ m + 2 ^ m
    omega
  · change x.1.2 + 1 * 2 ^ m + 0 * 2 ^ (m + 1) = x.1.2 + 0 * 2 ^ m + 2 ^ m
    omega

theorem psiBC_copyC (m : ℕ) (x : Pt m) :
    psiBC m (copyC m x) = copyC (m + 1) (copyB m x) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  apply psiBC_eq_of_coord
  apply Prod.ext
  · change x.1.1 + 1 * 2 ^ m + 0 * 2 ^ (m + 1) = x.1.1 + 0 * 2 ^ m + 2 ^ m
    omega
  · change x.1.2 + 0 * 2 ^ m + 1 * 2 ^ (m + 1) = x.1.2 + 1 * 2 ^ m + 2 ^ m
    omega

theorem copyB_cornerX_eq' (m : ℕ) : copyB m (cornerX m) = cornerX (m + 1) :=
  copyB_cornerX_eq m

/-- The translation sends the glue vertex of level `m+1` to that of level `m+2`. -/
theorem psiBC_gBC (m : ℕ) : psiBC m (gBC m) = gBC (m + 1) := by
  unfold gBC
  rw [psiBC_copyB, copyC_cornerY_eq]

end GeneralFieldTheory
