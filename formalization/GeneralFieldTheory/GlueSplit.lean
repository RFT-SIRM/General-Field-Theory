import GeneralFieldTheory.RecurrenceReduction

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The corner `(0, 0)` of `SG(m)` as a point. -/
def cornerO (m : ℕ) : Pt m :=
  ⟨(0, 0), List.mem_toFinset.mpr (origin_mem_vertexOrder m)⟩

/-- The corner `(2^m, 0)` of `SG(m)` as a point. -/
def cornerX (m : ℕ) : Pt m :=
  ⟨(2 ^ m, 0), List.mem_toFinset.mpr (xcorner_mem_vertexOrder m)⟩

/-- The glue vertex of copies A and B in `SG(m+1)`. -/
def gAB (m : ℕ) : Pt (m + 1) := copyA m (cornerX m)

theorem gAB_eq_copyB (m : ℕ) : gAB m = copyB m (cornerO m) := by
  apply Subtype.ext
  apply Prod.ext
  · change 2 ^ m = 0 + 1 * 2 ^ m
    omega
  · change 0 = 0 + 0 * 2 ^ m
    omega

/-- A neighbour of the glue vertex `gAB` is not a point of copy C. -/
theorem no_C_neighbor_gAB (m : ℕ) (hm : 1 ≤ m) (v : Pt (m + 1))
    (h : ptAdj (m + 1) (gAB m) v) :
    ¬ ∃ w ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 w = v.1 := by
  rintro ⟨w, hw, hwe⟩
  have hstep := EdgeB_step_bound (m + 1) (gAB m).1 v.1 h
  have e2 : (gAB m).1.2 = 0 := rfl
  have f2 : w.2 + 1 * 2 ^ m = v.1.2 := congrArg Prod.snd hwe
  have h2 : 2 ≤ 2 ^ m :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

/--
Walks of length at most `N` from the glue vertex `gAB` stay inside copy A or
copy B, and the last part of the walk lifts to a walk from the corresponding
corner of `SG(m)`.
-/
theorem reach_glueAB_split (m : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : 2 * N < 2 ^ m) :
    ∀ n ≤ N, ∀ v : Pt (m + 1), ReachIn (ptAdj (m + 1)) (gAB m) n v →
      (∃ j ≤ n, ∃ x : Pt m, copyA m x = v ∧
          ReachIn (ptAdj m) (cornerX m) j x) ∨
      (∃ j ≤ n, ∃ x : Pt m, copyB m x = v ∧
          ReachIn (ptAdj m) (cornerO m) j x) := by
  intro n
  induction n with
  | zero =>
      intro _ v hv
      left
      refine ⟨0, le_refl _, cornerX m, ?_, (reachIn_zero (ptAdj m) _ _).2 rfl⟩
      exact ((reachIn_zero (ptAdj (m + 1)) (gAB m) v).1 hv).symm
  | succ n ih =>
      intro hn v hv
      obtain ⟨u, hu, hadj⟩ := (reachIn_succ (ptAdj (m + 1)) (gAB m) n v).1 hv
      rcases ih (by omega) u hu with
        ⟨j, hj, x, hxu, hreach⟩ | ⟨j, hj, x, hxu, hreach⟩
      · subst hxu
        by_cases hvA : v.1 ∈ vertexOrder m
        · obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyA m x' = v :=
            ⟨⟨v.1, List.mem_toFinset.mpr hvA⟩, Subtype.ext rfl⟩
          left
          refine ⟨j + 1, by omega, x', hx',
            (reachIn_succ (ptAdj m) (cornerX m) j x').2 ⟨x, hreach, ?_⟩⟩
          rw [← ptAdj_copyA_iff, hx']
          exact hadj
        · have hbd := ptAdj_boundary_copyA m (copyA m x) v hadj
            (List.mem_toFinset.mp x.2) hvA
          rcases hbd with hX | hY
          · have hxX : x = cornerX m := Subtype.ext hX
            subst hxX
            have hadj' : ptAdj (m + 1) (gAB m) v := hadj
            have hnC := no_C_neighbor_gAB m hm v hadj'
            have hvmem : v.1 ∈ vertexOrder (m + 1) := List.mem_toFinset.mp v.2
            rcases (mem_vertexOrder_succ_iff m v.1).1 hvmem with hA' | hB' | hC'
            · exact absurd hA' hvA
            · obtain ⟨w, hw, hwe⟩ := List.mem_map.1 hB'
              obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyB m x' = v :=
                ⟨⟨w, List.mem_toFinset.mpr hw⟩, Subtype.ext hwe⟩
              right
              refine ⟨1, by omega, x', hx',
                (reachIn_succ (ptAdj m) (cornerO m) 0 x').2
                  ⟨cornerO m, (reachIn_zero (ptAdj m) _ _).2 rfl, ?_⟩⟩
              rw [← ptAdj_copyB_iff, hx', ← gAB_eq_copyB]
              exact hadj'
            · exact absurd (List.mem_map.1 hC') hnC
          · exfalso
            have hb := reachIn_coord_bound m (cornerX m) j x hreach
            have e : x.1.2 = 2 ^ m := congrArg Prod.snd hY
            have eX : (cornerX m).1.2 = 0 := rfl
            omega
      · subst hxu
        by_cases hvB : ∃ w ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 w = v.1
        · obtain ⟨w, hw, hwe⟩ := hvB
          obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyB m x' = v :=
            ⟨⟨w, List.mem_toFinset.mpr hw⟩, Subtype.ext hwe⟩
          right
          refine ⟨j + 1, by omega, x', hx',
            (reachIn_succ (ptAdj m) (cornerO m) j x').2 ⟨x, hreach, ?_⟩⟩
          rw [← ptAdj_copyB_iff, hx']
          exact hadj
        · have hbd := ptAdj_boundary_copyB m (copyB m x) v hadj
            ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩ hvB
          rcases hbd with hX | hY
          · have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hX
            have e2 : x.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd hX
            have hxO : x = cornerO m :=
              Subtype.ext (Prod.ext (by change x.1.1 = 0; omega)
                (by change x.1.2 = 0; omega))
            subst hxO
            have hadj' : ptAdj (m + 1) (gAB m) v := by
              rw [gAB_eq_copyB]
              exact hadj
            have hnC := no_C_neighbor_gAB m hm v hadj'
            have hvmem : v.1 ∈ vertexOrder (m + 1) := List.mem_toFinset.mp v.2
            rcases (mem_vertexOrder_succ_iff m v.1).1 hvmem with hA' | hB' | hC'
            · obtain ⟨x', hx'⟩ : ∃ x' : Pt m, copyA m x' = v :=
                ⟨⟨v.1, List.mem_toFinset.mpr hA'⟩, Subtype.ext rfl⟩
              left
              refine ⟨1, by omega, x', hx',
                (reachIn_succ (ptAdj m) (cornerX m) 0 x').2
                  ⟨cornerX m, (reachIn_zero (ptAdj m) _ _).2 rfl, ?_⟩⟩
              rw [← ptAdj_copyA_iff, hx']
              exact hadj'
            · exact absurd (List.mem_map.1 hB') hvB
            · exact absurd (List.mem_map.1 hC') hnC
          · exfalso
            have hb := reachIn_coord_bound m (cornerO m) j x hreach
            have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hY
            have e2 : x.1.2 + 0 * 2 ^ m = 2 ^ m := congrArg Prod.snd hY
            have eO : (cornerO m).1.2 = 0 := rfl
            omega

end GeneralFieldTheory
