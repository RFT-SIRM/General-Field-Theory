import GeneralFieldTheory.GlueAB

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

theorem copyA_cornerO (m : ℕ) : copyA m (cornerO m) = cornerO (m + 1) :=
  Subtype.ext rfl

/--
Closure on the A side: a neighbour of the translated image of a vertex of copy A
(other than the glue vertex, and away from the second coordinate axis) is the
translated image of a neighbour.
-/
theorem closure_glueAB_A (m : ℕ) (x : Pt m) (hx1 : 1 ≤ x.1.1)
    (hxX : x.1 ≠ (2 ^ m, 0)) (w : Pt (m + 2))
    (hw : ptAdj (m + 2) (copyA (m + 1) (copyB m x)) w) :
    ∃ x2 : Pt m, ptAdj m x x2 ∧ copyA (m + 1) (copyB m x2) = w := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hwA : w.1 ∈ vertexOrder (m + 1) := by
    by_contra hwA
    have hb := ptAdj_boundary_copyA (m + 1) (copyA (m + 1) (copyB m x)) w hw
      (List.mem_toFinset.mp (copyB m x).2) hwA
    rcases hb with hb | hb
    · have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.fst hb
      have e2 : x.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd hb
      apply hxX
      exact Prod.ext (by change x.1.1 = 2 ^ m; omega)
        (by change x.1.2 = 0; omega)
    · have e1 : x.1.1 + 1 * 2 ^ m = 0 := congrArg Prod.fst hb
      omega
  obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyA (m + 1) u2 = w :=
    ⟨⟨w.1, List.mem_toFinset.mpr hwA⟩, Subtype.ext rfl⟩
  subst hu2
  have h1 : ptAdj (m + 1) (copyB m x) u2 :=
    (ptAdj_copyA_iff (m + 1) (copyB m x) u2).1 hw
  have hu2B : ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 p = u2.1 := by
    by_contra hnB
    have hb := ptAdj_boundary_copyB m (copyB m x) u2 h1
      ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩ hnB
    rcases hb with hb | hb
    · have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
      omega
    · have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
      omega
  obtain ⟨p, hp, hpe⟩ := hu2B
  obtain ⟨x2, hx2⟩ : ∃ x2 : Pt m, copyB m x2 = u2 :=
    ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
  subst hx2
  exact ⟨x2, (ptAdj_copyB_iff m x x2).1 h1, rfl⟩

/-- Closure on the B side, away from the glue vertex and the other corners. -/
theorem closure_glueAB_B (m : ℕ) (x : Pt m) (hx0 : x.1 ≠ (0, 0))
    (hxX : x.1 ≠ (2 ^ m, 0)) (hxY : x.1 ≠ (0, 2 ^ m)) (w : Pt (m + 2))
    (hw : ptAdj (m + 2) (copyB (m + 1) (copyA m x)) w) :
    ∃ x2 : Pt m, ptAdj m x x2 ∧ copyB (m + 1) (copyA m x2) = w := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hsum := vertexOrder_sum_le m x.1 (List.mem_toFinset.mp x.2)
  have hwB : ∃ p ∈ vertexOrder (m + 1),
      shiftPoint (2 ^ (m + 1)) 1 0 p = w.1 := by
    by_contra hnB
    have hb := ptAdj_boundary_copyB (m + 1) (copyB (m + 1) (copyA m x)) w hw
      ⟨(copyA m x).1, List.mem_toFinset.mp (copyA m x).2, rfl⟩ hnB
    rcases hb with hb | hb
    · have e1 : x.1.1 + 1 * 2 ^ (m + 1) = 2 ^ (m + 1) := congrArg Prod.fst hb
      have e2 : x.1.2 + 0 * 2 ^ (m + 1) = 0 := congrArg Prod.snd hb
      apply hx0
      exact Prod.ext (by change x.1.1 = 0; omega)
        (by change x.1.2 = 0; omega)
    · have e2 : x.1.2 + 0 * 2 ^ (m + 1) = 2 ^ (m + 1) := congrArg Prod.snd hb
      omega
  obtain ⟨p, hp, hpe⟩ := hwB
  obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyB (m + 1) u2 = w :=
    ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
  subst hu2
  have h1 : ptAdj (m + 1) (copyA m x) u2 :=
    (ptAdj_copyB_iff (m + 1) (copyA m x) u2).1 hw
  have hu2A : u2.1 ∈ vertexOrder m := by
    by_contra hnA
    have hb := ptAdj_boundary_copyA m (copyA m x) u2 h1
      (List.mem_toFinset.mp x.2) hnA
    rcases hb with hb | hb
    · exact hxX hb
    · exact hxY hb
  obtain ⟨x2, hx2⟩ : ∃ x2 : Pt m, copyA m x2 = u2 :=
    ⟨⟨u2.1, List.mem_toFinset.mpr hu2A⟩, Subtype.ext rfl⟩
  subst hx2
  exact ⟨x2, (ptAdj_copyA_iff m x x2).1 h1, rfl⟩

/-- Closure at the glue vertex itself. -/
theorem closure_glueAB_glue (m : ℕ) (hm : 1 ≤ m) (w : Pt (m + 2))
    (hw : ptAdj (m + 2) (gAB (m + 1)) w) :
    ∃ b : Pt (m + 1), ptAdj (m + 1) (gAB m) b ∧ psiAB m b = w := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hvmem : w.1 ∈ vertexOrder (m + 1 + 1) := List.mem_toFinset.mp w.2
  rcases (mem_vertexOrder_succ_iff (m + 1) w.1).1 hvmem with hA | hB | hC
  · obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyA (m + 1) u2 = w :=
      ⟨⟨w.1, List.mem_toFinset.mpr hA⟩, Subtype.ext rfl⟩
    subst hu2
    have h1 : ptAdj (m + 1) (cornerX (m + 1)) u2 :=
      (ptAdj_copyA_iff (m + 1) (cornerX (m + 1)) u2).1 hw
    rw [← copyB_cornerX_eq m] at h1
    have hu2B : ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 p = u2.1 := by
      by_contra hnB
      have hb := ptAdj_boundary_copyB m (copyB m (cornerX m)) u2 h1
        ⟨(cornerX m).1, List.mem_toFinset.mp (cornerX m).2, rfl⟩ hnB
      rcases hb with hb | hb
      · have e1 : 2 ^ m + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
        omega
      · have e1 : 2 ^ m + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
        omega
    obtain ⟨p, hp, hpe⟩ := hu2B
    obtain ⟨x2, hx2⟩ : ∃ x2 : Pt m, copyB m x2 = u2 :=
      ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
    subst hx2
    refine ⟨copyA m x2, ?_, ?_⟩
    · exact (ptAdj_copyA_iff m (cornerX m) x2).2
        ((ptAdj_copyB_iff m (cornerX m) x2).1 h1)
    · exact psiAB_copyA m x2
  · obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyB (m + 1) u2 = w := by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hB
      exact ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
    subst hu2
    rw [gAB_eq_copyB (m + 1)] at hw
    have h1 : ptAdj (m + 1) (cornerO (m + 1)) u2 :=
      (ptAdj_copyB_iff (m + 1) (cornerO (m + 1)) u2).1 hw
    rw [← copyA_cornerO m] at h1
    have hu2A : u2.1 ∈ vertexOrder m := by
      by_contra hnA
      have hb := ptAdj_boundary_copyA m (copyA m (cornerO m)) u2 h1
        (List.mem_toFinset.mp (cornerO m).2) hnA
      rcases hb with hb | hb
      · have e1 : 0 = 2 ^ m := congrArg Prod.fst hb
        omega
      · have e2 : 0 = 2 ^ m := congrArg Prod.snd hb
        omega
    obtain ⟨x2, hx2⟩ : ∃ x2 : Pt m, copyA m x2 = u2 :=
      ⟨⟨u2.1, List.mem_toFinset.mpr hu2A⟩, Subtype.ext rfl⟩
    subst hx2
    refine ⟨copyB m x2, ?_, ?_⟩
    · rw [gAB_eq_copyB m]
      exact (ptAdj_copyB_iff m (cornerO m) x2).2
        ((ptAdj_copyA_iff m (cornerO m) x2).1 h1)
    · exact psiAB_copyB m x2
  · exact absurd (List.mem_map.1 hC) (no_C_neighbor_gAB (m + 1) (by omega) w hw)

end GeneralFieldTheory
