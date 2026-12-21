import GeneralFieldTheory.GlueAC

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-! ### Closure -/

theorem closure_glueAC_A (m : ℕ) (x : Pt m) (hx2 : 1 ≤ x.1.2)
    (hxY : x.1 ≠ (0, 2 ^ m)) (w : Pt (m + 2))
    (hw : ptAdj (m + 2) (copyA (m + 1) (copyC m x)) w) :
    ∃ x2 : Pt m, ptAdj m x x2 ∧ copyA (m + 1) (copyC m x2) = w := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hwA : w.1 ∈ vertexOrder (m + 1) := by
    by_contra hwA
    have hb := ptAdj_boundary_copyA (m + 1) (copyA (m + 1) (copyC m x)) w hw
      (List.mem_toFinset.mp (copyC m x).2) hwA
    rcases hb with hb | hb
    · have e2 : x.1.2 + 1 * 2 ^ m = 0 := congrArg Prod.snd hb
      omega
    · have e1 : x.1.1 + 0 * 2 ^ m = 0 := congrArg Prod.fst hb
      have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.snd hb
      apply hxY
      exact Prod.ext (by change x.1.1 = 0; omega)
        (by change x.1.2 = 2 ^ m; omega)
  obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyA (m + 1) u2 = w :=
    ⟨⟨w.1, List.mem_toFinset.mpr hwA⟩, Subtype.ext rfl⟩
  subst hu2
  have h1 : ptAdj (m + 1) (copyC m x) u2 :=
    (ptAdj_copyA_iff (m + 1) (copyC m x) u2).1 hw
  have hu2C : ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 p = u2.1 := by
    by_contra hnC
    have hb := ptAdj_boundary_copyC m (copyC m x) u2 h1
      ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩ hnC
    rcases hb with hb | hb
    · have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hb
      omega
    · have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hb
      omega
  obtain ⟨p, hp, hpe⟩ := hu2C
  obtain ⟨x2, hx2'⟩ : ∃ x2 : Pt m, copyC m x2 = u2 :=
    ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
  subst hx2'
  exact ⟨x2, (ptAdj_copyC_iff m x x2).1 h1, rfl⟩

theorem closure_glueAC_C (m : ℕ) (x : Pt m) (hx0 : x.1 ≠ (0, 0))
    (hxX : x.1 ≠ (2 ^ m, 0)) (hxY : x.1 ≠ (0, 2 ^ m)) (w : Pt (m + 2))
    (hw : ptAdj (m + 2) (copyC (m + 1) (copyA m x)) w) :
    ∃ x2 : Pt m, ptAdj m x x2 ∧ copyC (m + 1) (copyA m x2) = w := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hsum := vertexOrder_sum_le m x.1 (List.mem_toFinset.mp x.2)
  have hwC : ∃ p ∈ vertexOrder (m + 1),
      shiftPoint (2 ^ (m + 1)) 0 1 p = w.1 := by
    by_contra hnC
    have hb := ptAdj_boundary_copyC (m + 1) (copyC (m + 1) (copyA m x)) w hw
      ⟨(copyA m x).1, List.mem_toFinset.mp (copyA m x).2, rfl⟩ hnC
    rcases hb with hb | hb
    · have e1 : x.1.1 + 0 * 2 ^ (m + 1) = 0 := congrArg Prod.fst hb
      have e2 : x.1.2 + 1 * 2 ^ (m + 1) = 2 ^ (m + 1) := congrArg Prod.snd hb
      apply hx0
      exact Prod.ext (by change x.1.1 = 0; omega)
        (by change x.1.2 = 0; omega)
    · have e1 : x.1.1 + 0 * 2 ^ (m + 1) = 2 ^ (m + 1) := congrArg Prod.fst hb
      omega
  obtain ⟨p, hp, hpe⟩ := hwC
  obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyC (m + 1) u2 = w :=
    ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
  subst hu2
  have h1 : ptAdj (m + 1) (copyA m x) u2 :=
    (ptAdj_copyC_iff (m + 1) (copyA m x) u2).1 hw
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

theorem closure_glueAC_glue (m : ℕ) (hm : 1 ≤ m) (w : Pt (m + 2))
    (hw : ptAdj (m + 2) (gAC (m + 1)) w) :
    ∃ b : Pt (m + 1), ptAdj (m + 1) (gAC m) b ∧ psiAC m b = w := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hvmem : w.1 ∈ vertexOrder (m + 1 + 1) := List.mem_toFinset.mp w.2
  rcases (mem_vertexOrder_succ_iff (m + 1) w.1).1 hvmem with hA | hB | hC
  · obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyA (m + 1) u2 = w :=
      ⟨⟨w.1, List.mem_toFinset.mpr hA⟩, Subtype.ext rfl⟩
    subst hu2
    have h1 : ptAdj (m + 1) (cornerY (m + 1)) u2 :=
      (ptAdj_copyA_iff (m + 1) (cornerY (m + 1)) u2).1 hw
    rw [← copyC_cornerY_eq m] at h1
    have hu2C : ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 p = u2.1 := by
      by_contra hnC
      have hb := ptAdj_boundary_copyC m (copyC m (cornerY m)) u2 h1
        ⟨(cornerY m).1, List.mem_toFinset.mp (cornerY m).2, rfl⟩ hnC
      rcases hb with hb | hb
      · have e2 : 2 ^ m + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hb
        omega
      · have e2 : 2 ^ m + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hb
        omega
    obtain ⟨p, hp, hpe⟩ := hu2C
    obtain ⟨x2, hx2⟩ : ∃ x2 : Pt m, copyC m x2 = u2 :=
      ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
    subst hx2
    refine ⟨copyA m x2, ?_, ?_⟩
    · exact (ptAdj_copyA_iff m (cornerY m) x2).2
        ((ptAdj_copyC_iff m (cornerY m) x2).1 h1)
    · exact psiAC_copyA m x2
  · exact absurd (List.mem_map.1 hB) (no_B_neighbor_gAC (m + 1) (by omega) w hw)
  · obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyC (m + 1) u2 = w := by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hC
      exact ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
    subst hu2
    rw [gAC_eq_copyC (m + 1)] at hw
    have h1 : ptAdj (m + 1) (cornerO (m + 1)) u2 :=
      (ptAdj_copyC_iff (m + 1) (cornerO (m + 1)) u2).1 hw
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
    refine ⟨copyC m x2, ?_, ?_⟩
    · rw [gAC_eq_copyC m]
      exact (ptAdj_copyC_iff m (cornerO m) x2).2
        ((ptAdj_copyA_iff m (cornerO m) x2).1 h1)
    · exact psiAC_copyC m x2

/-! ### Degrees -/

theorem degree_psiAC_A (m : ℕ) (x : Pt m) (hx2 : 1 ≤ x.1.2) :
    pointBlockDegree (m + 1) (copyA m x) =
      pointBlockDegree (m + 1 + 1) (psiAC m (copyA m x)) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  by_cases hxY : x.1 = (0, 2 ^ m)
  · have hx : x = cornerY m := Subtype.ext hxY
    subst hx
    change pointBlockDegree (m + 1) (gAC m) =
      pointBlockDegree (m + 1 + 1) (psiAC m (gAC m))
    rw [psiAC_gAC]
    exact (pointBlockDegree_gAC_succ m).symm
  · have hxX : x.1 ≠ (2 ^ m, 0) := by
      intro h
      have e : x.1.2 = 0 := congrArg Prod.snd h
      omega
    have hx0 : x.1 ≠ (0, 0) := by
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
    calc pointBlockDegree (m + 1) (copyA m x) = pointBlockDegree m x :=
          pointBlockDegree_copyA m x hxX hxY
      _ = pointBlockDegree (m + 1) (copyC m x) :=
          (pointBlockDegree_copyC m x hx0 hxX).symm
      _ = pointBlockDegree (m + 1 + 1) (copyA (m + 1) (copyC m x)) :=
          (pointBlockDegree_copyA (m + 1) (copyC m x) hX' hY').symm
      _ = pointBlockDegree (m + 1 + 1) (psiAC m (copyA m x)) := by
          rw [psiAC_copyA]

theorem degree_psiAC_C (m : ℕ) (x : Pt m) (hx : x.1.1 < 2 ^ m)
    (hy : x.1.2 < 2 ^ m) :
    pointBlockDegree (m + 1) (copyC m x) =
      pointBlockDegree (m + 1 + 1) (psiAC m (copyC m x)) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  by_cases hxO : x.1 = (0, 0)
  · have hx' : x = cornerO m := Subtype.ext hxO
    subst hx'
    rw [← gAC_eq_copyC m, psiAC_gAC]
    exact (pointBlockDegree_gAC_succ m).symm
  · have hxX : x.1 ≠ (2 ^ m, 0) := by
      intro h
      have e : x.1.1 = 2 ^ m := congrArg Prod.fst h
      omega
    have hxY : x.1 ≠ (0, 2 ^ m) := by
      intro h
      have e : x.1.2 = 2 ^ m := congrArg Prod.snd h
      omega
    have hO' : (copyA m x).1 ≠ (0, 0) := hxO
    have hX' : (copyA m x).1 ≠ (2 ^ (m + 1), 0) := by
      intro h
      have e : x.1.1 = 2 ^ (m + 1) := congrArg Prod.fst h
      omega
    calc pointBlockDegree (m + 1) (copyC m x) = pointBlockDegree m x :=
          pointBlockDegree_copyC m x hxO hxX
      _ = pointBlockDegree (m + 1) (copyA m x) :=
          (pointBlockDegree_copyA m x hxX hxY).symm
      _ = pointBlockDegree (m + 1 + 1) (copyC (m + 1) (copyA m x)) :=
          (pointBlockDegree_copyC (m + 1) (copyA m x) hO' hX').symm
      _ = pointBlockDegree (m + 1 + 1) (psiAC m (copyC m x)) := by
          rw [psiAC_copyC]

/-! ### Transport blocks on one side -/

theorem transport_psiAC_AA (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (2 * 3 ^ m + k) = ax k) (x x' : Pt m) (hne : x ≠ x')
    (hx2 : 1 ≤ x.1.2) (hx'2 : 1 ≤ x'.1.2) :
    pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
        (copyA m x) (copyA m x') =
      pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
        (psiAC m (copyA m x)) (psiAC m (copyA m x')) := by
  have hne' : copyC m x ≠ copyC m x' := fun h => hne (copyC_injective m h)
  have hx0 : x.1 ≠ (0, 0) := by
    intro h
    have e : x.1.2 = 0 := congrArg Prod.snd h
    omega
  have hxX : x.1 ≠ (2 ^ m, 0) := by
    intro h
    have e : x.1.2 = 0 := congrArg Prod.snd h
    omega
  have hx'0 : x'.1 ≠ (0, 0) := by
    intro h
    have e : x'.1.2 = 0 := congrArg Prod.snd h
    omega
  have hx'X : x'.1 ≠ (2 ^ m, 0) := by
    intro h
    have e : x'.1.2 = 0 := congrArg Prod.snd h
    omega
  calc pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
          (copyA m x) (copyA m x') =
        pointBlockTransport m θ ax (levelOrientation m) x x' :=
          pointBlockTransport_copyA m θ ax x x' hne
    _ = pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
          (copyC m x) (copyC m x') :=
          (pointBlockTransport_copyC m θ ax hax1 x x' hne hx0 hxX hx'0 hx'X).symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (copyA (m + 1) (copyC m x)) (copyA (m + 1) (copyC m x')) :=
          (pointBlockTransport_copyA (m + 1) θ ax (copyC m x) (copyC m x')
            hne').symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (psiAC m (copyA m x)) (psiAC m (copyA m x')) := by
          rw [psiAC_copyA, psiAC_copyA]

theorem transport_psiAC_CC (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (hax2 : ∀ k, ax (2 * 3 ^ (m + 1) + k) = ax k) (x x' : Pt m)
    (hne : x ≠ x') (hx : x.1.1 < 2 ^ m) (hx' : x'.1.1 < 2 ^ m) :
    pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
        (copyC m x) (copyC m x') =
      pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
        (psiAC m (copyC m x)) (psiAC m (copyC m x')) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hne' : copyA m x ≠ copyA m x' := fun h => hne (copyA_injective m h)
  have hxX : x.1 ≠ (2 ^ m, 0) := by
    intro h
    have e : x.1.1 = 2 ^ m := congrArg Prod.fst h
    omega
  have hx'X : x'.1 ≠ (2 ^ m, 0) := by
    intro h
    have e : x'.1.1 = 2 ^ m := congrArg Prod.fst h
    omega
  have hX1 : (copyA m x).1 ≠ (2 ^ (m + 1), 0) := by
    intro h
    have e : x.1.1 = 2 ^ (m + 1) := congrArg Prod.fst h
    omega
  have hX2 : (copyA m x').1 ≠ (2 ^ (m + 1), 0) := by
    intro h
    have e : x'.1.1 = 2 ^ (m + 1) := congrArg Prod.fst h
    omega
  calc pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
          (copyC m x) (copyC m x') =
        pointBlockTransport m θ ax (levelOrientation m) x x' :=
          pointBlockTransport_copyC_ext m θ ax hax1 x x' hne hxX hx'X
    _ = pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
          (copyA m x) (copyA m x') :=
          (pointBlockTransport_copyA m θ ax x x' hne).symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (copyC (m + 1) (copyA m x)) (copyC (m + 1) (copyA m x')) :=
          (pointBlockTransport_copyC_ext (m + 1) θ ax hax2 (copyA m x)
            (copyA m x') hne' hX1 hX2).symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (psiAC m (copyC m x)) (psiAC m (copyC m x')) := by
          rw [psiAC_copyC, psiAC_copyC]

end GeneralFieldTheory
