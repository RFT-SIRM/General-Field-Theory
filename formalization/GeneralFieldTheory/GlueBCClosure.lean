import GeneralFieldTheory.GlueBC

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-! ### Closure -/

theorem closure_glueBC_B (m : ℕ) (x : Pt m) (hx2 : 1 ≤ x.1.2)
    (hxY : x.1 ≠ (0, 2 ^ m)) (w : Pt (m + 2))
    (hw : ptAdj (m + 2) (copyB (m + 1) (copyC m x)) w) :
    ∃ x2 : Pt m, ptAdj m x x2 ∧ copyB (m + 1) (copyC m x2) = w := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hwB : ∃ p ∈ vertexOrder (m + 1),
      shiftPoint (2 ^ (m + 1)) 1 0 p = w.1 := by
    by_contra hnB
    have hb := ptAdj_boundary_copyB (m + 1) (copyB (m + 1) (copyC m x)) w hw
      ⟨(copyC m x).1, List.mem_toFinset.mp (copyC m x).2, rfl⟩ hnB
    rcases hb with hb | hb
    · have e2 : x.1.2 + 1 * 2 ^ m + 0 * 2 ^ (m + 1) = 0 := congrArg Prod.snd hb
      omega
    · have e1 : x.1.1 + 0 * 2 ^ m + 1 * 2 ^ (m + 1) = 2 ^ (m + 1) :=
        congrArg Prod.fst hb
      have e2 : x.1.2 + 1 * 2 ^ m + 0 * 2 ^ (m + 1) = 2 ^ (m + 1) :=
        congrArg Prod.snd hb
      apply hxY
      exact Prod.ext (by change x.1.1 = 0; omega)
        (by change x.1.2 = 2 ^ m; omega)
  obtain ⟨p, hp, hpe⟩ := hwB
  obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyB (m + 1) u2 = w :=
    ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
  subst hu2
  have h1 : ptAdj (m + 1) (copyC m x) u2 :=
    (ptAdj_copyB_iff (m + 1) (copyC m x) u2).1 hw
  have hu2C : ∃ q ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 q = u2.1 := by
    by_contra hnC
    have hb := ptAdj_boundary_copyC m (copyC m x) u2 h1
      ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩ hnC
    rcases hb with hb | hb
    · have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hb
      omega
    · have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hb
      omega
  obtain ⟨q, hq, hqe⟩ := hu2C
  obtain ⟨x2, hx2'⟩ : ∃ x2 : Pt m, copyC m x2 = u2 :=
    ⟨⟨q, List.mem_toFinset.mpr hq⟩, Subtype.ext hqe⟩
  subst hx2'
  exact ⟨x2, (ptAdj_copyC_iff m x x2).1 h1, rfl⟩

theorem closure_glueBC_C (m : ℕ) (x : Pt m) (hx1 : 1 ≤ x.1.1)
    (hxX : x.1 ≠ (2 ^ m, 0)) (w : Pt (m + 2))
    (hw : ptAdj (m + 2) (copyC (m + 1) (copyB m x)) w) :
    ∃ x2 : Pt m, ptAdj m x x2 ∧ copyC (m + 1) (copyB m x2) = w := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hwC : ∃ p ∈ vertexOrder (m + 1),
      shiftPoint (2 ^ (m + 1)) 0 1 p = w.1 := by
    by_contra hnC
    have hb := ptAdj_boundary_copyC (m + 1) (copyC (m + 1) (copyB m x)) w hw
      ⟨(copyB m x).1, List.mem_toFinset.mp (copyB m x).2, rfl⟩ hnC
    rcases hb with hb | hb
    · have e1 : x.1.1 + 1 * 2 ^ m + 0 * 2 ^ (m + 1) = 0 := congrArg Prod.fst hb
      omega
    · have e1 : x.1.1 + 1 * 2 ^ m + 0 * 2 ^ (m + 1) = 2 ^ (m + 1) :=
        congrArg Prod.fst hb
      have e2 : x.1.2 + 0 * 2 ^ m + 1 * 2 ^ (m + 1) = 2 ^ (m + 1) :=
        congrArg Prod.snd hb
      apply hxX
      exact Prod.ext (by change x.1.1 = 2 ^ m; omega)
        (by change x.1.2 = 0; omega)
  obtain ⟨p, hp, hpe⟩ := hwC
  obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyC (m + 1) u2 = w :=
    ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
  subst hu2
  have h1 : ptAdj (m + 1) (copyB m x) u2 :=
    (ptAdj_copyC_iff (m + 1) (copyB m x) u2).1 hw
  have hu2B : ∃ q ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 q = u2.1 := by
    by_contra hnB
    have hb := ptAdj_boundary_copyB m (copyB m x) u2 h1
      ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩ hnB
    rcases hb with hb | hb
    · have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
      omega
    · have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
      omega
  obtain ⟨q, hq, hqe⟩ := hu2B
  obtain ⟨x2, hx2'⟩ : ∃ x2 : Pt m, copyB m x2 = u2 :=
    ⟨⟨q, List.mem_toFinset.mpr hq⟩, Subtype.ext hqe⟩
  subst hx2'
  exact ⟨x2, (ptAdj_copyB_iff m x x2).1 h1, rfl⟩

theorem closure_glueBC_glue (m : ℕ) (hm : 2 ≤ m) (w : Pt (m + 2))
    (hw : ptAdj (m + 2) (gBC (m + 1)) w) :
    ∃ b : Pt (m + 1), ptAdj (m + 1) (gBC m) b ∧ psiBC m b = w := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hvmem : w.1 ∈ vertexOrder (m + 1 + 1) := List.mem_toFinset.mp w.2
  rcases (mem_vertexOrder_succ_iff (m + 1) w.1).1 hvmem with hA | hB | hC
  · exact absurd hA (no_A_neighbor_gBC (m + 1) (by omega) w hw)
  · obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyB (m + 1) u2 = w := by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hB
      exact ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
    subst hu2
    have h1 : ptAdj (m + 1) (cornerY (m + 1)) u2 :=
      (ptAdj_copyB_iff (m + 1) (cornerY (m + 1)) u2).1 hw
    rw [← copyC_cornerY_eq m] at h1
    have hu2C : ∃ q ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 q = u2.1 := by
      by_contra hnC
      have hb := ptAdj_boundary_copyC m (copyC m (cornerY m)) u2 h1
        ⟨(cornerY m).1, List.mem_toFinset.mp (cornerY m).2, rfl⟩ hnC
      rcases hb with hb | hb
      · have e2 : 2 ^ m + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hb
        omega
      · have e1 : 0 + 0 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
        omega
    obtain ⟨q, hq, hqe⟩ := hu2C
    obtain ⟨x2, hx2⟩ : ∃ x2 : Pt m, copyC m x2 = u2 :=
      ⟨⟨q, List.mem_toFinset.mpr hq⟩, Subtype.ext hqe⟩
    subst hx2
    refine ⟨copyB m x2, ?_, ?_⟩
    · exact (ptAdj_copyB_iff m (cornerY m) x2).2
        ((ptAdj_copyC_iff m (cornerY m) x2).1 h1)
    · exact psiBC_copyB m x2
  · obtain ⟨u2, hu2⟩ : ∃ u2 : Pt (m + 1), copyC (m + 1) u2 = w := by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hC
      exact ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
    subst hu2
    rw [gBC_eq_copyC (m + 1)] at hw
    have h1 : ptAdj (m + 1) (cornerX (m + 1)) u2 :=
      (ptAdj_copyC_iff (m + 1) (cornerX (m + 1)) u2).1 hw
    rw [← copyB_cornerX_eq m] at h1
    have hu2B : ∃ q ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 q = u2.1 := by
      by_contra hnB
      have hb := ptAdj_boundary_copyB m (copyB m (cornerX m)) u2 h1
        ⟨(cornerX m).1, List.mem_toFinset.mp (cornerX m).2, rfl⟩ hnB
      rcases hb with hb | hb
      · have e1 : 2 ^ m + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
        omega
      · have e1 : 2 ^ m + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hb
        omega
    obtain ⟨q, hq, hqe⟩ := hu2B
    obtain ⟨x2, hx2⟩ : ∃ x2 : Pt m, copyB m x2 = u2 :=
      ⟨⟨q, List.mem_toFinset.mpr hq⟩, Subtype.ext hqe⟩
    subst hx2
    refine ⟨copyC m x2, ?_, ?_⟩
    · rw [gBC_eq_copyC m]
      exact (ptAdj_copyC_iff m (cornerX m) x2).2
        ((ptAdj_copyB_iff m (cornerX m) x2).1 h1)
    · exact psiBC_copyC m x2

/-! ### Degrees -/

theorem degree_psiBC_B (m : ℕ) (x : Pt m) (hx2 : 1 ≤ x.1.2) :
    pointBlockDegree (m + 1) (copyB m x) =
      pointBlockDegree (m + 1 + 1) (psiBC m (copyB m x)) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  by_cases hxY : x.1 = (0, 2 ^ m)
  · have hx : x = cornerY m := Subtype.ext hxY
    subst hx
    change pointBlockDegree (m + 1) (gBC m) =
      pointBlockDegree (m + 1 + 1) (psiBC m (gBC m))
    rw [psiBC_gBC]
    exact (pointBlockDegree_gBC_succ m).symm
  · have hx0 : x.1 ≠ (0, 0) := by
      intro h
      have e : x.1.2 = 0 := congrArg Prod.snd h
      omega
    have hxX : x.1 ≠ (2 ^ m, 0) := by
      intro h
      have e : x.1.2 = 0 := congrArg Prod.snd h
      omega
    have hO' : (copyC m x).1 ≠ (0, 0) := by
      intro h
      have e : x.1.2 + 1 * 2 ^ m = 0 := congrArg Prod.snd h
      omega
    have hY' : (copyC m x).1 ≠ (0, 2 ^ (m + 1)) := by
      intro h
      have e1 : x.1.1 + 0 * 2 ^ m = 0 := congrArg Prod.fst h
      have e2 : x.1.2 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.snd h
      apply hxY
      exact Prod.ext (by change x.1.1 = 0; omega)
        (by change x.1.2 = 2 ^ m; omega)
    calc pointBlockDegree (m + 1) (copyB m x) = pointBlockDegree m x :=
          pointBlockDegree_copyB m x hx0 hxY
      _ = pointBlockDegree (m + 1) (copyC m x) :=
          (pointBlockDegree_copyC m x hx0 hxX).symm
      _ = pointBlockDegree (m + 1 + 1) (copyB (m + 1) (copyC m x)) :=
          (pointBlockDegree_copyB (m + 1) (copyC m x) hO' hY').symm
      _ = pointBlockDegree (m + 1 + 1) (psiBC m (copyB m x)) := by
          rw [psiBC_copyB]

theorem degree_psiBC_C (m : ℕ) (x : Pt m) (hx1 : 1 ≤ x.1.1) :
    pointBlockDegree (m + 1) (copyC m x) =
      pointBlockDegree (m + 1 + 1) (psiBC m (copyC m x)) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  by_cases hxX : x.1 = (2 ^ m, 0)
  · have hx : x = cornerX m := Subtype.ext hxX
    subst hx
    rw [← gBC_eq_copyC m, psiBC_gBC]
    exact (pointBlockDegree_gBC_succ m).symm
  · have hx0 : x.1 ≠ (0, 0) := by
      intro h
      have e : x.1.1 = 0 := congrArg Prod.fst h
      omega
    have hxY : x.1 ≠ (0, 2 ^ m) := by
      intro h
      have e : x.1.1 = 0 := congrArg Prod.fst h
      omega
    have hO' : (copyB m x).1 ≠ (0, 0) := by
      intro h
      have e : x.1.1 + 1 * 2 ^ m = 0 := congrArg Prod.fst h
      omega
    have hX' : (copyB m x).1 ≠ (2 ^ (m + 1), 0) := by
      intro h
      have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.fst h
      have e2 : x.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd h
      apply hxX
      exact Prod.ext (by change x.1.1 = 2 ^ m; omega)
        (by change x.1.2 = 0; omega)
    calc pointBlockDegree (m + 1) (copyC m x) = pointBlockDegree m x :=
          pointBlockDegree_copyC m x hx0 hxX
      _ = pointBlockDegree (m + 1) (copyB m x) :=
          (pointBlockDegree_copyB m x hx0 hxY).symm
      _ = pointBlockDegree (m + 1 + 1) (copyC (m + 1) (copyB m x)) :=
          (pointBlockDegree_copyC (m + 1) (copyB m x) hO' hX').symm
      _ = pointBlockDegree (m + 1 + 1) (psiBC m (copyC m x)) := by
          rw [psiBC_copyC]

/-! ### Transport on the B side -/

theorem transport_psiBC_BB (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hB1 : ∀ k, ax (3 ^ m + k) = ax k) (hC1 : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (hB2 : ∀ k, ax (3 ^ (m + 1) + k) = ax k) (x x' : Pt m) (hne : x ≠ x')
    (hx2 : 1 ≤ x.1.2) (hx'2 : 1 ≤ x'.1.2) :
    pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
        (copyB m x) (copyB m x') =
      pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
        (psiBC m (copyB m x)) (psiBC m (copyB m x')) := by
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
          (copyB m x) (copyB m x') =
        pointBlockTransport m θ ax (levelOrientation m) x x' :=
          pointBlockTransport_copyB_ext m θ ax hB1 x x' hne
    _ = pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
          (copyC m x) (copyC m x') :=
          (pointBlockTransport_copyC m θ ax hC1 x x' hne hx0 hxX hx'0 hx'X).symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (copyB (m + 1) (copyC m x)) (copyB (m + 1) (copyC m x')) :=
          (pointBlockTransport_copyB_ext (m + 1) θ ax hB2 (copyC m x)
            (copyC m x') hne').symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (psiBC m (copyB m x)) (psiBC m (copyB m x')) := by
          rw [psiBC_copyB, psiBC_copyB]

end GeneralFieldTheory
