import GeneralFieldTheory.GlueBalls

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The sums of local defects over the balls around the glue vertex A-B agree. -/
theorem glueSum_AB (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k r : ℕ)
    (hr : 2 * r < 2 ^ m) (hk : k ≤ 2 * r + 1) :
    ∑ y ∈ nearCorner (m + 1 + 1) r (gAB (m + 1)).1,
        localDefect (m + 1 + 1) θ k y =
      ∑ y ∈ nearCorner (m + 1) r (gAB m).1, localDefect (m + 1) θ k y := by
  have hr2 : 2 * r < 2 ^ m := by omega
  have hr3 : 2 * r < 2 ^ (m + 1) := by
    have := pow_succ 2 m
    omega
  have hS1 := sum_nearCorner_decomposition m r (copyA m) (copyB m) (cornerX m)
    (cornerO m) (gAB m) rfl (gAB_eq_copyB m).symm
    (fun a b h => (ptAdj_copyA_iff m a b).2 h)
    (fun a b h => (ptAdj_copyB_iff m a b).2 h)
    (fun i hi v hv => reach_glueAB_split m hm r (by omega) i hi v hv)
    (copyA_injective m) (copyB_injective m) (overlap_AB m)
    (localDefect (m + 1) θ k)
  have hS2 := sum_nearCorner_decomposition (m + 1) r (copyA (m + 1))
    (copyB (m + 1)) (cornerX (m + 1)) (cornerO (m + 1)) (gAB (m + 1)) rfl
    (gAB_eq_copyB (m + 1)).symm
    (fun a b h => (ptAdj_copyA_iff (m + 1) a b).2 h)
    (fun a b h => (ptAdj_copyB_iff (m + 1) a b).2 h)
    (fun i hi v hv => reach_glueAB_split (m + 1) (by omega) r (by omega) i hi v hv)
    (copyA_injective (m + 1)) (copyB_injective (m + 1)) (overlap_AB (m + 1))
    (localDefect (m + 1 + 1) θ k)
  rw [hS1, hS2]
  have e1 : nearCorner (m + 1) r (cornerX (m + 1)).1 =
      (nearCorner m r (cornerX m).1).image (copyB m) :=
    (image_copyB_nearCorner m r hr2).symm
  have e2 : nearCorner (m + 1) r (cornerO (m + 1)).1 =
      (nearCorner m r (cornerO m).1).image (copyA m) :=
    (image_copyA_nearCorner m r hr2).symm
  have hX2 : ∑ u ∈ nearCorner (m + 1) r (cornerX (m + 1)).1,
        localDefect (m + 1 + 1) θ k (copyA (m + 1) u) =
      ∑ x ∈ nearCorner m r (cornerX m).1,
        localDefect (m + 1 + 1) θ k (copyA (m + 1) (copyB m x)) := by
    rw [e1]
    exact Finset.sum_image (by intro a _ b _ h; exact copyB_injective m h)
  have hO2 : ∑ u ∈ (nearCorner (m + 1) r (cornerO (m + 1)).1).erase
        (cornerO (m + 1)), localDefect (m + 1 + 1) θ k (copyB (m + 1) u) =
      ∑ x ∈ (nearCorner m r (cornerO m).1).erase (cornerO m),
        localDefect (m + 1 + 1) θ k (copyB (m + 1) (copyA m x)) := by
    rw [e2, ← copyA_cornerO m, ← Finset.image_erase (copyA_injective m)]
    exact Finset.sum_image (by intro a _ b _ h; exact copyA_injective m h)
  have hA : ∑ x ∈ nearCorner m r (cornerX m).1,
        localDefect (m + 1 + 1) θ k (copyA (m + 1) (copyB m x)) =
      ∑ x ∈ nearCorner m r (cornerX m).1,
        localDefect (m + 1) θ k (copyA m x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hy := reach_copyA_of_near m r x (cornerX m) hx
    have h := localDefect_glueAB m hm θ k r hr hk (copyA m x) hy
    rw [psiAB_copyA] at h
    exact h
  have hB : ∑ x ∈ (nearCorner m r (cornerO m).1).erase (cornerO m),
        localDefect (m + 1 + 1) θ k (copyB (m + 1) (copyA m x)) =
      ∑ x ∈ (nearCorner m r (cornerO m).1).erase (cornerO m),
        localDefect (m + 1) θ k (copyB m x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hy := reach_copyB_of_near m r x (cornerO m) (Finset.mem_erase.1 hx).2
    rw [← gAB_eq_copyB m] at hy
    have h := localDefect_glueAB m hm θ k r hr hk (copyB m x) hy
    rw [psiAB_copyB] at h
    exact h
  rw [hX2, hO2, hA, hB]

/-- The sums of local defects over the balls around the glue vertex A-C agree. -/
theorem glueSum_AC (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k r : ℕ)
    (hr : 2 * r < 2 ^ m) (hk : k ≤ 2 * r + 1) :
    ∑ y ∈ nearCorner (m + 1 + 1) r (gAC (m + 1)).1,
        localDefect (m + 1 + 1) θ k y =
      ∑ y ∈ nearCorner (m + 1) r (gAC m).1, localDefect (m + 1) θ k y := by
  have hr2 : 2 * r < 2 ^ m := by omega
  have hr3 : 2 * r < 2 ^ (m + 1) := by
    have := pow_succ 2 m
    omega
  have hS1 := sum_nearCorner_decomposition m r (copyA m) (copyC m) (cornerY m)
    (cornerO m) (gAC m) rfl (gAC_eq_copyC m).symm
    (fun a b h => (ptAdj_copyA_iff m a b).2 h)
    (fun a b h => (ptAdj_copyC_iff m a b).2 h)
    (fun i hi v hv => reach_glueAC_split m hm r (by omega) i hi v hv)
    (copyA_injective m) (copyC_injective m) (overlap_AC m)
    (localDefect (m + 1) θ k)
  have hS2 := sum_nearCorner_decomposition (m + 1) r (copyA (m + 1))
    (copyC (m + 1)) (cornerY (m + 1)) (cornerO (m + 1)) (gAC (m + 1)) rfl
    (gAC_eq_copyC (m + 1)).symm
    (fun a b h => (ptAdj_copyA_iff (m + 1) a b).2 h)
    (fun a b h => (ptAdj_copyC_iff (m + 1) a b).2 h)
    (fun i hi v hv => reach_glueAC_split (m + 1) (by omega) r (by omega) i hi v hv)
    (copyA_injective (m + 1)) (copyC_injective (m + 1)) (overlap_AC (m + 1))
    (localDefect (m + 1 + 1) θ k)
  rw [hS1, hS2]
  have e1 : nearCorner (m + 1) r (cornerY (m + 1)).1 =
      (nearCorner m r (cornerY m).1).image (copyC m) :=
    (image_copyC_nearCorner m r hr2).symm
  have e2 : nearCorner (m + 1) r (cornerO (m + 1)).1 =
      (nearCorner m r (cornerO m).1).image (copyA m) :=
    (image_copyA_nearCorner m r hr2).symm
  have hY2 : ∑ u ∈ nearCorner (m + 1) r (cornerY (m + 1)).1,
        localDefect (m + 1 + 1) θ k (copyA (m + 1) u) =
      ∑ x ∈ nearCorner m r (cornerY m).1,
        localDefect (m + 1 + 1) θ k (copyA (m + 1) (copyC m x)) := by
    rw [e1]
    exact Finset.sum_image (by intro a _ b _ h; exact copyC_injective m h)
  have hO2 : ∑ u ∈ (nearCorner (m + 1) r (cornerO (m + 1)).1).erase
        (cornerO (m + 1)), localDefect (m + 1 + 1) θ k (copyC (m + 1) u) =
      ∑ x ∈ (nearCorner m r (cornerO m).1).erase (cornerO m),
        localDefect (m + 1 + 1) θ k (copyC (m + 1) (copyA m x)) := by
    rw [e2, ← copyA_cornerO m, ← Finset.image_erase (copyA_injective m)]
    exact Finset.sum_image (by intro a _ b _ h; exact copyA_injective m h)
  have hA : ∑ x ∈ nearCorner m r (cornerY m).1,
        localDefect (m + 1 + 1) θ k (copyA (m + 1) (copyC m x)) =
      ∑ x ∈ nearCorner m r (cornerY m).1,
        localDefect (m + 1) θ k (copyA m x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hy := reach_copyA_of_near m r x (cornerY m) hx
    have h := localDefect_glueAC m hm θ k r hr hk (copyA m x) hy
    rw [psiAC_copyA] at h
    exact h
  have hC : ∑ x ∈ (nearCorner m r (cornerO m).1).erase (cornerO m),
        localDefect (m + 1 + 1) θ k (copyC (m + 1) (copyA m x)) =
      ∑ x ∈ (nearCorner m r (cornerO m).1).erase (cornerO m),
        localDefect (m + 1) θ k (copyC m x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hy := reach_copyC_of_near m r x (cornerO m) (Finset.mem_erase.1 hx).2
    rw [← gAC_eq_copyC m] at hy
    have h := localDefect_glueAC m hm θ k r hr hk (copyC m x) hy
    rw [psiAC_copyC] at h
    exact h
  rw [hY2, hO2, hA, hC]

/-- The sums of local defects over the balls around the glue vertex B-C agree. -/
theorem glueSum_BC (m : ℕ) (hm : 2 ≤ m) (θ : ℝ) (k r : ℕ)
    (hr : 2 * r < 2 ^ m) (hk : k ≤ 2 * r + 1) :
    ∑ y ∈ nearCorner (m + 1 + 1) r (gBC (m + 1)).1,
        localDefect (m + 1 + 1) θ k y =
      ∑ y ∈ nearCorner (m + 1) r (gBC m).1, localDefect (m + 1) θ k y := by
  have hr2 : 2 * r < 2 ^ m := by omega
  have hr3 : 2 * r < 2 ^ (m + 1) := by
    have := pow_succ 2 m
    omega
  have hS1 := sum_nearCorner_decomposition m r (copyB m) (copyC m) (cornerY m)
    (cornerX m) (gBC m) rfl (gBC_eq_copyC m).symm
    (fun a b h => (ptAdj_copyB_iff m a b).2 h)
    (fun a b h => (ptAdj_copyC_iff m a b).2 h)
    (fun i hi v hv => reach_glueBC_split m hm r (by omega) i hi v hv)
    (copyB_injective m) (copyC_injective m) (overlap_BC m)
    (localDefect (m + 1) θ k)
  have hS2 := sum_nearCorner_decomposition (m + 1) r (copyB (m + 1))
    (copyC (m + 1)) (cornerY (m + 1)) (cornerX (m + 1)) (gBC (m + 1)) rfl
    (gBC_eq_copyC (m + 1)).symm
    (fun a b h => (ptAdj_copyB_iff (m + 1) a b).2 h)
    (fun a b h => (ptAdj_copyC_iff (m + 1) a b).2 h)
    (fun i hi v hv => reach_glueBC_split (m + 1) (by omega) r (by omega) i hi v hv)
    (copyB_injective (m + 1)) (copyC_injective (m + 1)) (overlap_BC (m + 1))
    (localDefect (m + 1 + 1) θ k)
  rw [hS1, hS2]
  have e1 : nearCorner (m + 1) r (cornerY (m + 1)).1 =
      (nearCorner m r (cornerY m).1).image (copyC m) :=
    (image_copyC_nearCorner m r hr2).symm
  have e2 : nearCorner (m + 1) r (cornerX (m + 1)).1 =
      (nearCorner m r (cornerX m).1).image (copyB m) :=
    (image_copyB_nearCorner m r hr2).symm
  have hY2 : ∑ u ∈ nearCorner (m + 1) r (cornerY (m + 1)).1,
        localDefect (m + 1 + 1) θ k (copyB (m + 1) u) =
      ∑ x ∈ nearCorner m r (cornerY m).1,
        localDefect (m + 1 + 1) θ k (copyB (m + 1) (copyC m x)) := by
    rw [e1]
    exact Finset.sum_image (by intro a _ b _ h; exact copyC_injective m h)
  have hX2 : ∑ u ∈ (nearCorner (m + 1) r (cornerX (m + 1)).1).erase
        (cornerX (m + 1)), localDefect (m + 1 + 1) θ k (copyC (m + 1) u) =
      ∑ x ∈ (nearCorner m r (cornerX m).1).erase (cornerX m),
        localDefect (m + 1 + 1) θ k (copyC (m + 1) (copyB m x)) := by
    rw [e2, ← copyB_cornerX_eq m, ← Finset.image_erase (copyB_injective m)]
    exact Finset.sum_image (by intro a _ b _ h; exact copyB_injective m h)
  have hB : ∑ x ∈ nearCorner m r (cornerY m).1,
        localDefect (m + 1 + 1) θ k (copyB (m + 1) (copyC m x)) =
      ∑ x ∈ nearCorner m r (cornerY m).1,
        localDefect (m + 1) θ k (copyB m x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hy := reach_copyB_of_near m r x (cornerY m) hx
    have h := localDefect_glueBC m hm θ k r hr hk (copyB m x) hy
    rw [psiBC_copyB] at h
    exact h
  have hC : ∑ x ∈ (nearCorner m r (cornerX m).1).erase (cornerX m),
        localDefect (m + 1 + 1) θ k (copyC (m + 1) (copyB m x)) =
      ∑ x ∈ (nearCorner m r (cornerX m).1).erase (cornerX m),
        localDefect (m + 1) θ k (copyC m x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hy := reach_copyC_of_near m r x (cornerX m) (Finset.mem_erase.1 hx).2
    rw [← gBC_eq_copyC m] at hy
    have h := localDefect_glueBC m hm θ k r hr hk (copyC m x) hy
    rw [psiBC_copyC] at h
    exact h
  rw [hY2, hX2, hB, hC]

end GeneralFieldTheory
