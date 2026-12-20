import GeneralFieldTheory.LevelRecurrence

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- Every edge of `SG(m)` moves each coordinate by at most one. -/
theorem EdgeB_step_bound (m : ℕ) :
    ∀ (z z' : Point), EdgeB m z.1 z.2 z'.1 z'.2 = true →
      z'.1 ≤ z.1 + 1 ∧ z.1 ≤ z'.1 + 1 ∧ z'.2 ≤ z.2 + 1 ∧ z.2 ≤ z'.2 + 1 := by
  induction m with
  | zero =>
      intro z z' h
      simp [EdgeB] at h
      omega
  | succ m ih =>
      intro z z' h
      rcases (EdgeB_succ_DABC m z z').1 h with hA | hB | hC
      · unfold DA at hA
        obtain ⟨h1, h2, h3, h4, h5⟩ := hA
        exact ih z z' h5
      · unfold DB at hB
        obtain ⟨h1, h2, h3, h4, h5⟩ := hB
        have h6 : z'.1 - 2 ^ m ≤ z.1 - 2 ^ m + 1 ∧
            z.1 - 2 ^ m ≤ z'.1 - 2 ^ m + 1 ∧
            z'.2 ≤ z.2 + 1 ∧ z.2 ≤ z'.2 + 1 :=
          ih (z.1 - 2 ^ m, z.2) (z'.1 - 2 ^ m, z'.2) h5
        omega
      · unfold DC at hC
        obtain ⟨h1, h2, h3, h4, h5⟩ := hC
        have h6 : z'.1 ≤ z.1 + 1 ∧ z.1 ≤ z'.1 + 1 ∧
            z'.2 - 2 ^ m ≤ z.2 - 2 ^ m + 1 ∧
            z.2 - 2 ^ m ≤ z'.2 - 2 ^ m + 1 :=
          ih (z.1, z.2 - 2 ^ m) (z'.1, z'.2 - 2 ^ m) h5
        omega

/-- A walk of length `n` moves each coordinate by at most `n`. -/
theorem reachIn_coord_bound (m : ℕ) (x : Pt m) :
    ∀ n (v : Pt m), ReachIn (ptAdj m) x n v →
      v.1.1 ≤ x.1.1 + n ∧ x.1.1 ≤ v.1.1 + n ∧
        v.1.2 ≤ x.1.2 + n ∧ x.1.2 ≤ v.1.2 + n := by
  intro n
  induction n with
  | zero =>
      intro v hv
      have h : v = x := (reachIn_zero (ptAdj m) x v).1 hv
      rw [h]
      omega
  | succ n ih =>
      intro v hv
      obtain ⟨u, hu, hadj⟩ := (reachIn_succ (ptAdj m) x n v).1 hv
      have h1 := ih u hu
      have h2 : v.1.1 ≤ u.1.1 + 1 ∧ u.1.1 ≤ v.1.1 + 1 ∧
          v.1.2 ≤ u.1.2 + 1 ∧ u.1.2 ≤ v.1.2 + 1 :=
        EdgeB_step_bound m u.1 v.1 hadj
      omega

/-- Vertices near the corner `(0, 0)` are far from the other two corners. -/
theorem far_glueA_of_near_O (m r : ℕ) (hr : 2 * r < 2 ^ m)
    (x b0 : Pt m) (hb0 : b0.1 = (0, 0)) (i : ℕ) (hi : i ≤ r)
    (hx : ReachIn (ptAdj m) x i b0) :
    ∀ n ≤ r, ∀ b : Pt m, (b.1 = (2 ^ m, 0) ∨ b.1 = (0, 2 ^ m)) →
      ¬ ReachIn (ptAdj m) x n b := by
  intro n hn b hb hreach
  have e1 : b0.1.1 = 0 := congrArg Prod.fst hb0
  have e2 : b0.1.2 = 0 := congrArg Prod.snd hb0
  have h1 := reachIn_coord_bound m x i b0 hx
  have h2 := reachIn_coord_bound m x n b hreach
  rcases hb with hb | hb
  · have f1 : b.1.1 = 2 ^ m := congrArg Prod.fst hb
    omega
  · have f2 : b.1.2 = 2 ^ m := congrArg Prod.snd hb
    omega

/-- Vertices near the corner `(2^m, 0)` are far from the glue points of copy B. -/
theorem far_glueB_of_near_X (m r : ℕ) (hr : 2 * r < 2 ^ m)
    (x b0 : Pt m) (hb0 : b0.1 = (2 ^ m, 0)) (i : ℕ) (hi : i ≤ r)
    (hx : ReachIn (ptAdj m) x i b0) :
    ∀ n ≤ r, ∀ b : Pt m, (b.1 = (0, 0) ∨ b.1 = (0, 2 ^ m)) →
      ¬ ReachIn (ptAdj m) x n b := by
  intro n hn b hb hreach
  have e1 : b0.1.1 = 2 ^ m := congrArg Prod.fst hb0
  have e2 : b0.1.2 = 0 := congrArg Prod.snd hb0
  have h1 := reachIn_coord_bound m x i b0 hx
  have h2 := reachIn_coord_bound m x n b hreach
  rcases hb with hb | hb
  · have f1 : b.1.1 = 0 := congrArg Prod.fst hb
    omega
  · have f1 : b.1.1 = 0 := congrArg Prod.fst hb
    omega

/-- Vertices near the corner `(0, 2^m)` are far from the glue points of copy C. -/
theorem far_glueC_of_near_Y (m r : ℕ) (hr : 2 * r < 2 ^ m)
    (x b0 : Pt m) (hb0 : b0.1 = (0, 2 ^ m)) (i : ℕ) (hi : i ≤ r)
    (hx : ReachIn (ptAdj m) x i b0) :
    ∀ n ≤ r, ∀ b : Pt m, (b.1 = (0, 0) ∨ b.1 = (2 ^ m, 0)) →
      ¬ ReachIn (ptAdj m) x n b := by
  intro n hn b hb hreach
  have e1 : b0.1.1 = 0 := congrArg Prod.fst hb0
  have e2 : b0.1.2 = 2 ^ m := congrArg Prod.snd hb0
  have h1 := reachIn_coord_bound m x i b0 hx
  have h2 := reachIn_coord_bound m x n b hreach
  rcases hb with hb | hb
  · have f2 : b.1.2 = 0 := congrArg Prod.snd hb
    omega
  · have f2 : b.1.2 = 0 := congrArg Prod.snd hb
    omega

end GeneralFieldTheory
