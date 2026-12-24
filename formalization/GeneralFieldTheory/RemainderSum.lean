import GeneralFieldTheory.RemainderSet

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

theorem disjoint_nearCorner'' (n r D : ℕ) (hD : 2 * r < D) (a b a' b' : ℕ)
    (h : a + D ≤ a' ∨ a' + D ≤ a ∨ b + D ≤ b' ∨ b' + D ≤ b) :
    Disjoint (nearCorner n r (a, b)) (nearCorner n r (a', b')) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi, c, hc, hreach⟩ := mem_nearCorner.1 hx
  obtain ⟨j, hj, c', hc', hreach'⟩ := mem_nearCorner.1 hx'
  have h1 := reachIn_coord_bound n x i c hreach
  have h2 := reachIn_coord_bound n x j c' hreach'
  have e1 : c.1.1 = a := congrArg Prod.fst hc
  have e2 : c.1.2 = b := congrArg Prod.snd hc
  have e3 : c'.1.1 = a' := congrArg Prod.fst hc'
  have e4 : c'.1.2 = b' := congrArg Prod.snd hc'
  omega

theorem remainder_disjoint (n r : ℕ) (hr : 2 * r < 2 ^ n) :
    Disjoint (farFinset (n + 1) r)ᶜ (nearCorner (n + 1) r (gAB n).1) ∧
    Disjoint (farFinset (n + 1) r)ᶜ (nearCorner (n + 1) r (gAC n).1) ∧
    Disjoint (farFinset (n + 1) r)ᶜ (nearCorner (n + 1) r (gBC n).1) ∧
    Disjoint (nearCorner (n + 1) r (gAB n).1) (nearCorner (n + 1) r (gAC n).1) ∧
    Disjoint (nearCorner (n + 1) r (gAB n).1) (nearCorner (n + 1) r (gBC n).1) ∧
    Disjoint (nearCorner (n + 1) r (gAC n).1) (nearCorner (n + 1) r (gBC n).1) := by
  have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [pow_succ]
    ring
  have eAB : (gAB n).1 = ((2 ^ n, 0) : Point) := rfl
  have eAC : (gAC n).1 = ((0, 2 ^ n) : Point) := rfl
  have eBC : (gBC n).1 = ((2 ^ n, 2 ^ n) : Point) := by
    apply Prod.ext
    · change 0 + 1 * 2 ^ n = 2 ^ n
      omega
    · change 2 ^ n + 0 * 2 ^ n = 2 ^ n
      omega
  rw [eAB, eAC, eBC, compl_farFinset_eq (n + 1) r]
  have D := fun a b a' b' (h : a + 2 ^ n ≤ a' ∨ a' + 2 ^ n ≤ a ∨
      b + 2 ^ n ≤ b' ∨ b' + 2 ^ n ≤ b) =>
    disjoint_nearCorner'' (n + 1) r (2 ^ n) hr a b a' b' h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨D 0 0 (2 ^ n) 0 (by omega),
        D (2 ^ (n + 1)) 0 (2 ^ n) 0 (by omega)⟩,
        D 0 (2 ^ (n + 1)) (2 ^ n) 0 (by omega)⟩
  · exact Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨D 0 0 0 (2 ^ n) (by omega),
        D (2 ^ (n + 1)) 0 0 (2 ^ n) (by omega)⟩,
        D 0 (2 ^ (n + 1)) 0 (2 ^ n) (by omega)⟩
  · exact Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨D 0 0 (2 ^ n) (2 ^ n) (by omega),
        D (2 ^ (n + 1)) 0 (2 ^ n) (2 ^ n) (by omega)⟩,
        D 0 (2 ^ (n + 1)) (2 ^ n) (2 ^ n) (by omega)⟩
  · exact D (2 ^ n) 0 0 (2 ^ n) (by omega)
  · exact D (2 ^ n) 0 (2 ^ n) (2 ^ n) (by omega)
  · exact D 0 (2 ^ n) (2 ^ n) (2 ^ n) (by omega)

/-- The remainder sum as the sum over the outer corners plus the three glue balls. -/
theorem remainderSum_eq (n : ℕ) (θ : ℝ) (k r : ℕ) (hr : 2 * r < 2 ^ n) :
    remainderSum n θ k r =
      (∑ y ∈ (farFinset (n + 1) r)ᶜ, localDefect (n + 1) θ k y) +
      (∑ y ∈ nearCorner (n + 1) r (gAB n).1, localDefect (n + 1) θ k y) +
      (∑ y ∈ nearCorner (n + 1) r (gAC n).1, localDefect (n + 1) θ k y) +
      (∑ y ∈ nearCorner (n + 1) r (gBC n).1, localDefect (n + 1) θ k y) := by
  unfold remainderSum
  rw [compl_farImageUnion_eq n r]
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := remainder_disjoint n r hr
  have hA := d1
  have hB := Finset.disjoint_union_left.2 ⟨d2, d4⟩
  have hC := Finset.disjoint_union_left.2
    ⟨Finset.disjoint_union_left.2 ⟨d3, d5⟩, d6⟩
  rw [Finset.sum_union hC, Finset.sum_union hB, Finset.sum_union hA]

/-- Stability of the remainder sum between consecutive levels. -/
theorem remainderSum_succ_eq (m : ℕ) (hm : 2 ≤ m) (θ : ℝ) (k r : ℕ)
    (hr : 2 * r < 2 ^ m) (hk : k ≤ 2 * r + 1) :
    remainderSum (m + 1) θ k r = remainderSum m θ k r := by
  have hr1 : 2 * r < 2 ^ m := by omega
  have hr2 : 2 * r < 2 ^ (m + 1) := by
    have := pow_succ 2 m
    omega
  rw [remainderSum_eq (m + 1) θ k r hr2, remainderSum_eq m θ k r hr1,
    nearSum_succ_eq (m + 1) (by omega) θ k r hr2 hk,
    glueSum_AB m (by omega) θ k r hr hk, glueSum_AC m (by omega) θ k r hr hk,
    glueSum_BC m hm θ k r hr hk]

/-- The recurrence for the level defect from level `m₁` on, with an explicit constant. -/
theorem levelDefect_succ_eq (m₁ : ℕ) (hm₁ : 2 ≤ m₁) (θ : ℝ) (k r : ℕ)
    (hr : 2 * r < 2 ^ m₁) (hk : k ≤ 2 * r + 1) (m : ℕ) (hm : m₁ ≤ m) :
    levelDefect (m + 1) θ k =
      3 * levelDefect m θ k +
        (levelDefect (m₁ + 1) θ k - 3 * levelDefect m₁ θ k) := by
  refine levelDefect_succ_eq_of_stable m₁ (by omega) θ k r (by omega) hk ?_ m hm
  intro m' hm'
  have hr' : 2 * r < 2 ^ m' :=
    lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hm')
  exact remainderSum_succ_eq m' (by omega) θ k r hr' hk

theorem lt_two_pow' (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      omega

/--
For every `k` there is a level `m₁` and a constant `C` such that
`Δ_k(m+1) = 3 Δ_k(m) + C` for all `m ≥ m₁`.
-/
theorem levelDefect_recurrence (θ : ℝ) (k : ℕ) :
    ∃ m₁ : ℕ, 2 ≤ m₁ ∧ ∃ C : ℂ, ∀ m, m₁ ≤ m →
      levelDefect (m + 1) θ k = 3 * levelDefect m θ k + C := by
  have h1 := lt_two_pow' k
  have h2 : 2 ^ (k + 3) = 8 * 2 ^ k := by
    rw [pow_add]
    ring
  have hk : 4 * k < 2 ^ (k + 3) := by omega
  refine ⟨k + 3, by omega,
    levelDefect (k + 3 + 1) θ k - 3 * levelDefect (k + 3) θ k, ?_⟩
  intro m hm
  exact levelDefect_succ_eq (k + 3) (by omega) θ k k (by omega) (by omega) m hm

/--
The starting level of Theorem 4 of LEVEL_RECURRENCE.md: the radius `k / 2`
suffices, so the recurrence holds from every level `m₁ ≥ 2` with
`2 * (k / 2) < 2 ^ m₁`.
-/
theorem levelDefect_recurrence_log (θ : ℝ) (k m₁ : ℕ) (hm₁ : 2 ≤ m₁)
    (h : 2 * (k / 2) < 2 ^ m₁) :
    ∃ C : ℂ, ∀ m, m₁ ≤ m →
      levelDefect (m + 1) θ k = 3 * levelDefect m θ k + C :=
  ⟨levelDefect (m₁ + 1) θ k - 3 * levelDefect m₁ θ k, fun m hm =>
    levelDefect_succ_eq m₁ hm₁ θ k (k / 2) h (by omega) m hm⟩

end GeneralFieldTheory
