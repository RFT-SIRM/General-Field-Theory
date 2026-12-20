import GeneralFieldTheory.CopyBExt

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The k-th trace defect at level `m`. -/
noncomputable def levelDefect (m : ℕ) (θ : ℝ) (k : ℕ) : ℂ :=
  Matrix.trace (HC m θ ^ k) - Matrix.trace (HCprime m θ ^ k)

/--
The remainder sum at level `m + 1`: the sum of local defects over the vertices
of `SG(m+1)` that are not images of far vertices of `SG(m)`. These are the
neighbourhoods of the three outer corners and of the three glue vertices.
-/
noncomputable def remainderSum (m : ℕ) (θ : ℝ) (k r : ℕ) : ℂ :=
  ∑ y ∈ (farImageUnion m r)ᶜ, localDefect (m + 1) θ k y

/--
If the remainder sum is the same at levels `m + 1` and `m + 2`, the quantity
`Δ_k(m+1) - 3 Δ_k(m)` is the same at levels `m` and `m + 1`.
-/
theorem levelDefect_step (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k r : ℕ)
    (hr : 2 * r < 2 ^ m) (hk : k ≤ 2 * r + 1)
    (hR : remainderSum (m + 1) θ k r = remainderSum m θ k r) :
    levelDefect (m + 1 + 1) θ k - 3 * levelDefect (m + 1) θ k =
      levelDefect (m + 1) θ k - 3 * levelDefect m θ k := by
  unfold levelDefect
  unfold remainderSum at hR
  rw [defect_recurrence_identity (m + 1) (by omega) θ k r hk,
    defect_recurrence_identity m hm θ k r hk,
    nearSum_succ_eq m hm θ k r hr hk, hR]

/--
Reduction of the level recurrence to the stability of the remainder sum:
if the remainder sum is level independent from `m₁` on, then
`Δ_k(m+1) - 3 Δ_k(m)` is constant from `m₁` on.
-/
theorem levelDefect_recurrence_of_stable
    (m₁ : ℕ) (hm₁ : 1 ≤ m₁) (θ : ℝ) (k r : ℕ)
    (hr : 2 * r < 2 ^ m₁) (hk : k ≤ 2 * r + 1)
    (hstable : ∀ m, m₁ ≤ m →
      remainderSum (m + 1) θ k r = remainderSum m θ k r) :
    ∀ n, levelDefect (m₁ + n + 1) θ k - 3 * levelDefect (m₁ + n) θ k =
      levelDefect (m₁ + 1) θ k - 3 * levelDefect m₁ θ k := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hr' : 2 * r < 2 ^ (m₁ + n) :=
        lt_of_lt_of_le hr
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
      have hstep := levelDefect_step (m₁ + n) (by omega) θ k r hr' hk
        (hstable (m₁ + n) (Nat.le_add_right _ _))
      rw [← ih]
      exact hstep

/-- The recurrence `Δ_k(m+1) = 3 Δ_k(m) + C_k` under the stability hypothesis. -/
theorem levelDefect_succ_eq_of_stable
    (m₁ : ℕ) (hm₁ : 1 ≤ m₁) (θ : ℝ) (k r : ℕ)
    (hr : 2 * r < 2 ^ m₁) (hk : k ≤ 2 * r + 1)
    (hstable : ∀ m, m₁ ≤ m →
      remainderSum (m + 1) θ k r = remainderSum m θ k r)
    (m : ℕ) (hm : m₁ ≤ m) :
    levelDefect (m + 1) θ k =
      3 * levelDefect m θ k +
        (levelDefect (m₁ + 1) θ k - 3 * levelDefect m₁ θ k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := levelDefect_recurrence_of_stable m₁ hm₁ θ k r hr hk hstable n
  linear_combination h

end GeneralFieldTheory
