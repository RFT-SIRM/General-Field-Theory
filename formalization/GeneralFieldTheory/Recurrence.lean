import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace GeneralFieldTheory

/--
Closed form forced by an affine level recurrence.

If u(m + 1) = 3 u(m) + C from m₀ onward, then
u(m) + C/2 = 3^(m-m₀) (u(m₀) + C/2).
This is the algebraic step used to pass from the graph-level recurrence
to the normalized moment limits.
-/
theorem affine_recurrence_closed_form
    (u : ℕ → ℝ) (C : ℝ) (m₀ : ℕ)
    (hrec : ∀ m, m₀ ≤ m → u (m + 1) = 3 * u m + C) :
    ∀ m, m₀ ≤ m →
      u m + C / 2 = (3 : ℝ) ^ (m - m₀) * (u m₀ + C / 2) := by
  have hshift : ∀ j : ℕ,
      u (m₀ + j) + C / 2 =
        (3 : ℝ) ^ j * (u m₀ + C / 2) := by
    intro j
    induction j with
    | zero =>
        simp
    | succ j ih =>
        have hstep : u (m₀ + (j + 1)) = 3 * u (m₀ + j) + C := by
          have h := hrec (m₀ + j) (by omega)
          simpa [Nat.add_assoc] using h
        calc
          u (m₀ + (j + 1)) + C / 2
              = 3 * (u (m₀ + j) + C / 2) := by
                  rw [hstep]
                  ring
          _ = 3 * ((3 : ℝ) ^ j * (u m₀ + C / 2)) := by
                  rw [ih]
          _ = (3 : ℝ) ^ (j + 1) * (u m₀ + C / 2) := by
                  rw [pow_succ]
                  ring
  intro m hm
  have h := hshift (m - m₀)
  have hindex : m₀ + (m - m₀) = m := by omega
  rw [hindex] at h
  exact h

/-- Equivalent explicit solution for u(m), under the same recurrence. -/
theorem affine_recurrence_solution
    (u : ℕ → ℝ) (C : ℝ) (m₀ : ℕ)
    (hrec : ∀ m, m₀ ≤ m → u (m + 1) = 3 * u m + C)
    (m : ℕ) (hm : m₀ ≤ m) :
    u m = (3 : ℝ) ^ (m - m₀) * (u m₀ + C / 2) - C / 2 := by
  have h := affine_recurrence_closed_form u C m₀ hrec m hm
  linarith

end GeneralFieldTheory
