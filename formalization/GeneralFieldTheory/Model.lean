import EvgenyTheorem.TildeEntries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace GeneralFieldTheory

/-- The two spin components attached to each vertex of the pinned gasket graph. -/
abbrev SpinorIndex (m : ℕ) := EvgenyTheorem.HilbertIndex m

/-- Dimension of the spinor space on SG(m), matching the upstream graph construction. -/
def modeCount (m : ℕ) : ℕ := 3 ^ (m + 1) + 3

/--
Massive quadratic kernel for the non-commuting SU(2) connection.
The graph, edge transports and vertex ordering are imported from the pinned
Evgeny-Theorem revision; μ multiplies the identity.
-/
noncomputable def massiveKernel (m : ℕ) (θ μ : ℝ) :
    Matrix (SpinorIndex m) (SpinorIndex m) ℂ :=
  EvgenyTheorem.HC m θ +
    (μ : ℂ) • (1 : Matrix (SpinorIndex m) (SpinorIndex m) ℂ)

/-- Massive kernel for the commuting fixed-axis control connection. -/
noncomputable def controlMassiveKernel (m : ℕ) (θ μ : ℝ) :
    Matrix (SpinorIndex m) (SpinorIndex m) ℂ :=
  EvgenyTheorem.HCprime m θ +
    (μ : ℂ) • (1 : Matrix (SpinorIndex m) (SpinorIndex m) ℂ)

/--
Finite-dimensional complex Gaussian quadratic form.
This definition alone does not assert positivity, convergence of the
functional integral, or a continuum limit; those are separate obligations.
-/
noncomputable def gaussianAction
    (m : ℕ) (θ μ : ℝ) (ψ : SpinorIndex m → ℂ) : ℂ :=
  ∑ x : SpinorIndex m,
    star (ψ x) *
      ∑ y : SpinorIndex m, massiveKernel m θ μ x y * ψ y

/-- Gaussian quadratic form for the commuting control model. -/
noncomputable def controlGaussianAction
    (m : ℕ) (θ μ : ℝ) (ψ : SpinorIndex m → ℂ) : ℂ :=
  ∑ x : SpinorIndex m,
    star (ψ x) *
      ∑ y : SpinorIndex m, controlMassiveKernel m θ μ x y * ψ y

/-- Exact real-valued closed form of the upstream fourth-moment identity. -/
noncomputable def fourthMomentClosedForm (m : ℕ) (θ : ℝ) : ℝ :=
  -16 * ((3 : ℝ) ^ (m - 1) + 1) * Real.sin (θ / 2) ^ 2

/-- Real fourth-moment trace defect imported from the machine-checked H⁴ theorem. -/
noncomputable def fourthMomentDefect (m : ℕ) (θ : ℝ) : ℝ :=
  (EvgenyTheorem.traceDefect m θ).re

/--
The field-theoretic fourth-order coefficient, namely
(-1)^(4+1) Δ₄ / 4 = -Δ₄/4 in the large-mass expansion
of the difference of effective actions.
-/
noncomputable def fourthOrderEffectiveActionCoefficient
    (m : ℕ) (θ : ℝ) : ℝ :=
  - fourthMomentDefect m θ / 4

/-- Exact fourth-moment defect, imported from the kernel-checked theorem module. -/
theorem fourthMomentDefect_eq
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    fourthMomentDefect m θ = fourthMomentClosedForm m θ := by
  unfold fourthMomentDefect fourthMomentClosedForm
  rw [EvgenyTheorem.traceDefect_closed θ m hm]
  push_cast
  simp only [← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_re]
  ring

/-- Exact coefficient of μ^(-4) in the effective-action difference. -/
theorem fourthOrderEffectiveActionCoefficient_eq
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    fourthOrderEffectiveActionCoefficient m θ =
      4 * ((3 : ℝ) ^ (m - 1) + 1) * Real.sin (θ / 2) ^ 2 := by
  unfold fourthOrderEffectiveActionCoefficient
  rw [fourthMomentDefect_eq m hm θ]
  unfold fourthMomentClosedForm
  ring

/-- Fourth trace defect per spinor degree of freedom. -/
noncomputable def normalizedFourthMoment (m : ℕ) (θ : ℝ) : ℝ :=
  fourthMomentDefect m θ / (modeCount m : ℝ)

/-- Exact finite-level formula for the normalized fourth moment. -/
theorem normalizedFourthMoment_eq
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    normalizedFourthMoment m θ =
      fourthMomentClosedForm m θ / (modeCount m : ℝ) := by
  unfold normalizedFourthMoment
  rw [fourthMomentDefect_eq m hm θ]

end GeneralFieldTheory
