import GeneralFieldTheory.TraceMoments

namespace GeneralFieldTheory

open Matrix

variable {V S : Type*}
variable [Fintype V] [DecidableEq V]
variable [Fintype S] [DecidableEq S]

/--
For a symmetric edge relation, suppose each directed transport is unitary
on edges, vanishes off edges, and the reverse transport is the adjoint.
Then the reverse-edge product is independent of the chosen connection.
-/
theorem reverse_products_eq_of_unitary_transports
    (adj : V → V → Prop)
    (U W : V → V → Matrix S S ℂ)
    (hsymm : ∀ v w, adj v w ↔ adj w v)
    (hUrev : ∀ v w, adj v w → U w v = (U v w)ᴴ)
    (hWrev : ∀ v w, adj v w → W w v = (W v w)ᴴ)
    (hUzero : ∀ v w, ¬ adj v w → U v w = 0)
    (hWzero : ∀ v w, ¬ adj v w → W v w = 0)
    (hUunitary : ∀ v w, adj v w → U v w * (U v w)ᴴ = 1)
    (hWunitary : ∀ v w, adj v w → W v w * (W v w)ᴴ = 1) :
    ∀ v w, v ≠ w → U v w * U w v = W v w * W w v := by
  classical
  intro v w hvw
  by_cases hadj : adj v w
  · rw [hUrev v w hadj, hWrev v w hadj,
      hUunitary v w hadj, hWunitary v w hadj]
  · have hnotrev : ¬ adj w v := by
      intro h
      exact hadj ((hsymm w v).mp h)
    rw [hUzero v w hadj, hUzero w v hnotrev,
      hWzero v w hadj, hWzero w v hnotrev]
    simp

/-- The first trace defect of two connections with the same diagonal is zero. -/
noncomputable def firstMomentDefect
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ) : ℂ :=
  blockTrace (blockConnection degree U) -
    blockTrace (blockConnection degree W)

theorem firstMomentDefect_eq_zero
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ) :
    firstMomentDefect degree U W = 0 := by
  unfold firstMomentDefect
  exact sub_eq_zero.mpr (blockConnection_firstMoment_eq degree U W)

/-- The second trace defect for two block connections. -/
noncomputable def secondMomentDefect
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ) : ℂ :=
  blockTrace (blockConnection degree U * blockConnection degree U) -
    blockTrace (blockConnection degree W * blockConnection degree W)

/-- The second trace defect vanishes under the reverse-product condition. -/
theorem secondMomentDefect_eq_zero
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ)
    (hreverse : ∀ v w, v ≠ w →
      U v w * U w v = W v w * W w v) :
    secondMomentDefect degree U W = 0 := by
  unfold secondMomentDefect
  exact sub_eq_zero.mpr (blockConnection_secondMoment_eq degree U W hreverse)

/--
The first two trace defects vanish for any two unitary connections on the
same finite graph, represented by block transports with the same degree
diagonal.
-/
theorem first_two_moment_defects_eq_zero
    (degree : V → ℂ)
    (adj : V → V → Prop)
    (U W : V → V → Matrix S S ℂ)
    (hsymm : ∀ v w, adj v w ↔ adj w v)
    (hUrev : ∀ v w, adj v w → U w v = (U v w)ᴴ)
    (hWrev : ∀ v w, adj v w → W w v = (W v w)ᴴ)
    (hUzero : ∀ v w, ¬ adj v w → U v w = 0)
    (hWzero : ∀ v w, ¬ adj v w → W v w = 0)
    (hUunitary : ∀ v w, adj v w → U v w * (U v w)ᴴ = 1)
    (hWunitary : ∀ v w, adj v w → W v w * (W v w)ᴴ = 1) :
    firstMomentDefect degree U W = 0 ∧
    secondMomentDefect degree U W = 0 := by
  constructor
  · exact firstMomentDefect_eq_zero degree U W
  · apply secondMomentDefect_eq_zero
    exact reverse_products_eq_of_unitary_transports
      adj U W hsymm hUrev hWrev hUzero hWzero hUunitary hWunitary

end GeneralFieldTheory
