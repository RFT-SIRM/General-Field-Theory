import GeneralFieldTheory.MatrixLocality
import GeneralFieldTheory.TraceMoments

namespace GeneralFieldTheory

open Matrix

section BlockLocality

variable {V S : Type*} [Fintype V] [DecidableEq V]
variable [Fintype S] [DecidableEq S]

/--
A block connection whose transport vanishes off the adjacency relation moves
any distance function that is 1-Lipschitz along adjacent pairs by at most one
step.
-/
theorem blockConnection_movesAtMostOne
    (d : V → ℕ) (Adj : V → V → Prop)
    (hd : ∀ i j, Adj i j → d j ≤ d i + 1 ∧ d i ≤ d j + 1)
    (degree : V → ℂ) (U : V → V → Matrix S S ℂ)
    (hU : ∀ i j, i ≠ j → ¬ Adj i j → U i j = 0) :
    MovesAtMostOne d (blockConnection degree U) := by
  intro i j hij
  by_cases h : i = j
  · subst h
    omega
  · by_cases hadj : Adj i j
    · exact hd i j hadj
    · exfalso
      apply hij
      simp [blockConnection, h, hU i j h hadj]

/--
Two block connections agree at every entry whose endpoints lie in the ball,
provided the degrees and the transports agree there.
-/
theorem blockConnection_entry_eq_of_agree
    (d : V → ℕ) (r : ℕ)
    (degree degree' : V → ℂ) (U W : V → V → Matrix S S ℂ)
    (hdeg : ∀ i, d i ≤ r → degree i = degree' i)
    (hUW : ∀ i j, d i ≤ r → d j ≤ r → i ≠ j → U i j = W i j) :
    ∀ i j, d i ≤ r → d j ≤ r →
      blockConnection degree U i j = blockConnection degree' W i j := by
  intro i j hi hj
  by_cases h : i = j
  · subst h
    simp [blockConnection, hdeg i hi]
  · simp [blockConnection, h, hUW i j hi hj h]

/--
Locality of the diagonal block of a power of a block connection: it depends
only on the degrees and transports inside the ball of radius `⌊k/2⌋`.
-/
theorem blockConnection_pow_diag_eq
    (d : V → ℕ) (x : V) (hx : d x = 0)
    (Adj : V → V → Prop)
    (hd : ∀ i j, Adj i j → d j ≤ d i + 1 ∧ d i ≤ d j + 1)
    (degree degree' : V → ℂ) (U W : V → V → Matrix S S ℂ)
    (hU : ∀ i j, i ≠ j → ¬ Adj i j → U i j = 0)
    (hW : ∀ i j, i ≠ j → ¬ Adj i j → W i j = 0)
    (r : ℕ)
    (hdeg : ∀ i, d i ≤ r → degree i = degree' i)
    (hUW : ∀ i j, d i ≤ r → d j ≤ r → i ≠ j → U i j = W i j)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (blockConnection degree U ^ k) x x =
      (blockConnection degree' W ^ k) x x :=
  pow_diag_eq_of_agree_on_ball d x hx
    (blockConnection_movesAtMostOne d Adj hd degree U hU)
    (blockConnection_movesAtMostOne d Adj hd degree' W hW) r
    (blockConnection_entry_eq_of_agree d r degree degree' U W hdeg hUW)
    k hk

/-- The local trace of the diagonal block of a power is local as well. -/
theorem trace_blockConnection_pow_diag_eq
    (d : V → ℕ) (x : V) (hx : d x = 0)
    (Adj : V → V → Prop)
    (hd : ∀ i j, Adj i j → d j ≤ d i + 1 ∧ d i ≤ d j + 1)
    (degree degree' : V → ℂ) (U W : V → V → Matrix S S ℂ)
    (hU : ∀ i j, i ≠ j → ¬ Adj i j → U i j = 0)
    (hW : ∀ i j, i ≠ j → ¬ Adj i j → W i j = 0)
    (r : ℕ)
    (hdeg : ∀ i, d i ≤ r → degree i = degree' i)
    (hUW : ∀ i j, d i ≤ r → d j ≤ r → i ≠ j → U i j = W i j)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    Matrix.trace ((blockConnection degree U ^ k) x x) =
      Matrix.trace ((blockConnection degree' W ^ k) x x) :=
  congrArg Matrix.trace
    (blockConnection_pow_diag_eq d x hx Adj hd degree degree' U W hU hW r
      hdeg hUW k hk)

end BlockLocality

end GeneralFieldTheory
