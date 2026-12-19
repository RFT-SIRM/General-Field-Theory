import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace GeneralFieldTheory

open Matrix

/-!
# Connection-independent first and second block moments

The statements in this file are for a finite graph with a fixed internal
finite-dimensional space. The diagonal degree blocks are common to both
connections. The only connection-dependent data are the off-diagonal
transport blocks.

The second-moment theorem isolates the exact local identity needed in the
gasket model: for each pair of distinct vertices, the product of the
forward and reverse transport blocks is independent of the connection.
For SU(2) edge transports this product is the identity on an edge and zero
off the graph. The geometric specialization to the pinned gasket is a
separate theorem and is not assumed here.
-/

variable {V S : Type*}
variable [Fintype V] [DecidableEq V]
variable [Fintype S] [DecidableEq S]

/-- A block operator with a common scalar degree term on its diagonal. -/
def blockConnection
    (degree : V → ℂ)
    (transport : V → V → Matrix S S ℂ) :
    Matrix V V (Matrix S S ℂ) :=
  fun v w =>
    if v = w then
      degree v • (1 : Matrix S S ℂ)
    else
      - transport v w

/--
Trace over the graph vertices and the internal indices.
This is the ordinary trace of the corresponding flattened operator on
V × S; equivalently, it is the outer sum of the traces of the diagonal
internal blocks.
-/
noncomputable def blockTrace
    (M : Matrix V V (Matrix S S ℂ)) : ℂ :=
  ∑ v : V, Matrix.trace (M v v)

/-- First block moment: the trace depends only on the common diagonal blocks. -/
theorem blockConnection_firstMoment_eq
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ) :
    blockTrace (blockConnection degree U) =
      blockTrace (blockConnection degree W) := by
  unfold blockTrace
  apply Finset.sum_congr rfl
  intro v hv
  simp [blockConnection]

/--
Second block moment is independent of the connection whenever every
forward/reverse block product agrees. Diagonal blocks are held fixed.
-/
theorem blockConnection_secondMoment_eq
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ)
    (hreverse : ∀ v w, v ≠ w →
      U v w * U w v = W v w * W w v) :
    blockTrace (blockConnection degree U * blockConnection degree U) =
      blockTrace (blockConnection degree W * blockConnection degree W) := by
  have hblock : ∀ v w,
      blockConnection degree U v w * blockConnection degree U w v =
        blockConnection degree W v w * blockConnection degree W w v := by
    intro v w
    by_cases hvw : v = w
    · subst w
      simp [blockConnection]
    · simp [blockConnection, hvw, hvw.symm, hreverse v w hvw]
  unfold blockTrace
  apply Finset.sum_congr rfl
  intro v hv
  change Matrix.trace
      (∑ w : V,
        blockConnection degree U v w * blockConnection degree U w v) =
    Matrix.trace
      (∑ w : V,
        blockConnection degree W v w * blockConnection degree W w v)
  apply congrArg Matrix.trace
  apply Finset.sum_congr rfl
  intro w hw
  exact hblock v w

/--
A convenient sufficient condition for the reverse-block hypothesis:
both connections have the same edge relation, and the product of a
transport with its reverse is the identity precisely on edges.
-/
theorem blockConnection_secondMoment_eq_of_adjacency
    (degree : V → ℂ)
    (adj : V → V → Prop)
    (U W : V → V → Matrix S S ℂ)
    (hU : ∀ v w, v ≠ w →
      U v w * U w v = if adj v w then 1 else 0)
    (hW : ∀ v w, v ≠ w →
      W v w * W w v = if adj v w then 1 else 0) :
    blockTrace (blockConnection degree U * blockConnection degree U) =
      blockTrace (blockConnection degree W * blockConnection degree W) := by
  apply blockConnection_secondMoment_eq
  intro v w hvw
  rw [hU v w hvw, hW v w hvw]

end GeneralFieldTheory
