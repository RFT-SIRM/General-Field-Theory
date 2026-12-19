import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace GeneralFieldTheory

open Matrix

/-!
# Connection-independent first and second block moments

The statements in this file concern a finite graph with a fixed
finite-dimensional internal space. Both operators have the same diagonal
degree blocks. The connection enters only through off-diagonal transport
blocks.

The second-moment theorem isolates the local identity needed in the gasket
model: for each pair of distinct vertices, the product of the forward and
reverse transport blocks is independent of the connection. For unitary
SU(2) edge transports, this product is the identity on an edge and zero
off the graph. The geometric specialization to the pinned gasket remains
a separate result.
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
Trace over the graph vertices and internal indices. This is the sum of
the traces of the diagonal internal blocks.
-/
noncomputable def blockTrace
    (M : Matrix V V (Matrix S S ℂ)) : ℂ :=
  ∑ v : V, Matrix.trace (M v v)

/-- The first block moment depends only on the common diagonal blocks. -/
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
The second block moment is independent of the connection whenever all
forward/reverse block products agree. The diagonal blocks are already
common by definition.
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
    · simp only [blockConnection, if_neg hvw, if_neg (Ne.symm hvw), neg_mul_neg]
      exact hreverse v w hvw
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
If both connections have identical reverse-edge products, their second
moments agree. In a graph connection the reverse-edge product is the
identity for adjacent vertices and zero for non-edges.
-/
theorem blockConnection_secondMoment_eq_of_common_edge_products
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ)
    (edgeProduct : V → V → Matrix S S ℂ)
    (hU : ∀ v w, v ≠ w → U v w * U w v = edgeProduct v w)
    (hW : ∀ v w, v ≠ w → W v w * W w v = edgeProduct v w) :
    blockTrace (blockConnection degree U * blockConnection degree U) =
      blockTrace (blockConnection degree W * blockConnection degree W) := by
  apply blockConnection_secondMoment_eq
  intro v w hvw
  rw [hU v w hvw, hW v w hvw]

end GeneralFieldTheory
