import EvgenyTheorem.PointModel2
import EvgenyTheorem.OrientSq
import EvgenyTheorem.CornerLocality
import GeneralFieldTheory.BlockFlattening

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The orientation used by the concrete operator is the vertex-index order. -/
def levelOrientation (m : ℕ) : Point → Point → Prop :=
  fun p q => vIdx m p ≤ vIdx m q

/-- The vertex-index orientation is decidable because its comparison is on naturals. -/
instance levelOrientationDecidableRel (m : ℕ) :
    DecidableRel (levelOrientation m) := by
  intro p q
  unfold levelOrientation
  infer_instance

/-- The canonical vertex-index orientation is antisymmetric on SG(m). -/
theorem levelOrientation_anti (m : ℕ) :
    OAnti m (levelOrientation m) := by
  intro p q hp hq hpq
  constructor
  · intro hpqle hqple
    exact hpq (vIdx_injective_on_vertexOrder m hp hq (le_antisymm hpqle hqple))
  · intro hnot
    change ¬ vIdx m q ≤ vIdx m p at hnot
    change vIdx m p ≤ vIdx m q
    exact (Nat.le_of_lt (Nat.lt_of_not_ge hnot))

/-- Reindexing a matrix by a finite equivalence preserves its trace. -/
theorem trace_reindex
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) :
    Matrix.trace M = Matrix.trace (M.submatrix e e) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact (Equiv.sum_comp e (fun i => M i i)).symm

/-- Reindexing a squared matrix by a finite equivalence preserves its trace. -/
theorem trace_square_reindex
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) :
    Matrix.trace (M * M) =
      Matrix.trace ((M.submatrix e e) * (M.submatrix e e)) := by
  rw [Matrix.submatrix_mul_equiv]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact (Equiv.sum_comp e (fun i => (M * M) i i)).symm

/-- Scalar diagonal used in the point/block representation of the gasket operator. -/
def pointBlockDegree (m : ℕ) (p : Pt m) : ℂ :=
  ((pdeg m p.1 : ℕ) : ℂ)

/--
The off-diagonal transport block is the negative of the corresponding
point-model block. blockConnection supplies the common minus sign, so
its flattening is exactly pOpO.
-/
noncomputable def pointBlockTransport
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (p q : Pt m) : Matrix C2 C2 ℂ :=
  -pHeO_spinBlock m θ ax o p.1 q.1

/-- The point operator is precisely the flattening of the abstract block connection. -/
theorem pOpO_eq_flattenBlocks_blockConnection
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o] :
    pOpO m θ ax o =
      flattenBlocks
        (blockConnection (pointBlockDegree m)
          (pointBlockTransport m θ ax o)) := by
  classical
  ext ⟨p, i⟩ ⟨q, j⟩
  by_cases hpq : p = q
  · subst q
    simp [pOpO, flattenBlocks, blockConnection, pointBlockDegree,
      pHeO_spinBlock, pHeO_diag, Matrix.smul_apply, Matrix.one_apply]
  · have hcoord : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
    simp [pOpO, flattenBlocks, blockConnection, pointBlockDegree,
      pointBlockTransport, pHeO_spinBlock, pHeO, hpq, hcoord]

/--
For every pair of distinct gasket points, the product of a transport block
and its reverse is independent of the axis assignment. On edges this is
the upstream SU(2) pair-unitarity identity; off edges both blocks vanish.
-/
theorem pointBlockTransport_reverse_products_eq
    (m : ℕ) (θ : ℝ) (ax₁ ax₂ : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (hanti : OAnti m o) (p q : Pt m) (hpq : p ≠ q) :
    pointBlockTransport m θ ax₁ o p q *
        pointBlockTransport m θ ax₁ o q p =
      pointBlockTransport m θ ax₂ o p q *
        pointBlockTransport m θ ax₂ o q p := by
  classical
  have hcoord : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  have hp_mem : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  have hq_mem : q.1 ∈ vertexOrder m := List.mem_toFinset.mp q.2
  have hanti' := hanti p.1 q.1 hp_mem hq_mem hcoord
  by_cases hE : EdgeB m p.1.1 p.1.2 q.1.1 q.1.2 = true
  · have h₁ : ∀ i j : C2,
        (∑ k : C2, pHeO m θ ax₁ o p.1 q.1 i k *
          pHeO m θ ax₁ o q.1 p.1 k j) = if i = j then 1 else 0 := by
      intro i j
      exact pHeO_edge_mul m θ ax₁ o hcoord hanti' hE i j
    have h₂ : ∀ i j : C2,
        (∑ k : C2, pHeO m θ ax₂ o p.1 q.1 i k *
          pHeO m θ ax₂ o q.1 p.1 k j) = if i = j then 1 else 0 := by
      intro i j
      exact pHeO_edge_mul m θ ax₂ o hcoord hanti' hE i j
    ext i j
    change
      (∑ k : C2,
        (-pHeO m θ ax₁ o p.1 q.1 i k) *
          (-pHeO m θ ax₁ o q.1 p.1 k j)) =
      (∑ k : C2,
        (-pHeO m θ ax₂ o p.1 q.1 i k) *
          (-pHeO m θ ax₂ o q.1 p.1 k j))
    simp only [neg_mul_neg]
    rw [h₁ i j, h₂ i j]
  · have hE' : EdgeB m q.1.1 q.1.2 p.1.1 p.1.2 ≠ true := by
      rw [EdgeB_symm m]
      exact hE
    have hzero₁ :
        pointBlockTransport m θ ax₁ o p q = 0 := by
      ext i j
      change -pHeO m θ ax₁ o p.1 q.1 i j = 0
      exact neg_eq_zero.mpr
        (pHeO_zero_of_not_edge m θ ax₁ o hcoord hE i j)
    have hzero₂ :
        pointBlockTransport m θ ax₂ o p q = 0 := by
      ext i j
      change -pHeO m θ ax₂ o p.1 q.1 i j = 0
      exact neg_eq_zero.mpr
        (pHeO_zero_of_not_edge m θ ax₂ o hcoord hE i j)
    have hzero₃ :
        pointBlockTransport m θ ax₁ o q p = 0 := by
      ext i j
      change -pHeO m θ ax₁ o q.1 p.1 i j = 0
      exact neg_eq_zero.mpr
        (pHeO_zero_of_not_edge m θ ax₁ o hcoord.symm hE' i j)
    have hzero₄ :
        pointBlockTransport m θ ax₂ o q p = 0 := by
      ext i j
      change -pHeO m θ ax₂ o q.1 p.1 i j = 0
      exact neg_eq_zero.mpr
        (pHeO_zero_of_not_edge m θ ax₂ o hcoord.symm hE' i j)
    simp [hzero₁, hzero₂, hzero₃, hzero₄]

/-- The first point-model trace moment follows from the generic block theorem. -/
theorem pOpO_first_trace_axis_independent
    (m : ℕ) (θ : ℝ) (ax₁ ax₂ : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o] :
    Matrix.trace (pOpO m θ ax₁ o) = Matrix.trace (pOpO m θ ax₂ o) := by
  rw [pOpO_eq_flattenBlocks_blockConnection m θ ax₁ o,
      pOpO_eq_flattenBlocks_blockConnection m θ ax₂ o]
  exact flattened_firstMoment_eq (pointBlockDegree m)
    (pointBlockTransport m θ ax₁ o) (pointBlockTransport m θ ax₂ o)

/-- The second point-model trace moment follows from the generic block theorem. -/
theorem pOpO_trace_square_axis_independent
    (m : ℕ) (θ : ℝ) (ax₁ ax₂ : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (hanti : OAnti m o) :
    Matrix.trace (pOpO m θ ax₁ o * pOpO m θ ax₁ o) =
      Matrix.trace (pOpO m θ ax₂ o * pOpO m θ ax₂ o) := by
  rw [pOpO_eq_flattenBlocks_blockConnection m θ ax₁ o,
      pOpO_eq_flattenBlocks_blockConnection m θ ax₂ o]
  have hreverse := pointBlockTransport_reverse_products_eq
    m θ ax₁ ax₂ o hanti
  simpa only [pow_two] using
    (flattened_secondMoment_eq (pointBlockDegree m)
      (pointBlockTransport m θ ax₁ o)
      (pointBlockTransport m θ ax₂ o) hreverse)

/--
Transfer of the squared trace from the HilbertIndex representation to
the coordinate/point representation used in the geometric locality proof.
-/
theorem connectionOperatorWithAxis_trace_square_eq_point
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) :
    Matrix.trace
        (connectionOperatorWithAxis m θ ax * connectionOperatorWithAxis m θ ax) =
      Matrix.trace (pOp m θ ax * pOp m θ ax) := by
  rw [connOp_eq_submatrix m θ ax]
  exact (trace_square_reindex (eqPtC m) (pOp m θ ax)).symm

/-- The concrete non-commuting and commuting operators have equal second traces. -/
theorem connectionOperatorWithAxis_second_trace_eq
    (m : ℕ) (θ : ℝ) :
    Matrix.trace (HC m θ * HC m θ) =
      Matrix.trace (HCprime m θ * HCprime m θ) := by
  unfold HC HCprime
  rw [connectionOperatorWithAxis_trace_square_eq_point m θ faceAxis,
      connectionOperatorWithAxis_trace_square_eq_point m θ (fun _ => 2),
      pOp_eq_pOpO m θ faceAxis,
      pOp_eq_pOpO m θ (fun _ => 2)]
  exact pOpO_trace_square_axis_independent m θ faceAxis (fun _ => 2)
    (levelOrientation m) (levelOrientation_anti m)

/-- Transfer of the first trace from the HilbertIndex representation to points. -/
theorem connectionOperatorWithAxis_trace_eq_point
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) :
    Matrix.trace (connectionOperatorWithAxis m θ ax) =
      Matrix.trace (pOp m θ ax) := by
  rw [connOp_eq_submatrix m θ ax]
  exact (trace_reindex (eqPtC m) (pOp m θ ax)).symm

/-- The concrete first trace is independent of the axis assignment via the generic block theorem. -/
theorem connectionOperatorWithAxis_first_trace_eq
    (m : ℕ) (θ : ℝ) (ax₁ ax₂ : ℕ → Axis) :
    Matrix.trace (connectionOperatorWithAxis m θ ax₁) =
      Matrix.trace (connectionOperatorWithAxis m θ ax₂) := by
  rw [connectionOperatorWithAxis_trace_eq_point m θ ax₁,
      connectionOperatorWithAxis_trace_eq_point m θ ax₂,
      pOp_eq_pOpO m θ ax₁, pOp_eq_pOpO m θ ax₂]
  exact pOpO_first_trace_axis_independent m θ ax₁ ax₂ (levelOrientation m)

/-- First trace defect of the concrete SU(2) gasket operator and its control. -/
noncomputable def concreteFirstMomentDefect (m : ℕ) (θ : ℝ) : ℂ :=
  Matrix.trace (HC m θ) - Matrix.trace (HCprime m θ)

/-- Second trace defect of the concrete SU(2) gasket operator and its control. -/
noncomputable def concreteSecondMomentDefect (m : ℕ) (θ : ℝ) : ℂ :=
  Matrix.trace (HC m θ * HC m θ) -
    Matrix.trace (HCprime m θ * HCprime m θ)

/-- The first concrete trace defect vanishes at every level and angle. -/
theorem concreteFirstMomentDefect_eq_zero (m : ℕ) (θ : ℝ) :
    concreteFirstMomentDefect m θ = 0 := by
  unfold concreteFirstMomentDefect
  exact sub_eq_zero.mpr
    (connectionOperatorWithAxis_first_trace_eq m θ faceAxis (fun _ => 2))

/-- The second concrete trace defect vanishes at every level and angle. -/
theorem concreteSecondMomentDefect_eq_zero (m : ℕ) (θ : ℝ) :
    concreteSecondMomentDefect m θ = 0 := by
  unfold concreteSecondMomentDefect
  exact sub_eq_zero.mpr (connectionOperatorWithAxis_second_trace_eq m θ)

end GeneralFieldTheory
