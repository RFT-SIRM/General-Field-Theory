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

/-- Reindexing a squared matrix by a finite equivalence preserves its trace. -/
theorem trace_square_reindex
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) :
    Matrix.trace (M * M) =
      Matrix.trace ((M.submatrix e e) * (M.submatrix e e)) := by
  rw [Matrix.submatrix_mul_equiv]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact (Equiv.sum_comp e (fun i => (M * M) i i)).symm

/--
The trace of the square of the point-level operator is independent of the
axis assignment. The diagonal of the square is fixed by the degree and the
unitary edge-pair identity, so no global spectrum comparison is needed.
-/
theorem pOpO_trace_square_axis_independent
    (m : ℕ) (θ : ℝ) (ax₁ ax₂ : ℕ → Axis) :
    Matrix.trace (pOpO m θ ax₁ (levelOrientation m) *
        pOpO m θ ax₁ (levelOrientation m)) =
      Matrix.trace (pOpO m θ ax₂ (levelOrientation m) *
        pOpO m θ ax₂ (levelOrientation m)) := by
  classical
  have hanti := levelOrientation_anti m
  simp only [Matrix.trace]
  apply Finset.sum_congr rfl
  intro z hz
  rcases z with ⟨c, i⟩
  change
    (pOpO m θ ax₁ (levelOrientation m) *
      pOpO m θ ax₁ (levelOrientation m)) (c, i) (c, i) =
    (pOpO m θ ax₂ (levelOrientation m) *
      pOpO m θ ax₂ (levelOrientation m)) (c, i) (c, i)
  rw [pOpO_sq_diag m θ ax₁ (levelOrientation m) hanti c i i,
      pOpO_sq_diag m θ ax₂ (levelOrientation m) hanti c i i]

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

/-- The concrete first trace is also independent of the axis assignment. -/
theorem connectionOperatorWithAxis_first_trace_eq
    (m : ℕ) (θ : ℝ) (ax₁ ax₂ : ℕ → Axis) :
    Matrix.trace (connectionOperatorWithAxis m θ ax₁) =
      Matrix.trace (connectionOperatorWithAxis m θ ax₂) := by
  classical
  simp only [Matrix.trace]
  apply Finset.sum_congr rfl
  intro u hu
  simp [connectionOperatorWithAxis]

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
