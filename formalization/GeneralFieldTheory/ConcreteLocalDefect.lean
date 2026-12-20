import GeneralFieldTheory.ConcreteMoments

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- Reindexing a matrix power by a finite equivalence preserves its trace. -/
theorem trace_pow_reindex
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) (k : ℕ) :
    Matrix.trace (M ^ k) =
      Matrix.trace ((M.submatrix e e) ^ k) := by
  have hpow : (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
    induction k with
    | zero => simp [Matrix.submatrix_one_equiv]
    | succ k ih =>
        rw [pow_succ, ih, pow_succ, Matrix.submatrix_mul_equiv]
  rw [hpow]
  exact trace_reindex e (M ^ k)

/-- Transfer the k-th trace moment from Hilbert indices to point indices. -/
theorem connectionOperatorWithAxis_trace_pow_eq_point
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (k : ℕ) :
    Matrix.trace (connectionOperatorWithAxis m θ ax ^ k) =
      Matrix.trace (pOp m θ ax ^ k) := by
  rw [connOp_eq_submatrix m θ ax]
  exact (trace_pow_reindex (eqPtC m) (pOp m θ ax) k).symm

/--
The k-th trace moment of the point operator is the sum over vertices of the
traces of the diagonal blocks of the k-th power of the block connection.
-/
theorem trace_pOpO_pow_eq_sum_local
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o] (k : ℕ) :
    Matrix.trace (pOpO m θ ax o ^ k) =
      ∑ x : Pt m,
        Matrix.trace
          ((blockConnection (pointBlockDegree m)
              (pointBlockTransport m θ ax o) ^ k) x x) := by
  rw [pOpO_eq_flattenBlocks_blockConnection m θ ax o, ← flattenBlocks_pow,
    trace_flattenBlocks_eq_blockTrace]
  first
    | done
    | exact rfl
    | simp [blockTrace]

/-- The k-th trace of `HC` as a trace of a power of the point operator. -/
theorem trace_HC_pow_eq_pOpO (m : ℕ) (θ : ℝ) (k : ℕ) :
    Matrix.trace (HC m θ ^ k) =
      Matrix.trace (pOpO m θ faceAxis (levelOrientation m) ^ k) := by
  unfold HC
  rw [connectionOperatorWithAxis_trace_pow_eq_point m θ faceAxis k,
    pOp_eq_pOpO m θ faceAxis]
  first
    | done
    | rfl

/-- The k-th trace of the commuting control as a trace of a point operator power. -/
theorem trace_HCprime_pow_eq_pOpO (m : ℕ) (θ : ℝ) (k : ℕ) :
    Matrix.trace (HCprime m θ ^ k) =
      Matrix.trace (pOpO m θ (fun _ => 2) (levelOrientation m) ^ k) := by
  unfold HCprime
  rw [connectionOperatorWithAxis_trace_pow_eq_point m θ (fun _ => 2) k,
    pOp_eq_pOpO m θ (fun _ => 2)]
  first
    | done
    | rfl

/-- Local contribution of the vertex `x` to the k-th trace defect. -/
noncomputable def localDefect (m : ℕ) (θ : ℝ) (k : ℕ) (x : Pt m) : ℂ :=
  Matrix.trace
      ((blockConnection (pointBlockDegree m)
          (pointBlockTransport m θ faceAxis (levelOrientation m)) ^ k) x x) -
    Matrix.trace
      ((blockConnection (pointBlockDegree m)
          (pointBlockTransport m θ (fun _ => 2) (levelOrientation m)) ^ k) x x)

/-- The k-th trace defect is the sum of the local vertex contributions. -/
theorem trace_defect_eq_sum_localDefect (m : ℕ) (θ : ℝ) (k : ℕ) :
    Matrix.trace (HC m θ ^ k) - Matrix.trace (HCprime m θ ^ k) =
      ∑ x : Pt m, localDefect m θ k x := by
  rw [trace_HC_pow_eq_pOpO m θ k, trace_HCprime_pow_eq_pOpO m θ k,
    trace_pOpO_pow_eq_sum_local m θ faceAxis (levelOrientation m) k,
    trace_pOpO_pow_eq_sum_local m θ (fun _ => 2) (levelOrientation m) k,
    ← Finset.sum_sub_distrib]
  rfl

end GeneralFieldTheory
