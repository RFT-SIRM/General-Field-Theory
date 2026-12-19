import GeneralFieldTheory.BlockFlattening
import GeneralFieldTheory.TraceMoments

namespace GeneralFieldTheory

open Matrix

variable {V S : Type*}
variable [Fintype V] [DecidableEq V]
variable [Fintype S] [DecidableEq S]

/--
The directed length-three closed-walk sum of a block matrix.
A term follows the ordered cycle v → u → w → v and takes the
internal matrix trace of its transport product.
-/
def blockThreeCycleSum
    (M : Matrix V V (Matrix S S ℂ)) : ℂ :=
  ∑ v : V, ∑ w : V, ∑ u : V,
    Matrix.trace (M v u * M u w * M w v)

/--
The third block trace moment is exactly the sum of internal holonomy traces
over all directed closed walks of length three.
-/
theorem blockTrace_cube_eq_blockThreeCycleSum
    (M : Matrix V V (Matrix S S ℂ)) :
    blockTrace (M * M * M) = blockThreeCycleSum M := by
  classical
  unfold blockTrace blockThreeCycleSum
  apply Finset.sum_congr rfl
  intro v hv
  rw [Matrix.mul_apply]
  rw [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Matrix.mul_apply]
  rw [Finset.sum_mul]
  rw [Matrix.trace_sum]

/--
The triangle-cycle sum restricts the closed-walk sum to triples of
pairwise distinct graph vertices. If the block matrix has zero diagonal,
every closed walk with a repeated consecutive vertex contributes zero.
-/
def blockTriangleCycleSum
    (M : Matrix V V (Matrix S S ℂ)) : ℂ :=
  ∑ v : V, ∑ w : V, ∑ u : V,
    if v ≠ u ∧ u ≠ w ∧ w ≠ v then
      Matrix.trace (M v u * M u w * M w v)
    else 0

/-- Zero-diagonal block matrices have no length-three closed walks with a loop. -/
theorem blockThreeCycleSum_eq_blockTriangleCycleSum
    (M : Matrix V V (Matrix S S ℂ))
    (hdiag : ∀ v, M v v = 0) :
    blockThreeCycleSum M = blockTriangleCycleSum M := by
  classical
  unfold blockThreeCycleSum blockTriangleCycleSum
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hvu : v = u
  · subst u
    simp [hdiag]
  · by_cases huw : u = w
    · subst w
      simp [hdiag]
    · by_cases hwv : w = v
      · subst w
        simp [hdiag]
      · simp [hvu, huw, hwv]

/--
For a zero-diagonal block adjacency matrix, the third trace moment is the
directed sum of triangle holonomy traces. This is the algebraic reduction
needed before imposing a particular graph's triangle geometry.
-/
theorem blockTrace_cube_eq_blockTriangleCycleSum
    (M : Matrix V V (Matrix S S ℂ))
    (hdiag : ∀ v, M v v = 0) :
    blockTrace (M * M * M) = blockTriangleCycleSum M := by
  rw [blockTrace_cube_eq_blockThreeCycleSum]
  exact blockThreeCycleSum_eq_blockTriangleCycleSum M hdiag

/--
If two zero-diagonal block connections have the same trace on every
oriented triangle, their third adjacency moments agree.
-/
theorem blockTrace_cube_eq_of_triangleHolonomies
    (M N : Matrix V V (Matrix S S ℂ))
    (hMdiag : ∀ v, M v v = 0)
    (hNdiag : ∀ v, N v v = 0)
    (hcycle : ∀ v u w, v ≠ u → u ≠ w → w ≠ v →
      Matrix.trace (M v u * M u w * M w v) =
      Matrix.trace (N v u * N u w * N w v)) :
    blockTrace (M * M * M) = blockTrace (N * N * N) := by
  rw [blockTrace_cube_eq_blockTriangleCycleSum M hMdiag,
      blockTrace_cube_eq_blockTriangleCycleSum N hNdiag]
  classical
  unfold blockTriangleCycleSum
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hpair : v ≠ u ∧ u ≠ w ∧ w ≠ v
  · rcases hpair with ⟨hvu, huw, hwv⟩
    simp [hvu, huw, hwv, hcycle v u w hvu huw hwv]
  · simp [hpair]


/-- A scalar identity factor at the left of a matrix product factors out of trace. -/
private theorem trace_scalarOne_left
    (d : ℂ) (A B : Matrix S S ℂ) :
    Matrix.trace ((d • (1 : Matrix S S ℂ)) * A * B) =
      d * Matrix.trace (A * B) := by
  calc
    Matrix.trace ((d • (1 : Matrix S S ℂ)) * A * B) =
        Matrix.trace (d • (A * B)) := by
          congr 1
          simp [Matrix.mul_assoc, smul_mul_assoc]
    _ = d * Matrix.trace (A * B) := by simp

/-- The same scalar identity factor can be moved out when it is in the middle. -/
private theorem trace_scalarOne_middle
    (d : ℂ) (A B : Matrix S S ℂ) :
    Matrix.trace (A * (d • (1 : Matrix S S ℂ)) * B) =
      d * Matrix.trace (A * B) := by
  calc
    Matrix.trace (A * (d • (1 : Matrix S S ℂ)) * B) =
        Matrix.trace (B * A * (d • (1 : Matrix S S ℂ)) ) := by
          simpa [Matrix.mul_assoc] using
            (Matrix.trace_mul_cycle A (d • (1 : Matrix S S ℂ)) B)
    _ = Matrix.trace ((d • (1 : Matrix S S ℂ)) * B * A) := by
          simpa [Matrix.mul_assoc] using
            (Matrix.trace_mul_cycle B A (d • (1 : Matrix S S ℂ)))
    _ = d * Matrix.trace (B * A) := trace_scalarOne_left d B A
    _ = d * Matrix.trace (A * B) := by rw [Matrix.trace_mul_comm]

/-- The same scalar identity factor can be moved out when it is on the right. -/
private theorem trace_scalarOne_right
    (d : ℂ) (A B : Matrix S S ℂ) :
    Matrix.trace (A * B * (d • (1 : Matrix S S ℂ))) =
      d * Matrix.trace (A * B) := by
  calc
    Matrix.trace (A * B * (d • (1 : Matrix S S ℂ))) =
        Matrix.trace ((d • (1 : Matrix S S ℂ)) * A * B) := by
          simpa [Matrix.mul_assoc] using
            (Matrix.trace_mul_cycle A B (d • (1 : Matrix S S ℂ)))
    _ = d * Matrix.trace (A * B) := trace_scalarOne_left d A B

/--
For the full block connection (a common scalar degree block on the diagonal
and negative transports off the diagonal), the trace of each closed
three-step walk is independent of the connection if reverse-edge products
agree and, for distinct triples, the triangle holonomy traces agree.
-/
theorem blockConnection_cycleTerm_eq_of_reverseProducts_and_triangleHolonomies
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ)
    (hreverse : ∀ v w, v ≠ w →
      U v w * U w v = W v w * W w v)
    (htriangle : ∀ v u w, v ≠ u → u ≠ w → w ≠ v →
      Matrix.trace (U v u * U u w * U w v) =
      Matrix.trace (W v u * W u w * W w v))
    (v u w : V) :
    Matrix.trace
      (blockConnection degree U v u *
        blockConnection degree U u w *
        blockConnection degree U w v) =
    Matrix.trace
      (blockConnection degree W v u *
        blockConnection degree W u w *
        blockConnection degree W w v) := by
  classical
  by_cases hvu : v = u
  · subst u
    by_cases hvw : v = w
    · subst w
      simp [blockConnection]
    · have hwv : w ≠ v := Ne.symm hvw
      calc
        Matrix.trace
            (blockConnection degree U v v *
              blockConnection degree U v w *
              blockConnection degree U w v) =
            degree v * Matrix.trace (U v w * U w v) := by
              simp [blockConnection, hvw, hwv, trace_scalarOne_left, Matrix.mul_assoc]
        _ = degree v * Matrix.trace (W v w * W w v) := by
              rw [congrArg Matrix.trace (hreverse v w hvw)]
        _ = Matrix.trace
            (blockConnection degree W v v *
              blockConnection degree W v w *
              blockConnection degree W w v) := by
              simp [blockConnection, hvw, hwv, trace_scalarOne_left, Matrix.mul_assoc]
  · by_cases huw : u = w
    · subst w
      calc
        Matrix.trace
            (blockConnection degree U v u *
              blockConnection degree U u u *
              blockConnection degree U u v) =
            degree u * Matrix.trace (U v u * U u v) := by
              simp [blockConnection, hvu, Ne.symm hvu,
                trace_scalarOne_middle, Matrix.mul_assoc]
        _ = degree u * Matrix.trace (W v u * W u v) := by
              rw [congrArg Matrix.trace (hreverse v u hvu)]
        _ = Matrix.trace
            (blockConnection degree W v u *
              blockConnection degree W u u *
              blockConnection degree W u v) := by
              simp [blockConnection, hvu, Ne.symm hvu,
                trace_scalarOne_middle, Matrix.mul_assoc]
    · by_cases hwv : w = v
      · subst v
        have hwu : w ≠ u := Ne.symm hvu
        calc
          Matrix.trace
              (blockConnection degree U w u *
                blockConnection degree U u w *
                blockConnection degree U w w) =
              degree w * Matrix.trace (U w u * U u w) := by
                simp [blockConnection, hwu, Ne.symm hwu,
                  trace_scalarOne_right, Matrix.mul_assoc]
          _ = degree w * Matrix.trace (W w u * W u w) := by
                rw [congrArg Matrix.trace (hreverse w u hwu)]
          _ = Matrix.trace
              (blockConnection degree W w u *
                blockConnection degree W u w *
                blockConnection degree W w w) := by
                simp [blockConnection, hwu, Ne.symm hwu,
                  trace_scalarOne_right, Matrix.mul_assoc]
      · have hcycle := htriangle v u w hvu huw hwv
        calc
          Matrix.trace
              (blockConnection degree U v u *
                blockConnection degree U u w *
                blockConnection degree U w v) =
              - Matrix.trace (U v u * U u w * U w v) := by
                simp [blockConnection, hvu, huw, hwv, Matrix.mul_assoc]
          _ = - Matrix.trace (W v u * W u w * W w v) := by rw [hcycle]
          _ = Matrix.trace
              (blockConnection degree W v u *
                blockConnection degree W u w *
                blockConnection degree W w v) := by
                simp [blockConnection, hvu, huw, hwv, Matrix.mul_assoc]

/--
The third trace moment of the full block connection is independent of the
connection once reverse-edge products and triangle holonomy traces agree.
This includes the diagonal degree contribution; it is not merely a theorem
for zero-diagonal adjacency matrices.
-/
theorem blockConnection_thirdMoment_eq_of_reverseProducts_and_triangleHolonomies
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ)
    (hreverse : ∀ v w, v ≠ w →
      U v w * U w v = W v w * W w v)
    (htriangle : ∀ v u w, v ≠ u → u ≠ w → w ≠ v →
      Matrix.trace (U v u * U u w * U w v) =
      Matrix.trace (W v u * W u w * W w v)) :
    blockTrace
        (blockConnection degree U * blockConnection degree U *
          blockConnection degree U) =
    blockTrace
        (blockConnection degree W * blockConnection degree W *
          blockConnection degree W) := by
  rw [blockTrace_cube_eq_blockThreeCycleSum,
      blockTrace_cube_eq_blockThreeCycleSum]
  unfold blockThreeCycleSum
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro u hu
  exact blockConnection_cycleTerm_eq_of_reverseProducts_and_triangleHolonomies
    degree U W hreverse htriangle v u w

end GeneralFieldTheory
