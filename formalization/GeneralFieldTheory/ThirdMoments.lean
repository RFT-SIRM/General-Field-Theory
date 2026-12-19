import GeneralFieldTheory.BlockFlattening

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
  apply Finset.sum_congr rfl
  intro u hu
  rfl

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

end GeneralFieldTheory
