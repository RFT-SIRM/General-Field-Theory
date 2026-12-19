import GeneralFieldTheory.UnitaryMoments

namespace GeneralFieldTheory

open Matrix

variable {V S : Type*}
variable [Fintype V] [DecidableEq V]
variable [Fintype S] [DecidableEq S]

/--
Flatten a block matrix indexed by graph vertices and internal states into
an ordinary matrix indexed by pairs (vertex, internal state).
-/
def flattenBlocks
    (M : Matrix V V (Matrix S S ℂ)) :
    Matrix (V × S) (V × S) ℂ :=
  fun a b => M a.1 b.1 a.2 b.2

/-- Flattening preserves matrix multiplication. -/
theorem flattenBlocks_mul
    (A B : Matrix V V (Matrix S S ℂ)) :
    flattenBlocks (A * B) = flattenBlocks A * flattenBlocks B := by
  classical
  ext ⟨v, i⟩ ⟨w, j⟩
  simp only [flattenBlocks, Matrix.mul_apply, Matrix.sum_apply,
    Finset.sum_apply, Fintype.sum_prod_type]

/-- The ordinary trace of the flattened matrix is the block trace. -/
theorem trace_flattenBlocks_eq_blockTrace
    (M : Matrix V V (Matrix S S ℂ)) :
    Matrix.trace (flattenBlocks M) = blockTrace M := by
  classical
  simp [flattenBlocks, blockTrace, Matrix.trace, Fintype.sum_prod_type]

/--
For every natural n, flattening commutes with the n-th matrix power.
This connects block moment identities to ordinary traces on V × S.
-/
theorem flattenBlocks_pow
    (M : Matrix V V (Matrix S S ℂ)) (n : ℕ) :
    flattenBlocks (M ^ n) = (flattenBlocks M) ^ n := by
  induction n with
  | zero =>
      ext ⟨v, i⟩ ⟨w, j⟩
      by_cases hvw : v = w
      · subst w
        simp [flattenBlocks, Matrix.one_apply]
      · simp [flattenBlocks, Matrix.one_apply, hvw]
  | succ n ih =>
      rw [pow_succ, flattenBlocks_mul, ih, pow_succ]

/-- The first flattened trace moment is independent of the connection. -/
theorem flattened_firstMoment_eq
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ) :
    Matrix.trace (flattenBlocks (blockConnection degree U)) =
      Matrix.trace (flattenBlocks (blockConnection degree W)) := by
  rw [trace_flattenBlocks_eq_blockTrace, trace_flattenBlocks_eq_blockTrace]
  exact blockConnection_firstMoment_eq degree U W

/-- The second flattened trace moment is independent under the reverse-product condition. -/
theorem flattened_secondMoment_eq
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ)
    (hreverse : ∀ v w, v ≠ w →
      U v w * U w v = W v w * W w v) :
    Matrix.trace ((flattenBlocks (blockConnection degree U)) ^ 2) =
      Matrix.trace ((flattenBlocks (blockConnection degree W)) ^ 2) := by
  rw [← flattenBlocks_pow, ← flattenBlocks_pow]
  rw [trace_flattenBlocks_eq_blockTrace, trace_flattenBlocks_eq_blockTrace]
  simpa only [pow_two] using blockConnection_secondMoment_eq degree U W hreverse

end GeneralFieldTheory
