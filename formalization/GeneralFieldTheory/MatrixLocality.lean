import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace GeneralFieldTheory

open Matrix

section MatrixLocality

variable {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]

/--
A matrix moves the distance function `d` by at most one step: a nonzero
entry `M i j` only joins vertices whose distances differ by at most one.
-/
def MovesAtMostOne (d : V → ℕ) (M : Matrix V V R) : Prop :=
  ∀ i j, M i j ≠ 0 → d j ≤ d i + 1 ∧ d i ≤ d j + 1

/-- From `x` the `a`-th power cannot reach a vertex farther than `a` away. -/
theorem pow_row_eq_zero_of_lt
    (d : V → ℕ) (x : V) (hx : d x = 0)
    {M : Matrix V V R} (hM : MovesAtMostOne d M) :
    ∀ a v, a < d v → (M ^ a) x v = 0 := by
  intro a
  induction a with
  | zero =>
      intro v hv
      have hne : x ≠ v := by
        intro h
        rw [← h, hx] at hv
        omega
      rw [pow_zero]
      exact Matrix.one_apply_ne hne
  | succ a ih =>
      intro v hv
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro w _
      by_cases hMw : M w v = 0
      · simp [hMw]
      · have h1 := (hM w v hMw).1
        have hw : (M ^ a) x w = 0 := ih w (by omega)
        simp [hw]

/-- To `x` the `b`-th power cannot start at a vertex farther than `b` away. -/
theorem pow_col_eq_zero_of_lt
    (d : V → ℕ) (x : V) (hx : d x = 0)
    {M : Matrix V V R} (hM : MovesAtMostOne d M) :
    ∀ b w, b < d w → (M ^ b) w x = 0 := by
  intro b
  induction b with
  | zero =>
      intro w hw
      have hne : w ≠ x := by
        intro h
        rw [h, hx] at hw
        omega
      rw [pow_zero]
      exact Matrix.one_apply_ne hne
  | succ b ih =>
      intro w hw
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hMu : M w u = 0
      · simp [hMu]
      · have h2 := (hM w u hMu).2
        have hu : (M ^ b) u x = 0 := ih u (by omega)
        simp [hu]

/-- Rows of powers from `x` agree when the matrices agree on the ball. -/
theorem pow_row_eq_of_agree_on_ball
    (d : V → ℕ) (x : V) (hx : d x = 0)
    {M N : Matrix V V R}
    (hM : MovesAtMostOne d M) (hN : MovesAtMostOne d N)
    (r : ℕ)
    (hagree : ∀ i j, d i ≤ r → d j ≤ r → M i j = N i j) :
    ∀ a, a ≤ r → ∀ v, d v ≤ r → (M ^ a) x v = (N ^ a) x v := by
  intro a
  induction a with
  | zero =>
      intro _ v _
      simp
  | succ a ih =>
      intro ha v hv
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : d w ≤ r
      · rw [ih (by omega) w hw, hagree w v hw hv]
      · have hz1 := pow_row_eq_zero_of_lt d x hx hM a w (by omega)
        have hz2 := pow_row_eq_zero_of_lt d x hx hN a w (by omega)
        simp [hz1, hz2]

/-- Columns of powers into `x` agree when the matrices agree on the ball. -/
theorem pow_col_eq_of_agree_on_ball
    (d : V → ℕ) (x : V) (hx : d x = 0)
    {M N : Matrix V V R}
    (hM : MovesAtMostOne d M) (hN : MovesAtMostOne d N)
    (r : ℕ)
    (hagree : ∀ i j, d i ≤ r → d j ≤ r → M i j = N i j) :
    ∀ b, b ≤ r + 1 → ∀ w, d w ≤ r → (M ^ b) w x = (N ^ b) w x := by
  intro b
  induction b with
  | zero =>
      intro _ w _
      simp
  | succ b ih =>
      intro hb w hw
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : d u ≤ r
      · rw [hagree w u hw hu, ih (by omega) u hu]
      · have hz1 := pow_col_eq_zero_of_lt d x hx hM b u (by omega)
        have hz2 := pow_col_eq_zero_of_lt d x hx hN b u (by omega)
        simp [hz1, hz2]

/--
Locality of a diagonal block of a matrix power (Lemma 1 of
`LEVEL_RECURRENCE.md`, in graph-independent form). If two matrices move the
distance function `d` from `x` by at most one step and agree on all entries
whose endpoints lie within distance `r` of `x`, then the diagonal entries at
`x` of their `k`-th powers agree for every `k ≤ 2 r + 1`.
-/
theorem pow_diag_eq_of_agree_on_ball
    (d : V → ℕ) (x : V) (hx : d x = 0)
    {M N : Matrix V V R}
    (hM : MovesAtMostOne d M) (hN : MovesAtMostOne d N)
    (r : ℕ)
    (hagree : ∀ i j, d i ≤ r → d j ≤ r → M i j = N i j)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (M ^ k) x x = (N ^ k) x x := by
  have hsplit : k / 2 + (k - k / 2) = k := by omega
  have ha : k / 2 ≤ r := by omega
  have hb : k - k / 2 ≤ r + 1 := by omega
  have hmul : ∀ A : Matrix V V R,
      (A ^ k) x x = ∑ v, (A ^ (k / 2)) x v * (A ^ (k - k / 2)) v x := by
    intro A
    calc (A ^ k) x x
        = (A ^ (k / 2) * A ^ (k - k / 2)) x x := by
          rw [← pow_add, hsplit]
      _ = ∑ v, (A ^ (k / 2)) x v * (A ^ (k - k / 2)) v x :=
          Matrix.mul_apply
  rw [hmul M, hmul N]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : d v ≤ r
  · rw [pow_row_eq_of_agree_on_ball d x hx hM hN r hagree (k / 2) ha v hv,
      pow_col_eq_of_agree_on_ball d x hx hM hN r hagree (k - k / 2) hb v hv]
  · have hz1 := pow_row_eq_zero_of_lt d x hx hM (k / 2) v (by omega)
    have hz2 := pow_row_eq_zero_of_lt d x hx hN (k / 2) v (by omega)
    simp [hz1, hz2]

end MatrixLocality

end GeneralFieldTheory
