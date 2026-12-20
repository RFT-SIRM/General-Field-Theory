import GeneralFieldTheory.MatrixLocality

namespace GeneralFieldTheory

open Matrix

section TransferLocality

variable {V W R : Type*}
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Semiring R]

/--
A sum over `V` equals a sum over `W` when both summands vanish outside the
balls and the balls correspond bijectively under `φ`.
-/
theorem sum_eq_of_ball_embedding
    (dV : V → ℕ) (dW : W → ℕ) (φ : V → W) (r : ℕ)
    (hinj : ∀ v v', dV v ≤ r → dV v' ≤ r → φ v = φ v' → v = v')
    (hsurj : ∀ w, dW w ≤ r → ∃ v, dV v ≤ r ∧ φ v = w)
    (f : V → R) (g : W → R)
    (hf : ∀ v, r < dV v → f v = 0)
    (hg : ∀ w, r < dW w → g w = 0)
    (hfg : ∀ v, dV v ≤ r → f v = g (φ v)) :
    ∑ v, f v = ∑ w, g w := by
  obtain ⟨S, hS⟩ : ∃ S : Finset V,
      S = Finset.univ.filter (fun v => dV v ≤ r) := ⟨_, rfl⟩
  have hmem : ∀ v, v ∈ S ↔ dV v ≤ r := by
    intro v
    rw [hS]
    simp
  have h1 : ∑ v ∈ S, f v = ∑ v, f v := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro v _ hv
    apply hf
    by_contra hc
    exact hv ((hmem v).2 (not_lt.mp hc))
  have h2 : ∑ v ∈ S, f v = ∑ v ∈ S, g (φ v) := by
    apply Finset.sum_congr rfl
    intro v hv
    exact hfg v ((hmem v).1 hv)
  have h3 : ∑ w ∈ S.image φ, g w = ∑ v ∈ S, g (φ v) := by
    apply Finset.sum_image
    intro v hv v' hv' h
    exact hinj v v' ((hmem v).1 (Finset.mem_coe.mp hv))
      ((hmem v').1 (Finset.mem_coe.mp hv')) h
  have h4 : ∑ w ∈ S.image φ, g w = ∑ w, g w := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    apply hg
    by_contra hc
    obtain ⟨v, hv, hvw⟩ := hsurj w (not_lt.mp hc)
    apply hw
    rw [Finset.mem_image]
    exact ⟨v, (hmem v).2 hv, hvw⟩
  rw [← h1, h2, ← h3, h4]

/-- A diagonal entry of a power as a sum over the middle vertex. -/
theorem pow_diag_apply_eq_sum
    {T : Type*} [Fintype T] [DecidableEq T]
    (A : Matrix T T R) (i : T) (a b : ℕ) :
    (A ^ (a + b)) i i = ∑ v, (A ^ a) i v * (A ^ b) v i := by
  rw [pow_add, Matrix.mul_apply]

/-- Rows of powers from `x` and `φ x` correspond on the ball. -/
theorem pow_row_eq_of_embedding
    (dV : V → ℕ) (dW : W → ℕ) (φ : V → W) (x : V)
    (hxV : dV x = 0) (hxW : dW (φ x) = 0)
    {M : Matrix V V R} {N : Matrix W W R}
    (hM : MovesAtMostOne dV M) (hN : MovesAtMostOne dW N)
    (r : ℕ)
    (hinj : ∀ v v', dV v ≤ r → dV v' ≤ r → φ v = φ v' → v = v')
    (hsurj : ∀ w, dW w ≤ r → ∃ v, dV v ≤ r ∧ φ v = w)
    (hagree : ∀ i j, dV i ≤ r → dV j ≤ r → M i j = N (φ i) (φ j)) :
    ∀ a, a ≤ r → ∀ v, dV v ≤ r → (M ^ a) x v = (N ^ a) (φ x) (φ v) := by
  intro a
  induction a with
  | zero =>
      intro _ v hv
      by_cases h : x = v
      · rw [← h]
        simp
      · have hne : φ x ≠ φ v := fun h' => h (hinj x v (by omega) hv h')
        rw [pow_zero, pow_zero, Matrix.one_apply_ne h,
          Matrix.one_apply_ne hne]
  | succ a ih =>
      intro ha v hv
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      apply sum_eq_of_ball_embedding dV dW φ r hinj hsurj
      · intro w hw
        change (M ^ a) x w * M w v = 0
        have hz := pow_row_eq_zero_of_lt dV x hxV hM a w (by omega)
        simp [hz]
      · intro w hw
        change (N ^ a) (φ x) w * N w (φ v) = 0
        have hz := pow_row_eq_zero_of_lt dW (φ x) hxW hN a w (by omega)
        simp [hz]
      · intro w hw
        change (M ^ a) x w * M w v =
          (N ^ a) (φ x) (φ w) * N (φ w) (φ v)
        rw [ih (by omega) w hw, hagree w v hw hv]

/-- Columns of powers into `x` and `φ x` correspond on the ball. -/
theorem pow_col_eq_of_embedding
    (dV : V → ℕ) (dW : W → ℕ) (φ : V → W) (x : V)
    (hxV : dV x = 0) (hxW : dW (φ x) = 0)
    {M : Matrix V V R} {N : Matrix W W R}
    (hM : MovesAtMostOne dV M) (hN : MovesAtMostOne dW N)
    (r : ℕ)
    (hinj : ∀ v v', dV v ≤ r → dV v' ≤ r → φ v = φ v' → v = v')
    (hsurj : ∀ w, dW w ≤ r → ∃ v, dV v ≤ r ∧ φ v = w)
    (hagree : ∀ i j, dV i ≤ r → dV j ≤ r → M i j = N (φ i) (φ j)) :
    ∀ b, b ≤ r + 1 → ∀ w, dV w ≤ r →
      (M ^ b) w x = (N ^ b) (φ w) (φ x) := by
  intro b
  induction b with
  | zero =>
      intro _ w hw
      by_cases h : w = x
      · rw [h]
        simp
      · have hne : φ w ≠ φ x := fun h' => h (hinj w x hw (by omega) h')
        rw [pow_zero, pow_zero, Matrix.one_apply_ne h,
          Matrix.one_apply_ne hne]
  | succ b ih =>
      intro hb w hw
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      apply sum_eq_of_ball_embedding dV dW φ r hinj hsurj
      · intro u hu
        change M w u * (M ^ b) u x = 0
        have hz := pow_col_eq_zero_of_lt dV x hxV hM b u (by omega)
        simp [hz]
      · intro u hu
        change N (φ w) u * (N ^ b) u (φ x) = 0
        have hz := pow_col_eq_zero_of_lt dW (φ x) hxW hN b u (by omega)
        simp [hz]
      · intro u hu
        change M w u * (M ^ b) u x =
          N (φ w) (φ u) * (N ^ b) (φ u) (φ x)
        rw [hagree w u hw hu, ih (by omega) u hu]

/--
Locality with an embedding of balls: if `φ` matches the ball of radius `r`
around `x` with the ball around `φ x`, and `M`, `N` agree on it, then the
diagonal entries at `x` and `φ x` of their `k`-th powers agree for
`k ≤ 2 r + 1`.
-/
theorem pow_diag_eq_of_embedding
    (dV : V → ℕ) (dW : W → ℕ) (φ : V → W) (x : V)
    (hxV : dV x = 0) (hxW : dW (φ x) = 0)
    {M : Matrix V V R} {N : Matrix W W R}
    (hM : MovesAtMostOne dV M) (hN : MovesAtMostOne dW N)
    (r : ℕ)
    (hinj : ∀ v v', dV v ≤ r → dV v' ≤ r → φ v = φ v' → v = v')
    (hsurj : ∀ w, dW w ≤ r → ∃ v, dV v ≤ r ∧ φ v = w)
    (hagree : ∀ i j, dV i ≤ r → dV j ≤ r → M i j = N (φ i) (φ j))
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (M ^ k) x x = (N ^ k) (φ x) (φ x) := by
  have hsplit : k / 2 + (k - k / 2) = k := by omega
  have ha : k / 2 ≤ r := by omega
  have hb : k - k / 2 ≤ r + 1 := by omega
  have hmulM := pow_diag_apply_eq_sum M x (k / 2) (k - k / 2)
  have hmulN := pow_diag_apply_eq_sum N (φ x) (k / 2) (k - k / 2)
  rw [hsplit] at hmulM hmulN
  rw [hmulM, hmulN]
  apply sum_eq_of_ball_embedding dV dW φ r hinj hsurj
  · intro v hv
    change (M ^ (k / 2)) x v * (M ^ (k - k / 2)) v x = 0
    have hz := pow_row_eq_zero_of_lt dV x hxV hM (k / 2) v (by omega)
    simp [hz]
  · intro w hw
    change (N ^ (k / 2)) (φ x) w * (N ^ (k - k / 2)) w (φ x) = 0
    have hz := pow_row_eq_zero_of_lt dW (φ x) hxW hN (k / 2) w (by omega)
    simp [hz]
  · intro v hv
    change (M ^ (k / 2)) x v * (M ^ (k - k / 2)) v x =
      (N ^ (k / 2)) (φ x) (φ v) * (N ^ (k - k / 2)) (φ v) (φ x)
    rw [pow_row_eq_of_embedding dV dW φ x hxV hxW hM hN r hinj hsurj hagree
        (k / 2) ha v hv,
      pow_col_eq_of_embedding dV dW φ x hxV hxW hM hN r hinj hsurj hagree
        (k - k / 2) hb v hv]

end TransferLocality

end GeneralFieldTheory
