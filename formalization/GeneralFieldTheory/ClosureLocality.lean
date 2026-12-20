import GeneralFieldTheory.BallReach

namespace GeneralFieldTheory

open Matrix

section ClosureLocality

variable {V W R : Type*}
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Semiring R]

/--
If `φ` maps the vertices within `r - 1` steps of `x` so that every neighbour
of the image comes from a neighbour of the vertex, then every walk of length at
most `r` from `φ x` lifts to a walk from `x`.
-/
theorem lift_reach_of_closure
    (AdjV : V → V → Prop) (AdjW : W → W → Prop) (φ : V → W) (x : V) (r : ℕ)
    (hclosure : ∀ a, (∃ n, n < r ∧ ReachIn AdjV x n a) →
      ∀ w, AdjW (φ a) w → ∃ b, AdjV a b ∧ φ b = w) :
    ∀ n ≤ r, ∀ w, ReachIn AdjW (φ x) n w →
      ∃ v, φ v = w ∧ ReachIn AdjV x n v := by
  intro n
  induction n with
  | zero =>
      intro _ w hw
      exact ⟨x, ((reachIn_zero AdjW (φ x) w).1 hw).symm,
        (reachIn_zero AdjV x x).2 rfl⟩
  | succ n ih =>
      intro hn w hw
      obtain ⟨u, hu, hadj⟩ := (reachIn_succ AdjW (φ x) n w).1 hw
      obtain ⟨a, ha, hreach⟩ := ih (by omega) u hu
      subst ha
      obtain ⟨b, hab, hbw⟩ := hclosure a ⟨n, by omega, hreach⟩ w hadj
      exact ⟨b, hbw, (reachIn_succ AdjV x n b).2 ⟨a, hreach, hab⟩⟩

/--
Locality under a map with closed ball image: the diagonal entries at `x` and
`φ x` of the `k`-th powers agree for `k ≤ 2 r + 1` whenever `φ` is injective
on the ball, the image of the ball is closed under taking neighbours (up to
radius `r`), and the matrices agree on the ball.
-/
theorem pow_diag_eq_of_closure_embedding
    (AdjV : V → V → Prop) (AdjW : W → W → Prop)
    (hsV : ∀ i j, AdjV i j → AdjV j i)
    (hsW : ∀ i j, AdjW i j → AdjW j i)
    (x : V) (φ : V → W)
    {M : Matrix V V R} {N : Matrix W W R}
    (hMs : ∀ i j, M i j ≠ 0 → i = j ∨ AdjV i j)
    (hNs : ∀ i j, N i j ≠ 0 → i = j ∨ AdjW i j)
    (r : ℕ)
    (hinj : ∀ v v', (∃ n ≤ r, ReachIn AdjV x n v) →
      (∃ n ≤ r, ReachIn AdjV x n v') → φ v = φ v' → v = v')
    (hclosure : ∀ a, (∃ n, n < r ∧ ReachIn AdjV x n a) →
      ∀ w, AdjW (φ a) w → ∃ b, AdjV a b ∧ φ b = w)
    (hagree : ∀ i j, (∃ n ≤ r, ReachIn AdjV x n i) →
      (∃ n ≤ r, ReachIn AdjV x n j) → M i j = N (φ i) (φ j))
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (M ^ k) x x = (N ^ k) (φ x) (φ x) := by
  refine pow_diag_eq_of_ball_embedding AdjV AdjW hsV hsW x φ hMs hNs r
    hinj ?_ hagree k hk
  rintro w ⟨n, hn, hw⟩
  obtain ⟨v, hvw, hv⟩ :=
    lift_reach_of_closure AdjV AdjW φ x r hclosure n hn w hw
  exact ⟨v, ⟨n, hn, hv⟩, hvw⟩

end ClosureLocality

end GeneralFieldTheory
