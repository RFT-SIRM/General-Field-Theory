import GeneralFieldTheory.GraphDistance
import GeneralFieldTheory.TransferLocality

namespace GeneralFieldTheory

open Matrix

section BallReach

variable {V : Type*}

open Classical in
/--
Walk distance from `x`, with every unreachable vertex placed at distance
`r + 1`, so that unreachable vertices are never inside the ball of radius `r`.
-/
noncomputable def ballDist (Adj : V → V → Prop) (x : V) (r : ℕ) (v : V) : ℕ :=
  if ∃ n, ReachIn Adj x n v then walkDist Adj x v else r + 1

theorem ballDist_le_iff (Adj : V → V → Prop) (x : V) (r : ℕ) (v : V) :
    ballDist Adj x r v ≤ r ↔ ∃ n ≤ r, ReachIn Adj x n v := by
  constructor
  · intro h
    by_cases hr : ∃ n, ReachIn Adj x n v
    · unfold ballDist at h
      rw [if_pos hr] at h
      exact ⟨walkDist Adj x v, h, Nat.sInf_mem hr⟩
    · unfold ballDist at h
      rw [if_neg hr] at h
      omega
  · rintro ⟨n, hn, hreach⟩
    have hr : ∃ n, ReachIn Adj x n v := ⟨n, hreach⟩
    have hmem : n ∈ {n | ReachIn Adj x n v} := hreach
    unfold ballDist
    rw [if_pos hr]
    exact le_trans (Nat.sInf_le hmem) hn

theorem ballDist_self (Adj : V → V → Prop) (x : V) (r : ℕ) :
    ballDist Adj x r x = 0 := by
  have h : ∃ n, ReachIn Adj x n x := ⟨0, (reachIn_zero Adj x x).2 rfl⟩
  unfold ballDist
  rw [if_pos h]
  exact walkDist_self Adj x

theorem ballDist_lipschitz (Adj : V → V → Prop)
    (hsymm : ∀ i j, Adj i j → Adj j i) (x : V) (r : ℕ) (i j : V)
    (hij : Adj i j) :
    ballDist Adj x r j ≤ ballDist Adj x r i + 1 ∧
      ballDist Adj x r i ≤ ballDist Adj x r j + 1 := by
  by_cases hri : ∃ n, ReachIn Adj x n i
  · obtain ⟨n, hn⟩ := hri
    have hri' : ∃ n, ReachIn Adj x n i := ⟨n, hn⟩
    have hrj : ∃ n, ReachIn Adj x n j :=
      ⟨n + 1, (reachIn_succ Adj x n j).2 ⟨i, hn, hij⟩⟩
    unfold ballDist
    rw [if_pos hri', if_pos hrj]
    exact walkDist_lipschitz Adj hsymm x i j hij
  · have hrj : ¬ ∃ n, ReachIn Adj x n j := by
      rintro ⟨n, hn⟩
      exact hri ⟨n + 1, (reachIn_succ Adj x n i).2 ⟨j, hn, hsymm i j hij⟩⟩
    unfold ballDist
    rw [if_neg hri, if_neg hrj]
    omega

/--
A walk that starts in `S` and ends outside `S` passes through the boundary
set `B` strictly before its end.
-/
theorem reachIn_stays_in (Adj : V → V → Prop) (S B : V → Prop)
    (hbd : ∀ u v, Adj u v → S u → ¬ S v → B u)
    (y : V) (hy : S y) :
    ∀ n v, ReachIn Adj y n v → ¬ S v →
      ∃ i < n, ∃ b, B b ∧ ReachIn Adj y i b := by
  intro n
  induction n with
  | zero =>
      intro v hv hnS
      exfalso
      apply hnS
      have h : v = y := (reachIn_zero Adj y v).1 hv
      rw [h]
      exact hy
  | succ n ih =>
      intro v hv hnS
      obtain ⟨u, hu, hadj⟩ := (reachIn_succ Adj y n v).1 hv
      by_cases hSu : S u
      · exact ⟨n, Nat.lt_succ_self n, u, hbd u v hadj hSu hnS, hu⟩
      · obtain ⟨i, hi, b, hb, hrb⟩ := ih u hu hSu
        exact ⟨i, by omega, b, hb, hrb⟩

/--
If no boundary vertex is within distance `r` of `y`, the ball of radius `r`
around `y` stays inside `S`.
-/
theorem inBall_subset_of_far (Adj : V → V → Prop) (S B : V → Prop)
    (hbd : ∀ u v, Adj u v → S u → ¬ S v → B u)
    (y : V) (hy : S y) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b, B b → ¬ ReachIn Adj y i b) :
    ∀ v, (∃ n ≤ r, ReachIn Adj y n v) → S v := by
  rintro v ⟨n, hn, hv⟩
  by_contra hnS
  obtain ⟨i, hi, b, hb, hrb⟩ := reachIn_stays_in Adj S B hbd y hy n v hv hnS
  exact hfar i (by omega) b hb hrb

end BallReach

section BallEmbedding

variable {V W R : Type*}
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Semiring R]

theorem movesAtMostOne_ballDist (Adj : V → V → Prop)
    (hsymm : ∀ i j, Adj i j → Adj j i) (x : V) (r : ℕ)
    {M : Matrix V V R} (hM : ∀ i j, M i j ≠ 0 → i = j ∨ Adj i j) :
    MovesAtMostOne (ballDist Adj x r) M := by
  intro i j hij
  rcases hM i j hij with h | h
  · rw [h]
    omega
  · exact ballDist_lipschitz Adj hsymm x r i j h

/--
Locality with an embedding of balls, phrased with reachability: matrices
supported on symmetric adjacency relations, an embedding `φ` matching the
radius-`r` balls around `x` and `φ x`, and agreement of the matrices on the
ball give equal diagonal entries of all powers `k ≤ 2 r + 1`.
-/
theorem pow_diag_eq_of_ball_embedding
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
    (hsurj : ∀ w, (∃ n ≤ r, ReachIn AdjW (φ x) n w) →
      ∃ v, (∃ n ≤ r, ReachIn AdjV x n v) ∧ φ v = w)
    (hagree : ∀ i j, (∃ n ≤ r, ReachIn AdjV x n i) →
      (∃ n ≤ r, ReachIn AdjV x n j) → M i j = N (φ i) (φ j))
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (M ^ k) x x = (N ^ k) (φ x) (φ x) := by
  refine pow_diag_eq_of_embedding (ballDist AdjV x r) (ballDist AdjW (φ x) r)
    φ x (ballDist_self AdjV x r) (ballDist_self AdjW (φ x) r)
    (movesAtMostOne_ballDist AdjV hsV x r hMs)
    (movesAtMostOne_ballDist AdjW hsW (φ x) r hNs) r ?_ ?_ ?_ k hk
  · intro v v' hv hv' h
    exact hinj v v' ((ballDist_le_iff AdjV x r v).1 hv)
      ((ballDist_le_iff AdjV x r v').1 hv') h
  · intro w hw
    obtain ⟨v, hv, hvw⟩ := hsurj w ((ballDist_le_iff AdjW (φ x) r w).1 hw)
    exact ⟨v, (ballDist_le_iff AdjV x r v).2 hv, hvw⟩
  · intro i j hi hj
    exact hagree i j ((ballDist_le_iff AdjV x r i).1 hi)
      ((ballDist_le_iff AdjV x r j).1 hj)

end BallEmbedding

end GeneralFieldTheory
