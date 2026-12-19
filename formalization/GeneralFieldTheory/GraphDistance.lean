import GeneralFieldTheory.BlockLocality

namespace GeneralFieldTheory

open Matrix

section GraphDistance

variable {V : Type*}

/-- `ReachIn Adj x n v`: there is a walk of length `n` from `x` to `v`. -/
def ReachIn (Adj : V → V → Prop) (x : V) : ℕ → V → Prop
  | 0, v => v = x
  | n + 1, v => ∃ u, ReachIn Adj x n u ∧ Adj u v

theorem reachIn_zero (Adj : V → V → Prop) (x v : V) :
    ReachIn Adj x 0 v ↔ v = x := Iff.rfl

theorem reachIn_succ (Adj : V → V → Prop) (x : V) (n : ℕ) (v : V) :
    ReachIn Adj x (n + 1) v ↔ ∃ u, ReachIn Adj x n u ∧ Adj u v := Iff.rfl

/-- Length of a shortest walk from `x` to `v`; `0` if there is none. -/
noncomputable def walkDist (Adj : V → V → Prop) (x v : V) : ℕ :=
  sInf {n | ReachIn Adj x n v}

theorem walkDist_self (Adj : V → V → Prop) (x : V) :
    walkDist Adj x x = 0 := by
  have h0 : (0 : ℕ) ∈ {n | ReachIn Adj x n x} := (reachIn_zero Adj x x).2 rfl
  unfold walkDist
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

theorem walkDist_le_succ (Adj : V → V → Prop)
    (hsymm : ∀ i j, Adj i j → Adj j i) (x i j : V) (hij : Adj i j) :
    walkDist Adj x j ≤ walkDist Adj x i + 1 := by
  by_cases hi : ∃ n, ReachIn Adj x n i
  · have hmem : ReachIn Adj x (walkDist Adj x i) i := Nat.sInf_mem hi
    have hj : (walkDist Adj x i + 1) ∈ {n | ReachIn Adj x n j} :=
      (reachIn_succ Adj x (walkDist Adj x i) j).2 ⟨i, hmem, hij⟩
    exact Nat.sInf_le hj
  · have hj : ¬ ∃ n, ReachIn Adj x n j := by
      rintro ⟨n, hn⟩
      exact hi ⟨n + 1, (reachIn_succ Adj x n i).2 ⟨j, hn, hsymm i j hij⟩⟩
    have hempty : {n | ReachIn Adj x n j} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hj ⟨n, h⟩
    have h0 : walkDist Adj x j = 0 := by
      unfold walkDist
      rw [hempty]
      exact Nat.sInf_empty
    omega

/-- The walk distance from `x` is 1-Lipschitz along edges of a symmetric relation. -/
theorem walkDist_lipschitz (Adj : V → V → Prop)
    (hsymm : ∀ i j, Adj i j → Adj j i) (x i j : V) (hij : Adj i j) :
    walkDist Adj x j ≤ walkDist Adj x i + 1 ∧
      walkDist Adj x i ≤ walkDist Adj x j + 1 :=
  ⟨walkDist_le_succ Adj hsymm x i j hij,
   walkDist_le_succ Adj hsymm x j i (hsymm i j hij)⟩

end GraphDistance

section BlockWalkDist

variable {V S : Type*} [Fintype V] [DecidableEq V]
variable [Fintype S] [DecidableEq S]

/--
Locality of diagonal blocks of block-connection powers with respect to the
walk distance of a symmetric adjacency relation.
-/
theorem blockConnection_pow_diag_eq_of_walkDist
    (Adj : V → V → Prop) (hsymm : ∀ i j, Adj i j → Adj j i) (x : V)
    (degree degree' : V → ℂ) (U W : V → V → Matrix S S ℂ)
    (hU : ∀ i j, i ≠ j → ¬ Adj i j → U i j = 0)
    (hW : ∀ i j, i ≠ j → ¬ Adj i j → W i j = 0)
    (r : ℕ)
    (hdeg : ∀ i, walkDist Adj x i ≤ r → degree i = degree' i)
    (hUW : ∀ i j, walkDist Adj x i ≤ r → walkDist Adj x j ≤ r →
      i ≠ j → U i j = W i j)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (blockConnection degree U ^ k) x x =
      (blockConnection degree' W ^ k) x x :=
  blockConnection_pow_diag_eq (walkDist Adj x) x (walkDist_self Adj x) Adj
    (walkDist_lipschitz Adj hsymm x) degree degree' U W hU hW r hdeg hUW k hk

end BlockWalkDist

end GeneralFieldTheory
