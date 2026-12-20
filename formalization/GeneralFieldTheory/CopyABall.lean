import GeneralFieldTheory.CopyA

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- An edge leaving copy A starts at one of the two glue points. -/
theorem ptAdj_boundary_copyA (m : ℕ) (u v : Pt (m + 1))
    (h : ptAdj (m + 1) u v)
    (hu : u.1 ∈ vertexOrder m) (hv : v.1 ∉ vertexOrder m) :
    u.1 = (2 ^ m, 0) ∨ u.1 = (0, 2 ^ m) := by
  have hsum := vertexOrder_sum_le m u.1 hu
  have h' : EdgeB (m + 1) u.1.1 u.1.2 v.1.1 v.1.2 = true := h
  rcases (EdgeB_succ_DABC m u.1 v.1).1 h' with hA | hB | hC
  · exfalso
    apply hv
    unfold DA at hA
    exact (mem_vertexOrder_iff m v.1).2 (EdgeB_mem m _ _ _ _ hA.2.2.2.2).2
  · unfold DB at hB
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB
    left
    exact Prod.ext (by change u.1.1 = 2 ^ m; omega)
      (by change u.1.2 = 0; omega)
  · unfold DC at hC
    obtain ⟨h1, h2, h3, h4, h5⟩ := hC
    right
    exact Prod.ext (by change u.1.1 = 0; omega)
      (by change u.1.2 = 2 ^ m; omega)

/--
Walks of length at most `r` from the image of `x` stay inside copy A and lift
to walks in `SG(m)`, provided no glue point is within `r` steps of `x` there.
-/
theorem lift_reach_copyA (m : ℕ) (x : Pt m) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b : Pt m,
      (b.1 = (2 ^ m, 0) ∨ b.1 = (0, 2 ^ m)) →
        ¬ ReachIn (ptAdj m) x i b) :
    ∀ n ≤ r, ∀ w : Pt (m + 1),
      ReachIn (ptAdj (m + 1)) (copyA m x) n w →
        ∃ v : Pt m, copyA m v = w ∧ ReachIn (ptAdj m) x n v := by
  intro n
  induction n with
  | zero =>
      intro _ w hw
      refine ⟨x, ?_, (reachIn_zero (ptAdj m) x x).2 rfl⟩
      exact ((reachIn_zero (ptAdj (m + 1)) (copyA m x) w).1 hw).symm
  | succ n ih =>
      intro hn w hw
      obtain ⟨u, hu, hadj⟩ :=
        (reachIn_succ (ptAdj (m + 1)) (copyA m x) n w).1 hw
      obtain ⟨vu, hvu, hreach⟩ := ih (by omega) u hu
      subst hvu
      have hwS : w.1 ∈ vertexOrder m := by
        by_contra hwS
        have hB := ptAdj_boundary_copyA m (copyA m vu) w hadj
          (List.mem_toFinset.mp vu.2) hwS
        exact hfar n (by omega) vu hB hreach
      obtain ⟨wv, hwv⟩ : ∃ wv : Pt m, copyA m wv = w :=
        ⟨⟨w.1, List.mem_toFinset.mpr hwS⟩, Subtype.ext rfl⟩
      refine ⟨wv, hwv,
        (reachIn_succ (ptAdj m) x n wv).2 ⟨vu, hreach, ?_⟩⟩
      rw [← ptAdj_copyA_iff, hwv]
      exact hadj

/--
Locality for copy A: if no glue point is within `r` steps of `x` in `SG(m)`,
the diagonal block at `x` of the `k`-th power of the block connection agrees
with the diagonal block at the image of `x` in `SG(m+1)`, for `k ≤ 2r+1`.
-/
theorem blockConnection_pow_diag_copyA
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (x : Pt m) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b : Pt m,
      (b.1 = (2 ^ m, 0) ∨ b.1 = (0, 2 ^ m)) →
        ¬ ReachIn (ptAdj m) x i b)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (blockConnection (pointBlockDegree m)
        (pointBlockTransport m θ ax (levelOrientation m)) ^ k) x x =
      (blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))) ^ k)
          (copyA m x) (copyA m x) := by
  refine pow_diag_eq_of_ball_embedding (ptAdj m) (ptAdj (m + 1))
    (fun _ _ h => ptAdj_symm h) (fun _ _ h => ptAdj_symm h) x (copyA m)
    (fun i j h => blockConnection_support_ptAdj m θ ax (levelOrientation m)
      i j h)
    (fun i j h => blockConnection_support_ptAdj (m + 1) θ ax
      (levelOrientation (m + 1)) i j h) r ?_ ?_ ?_ k hk
  · intro v v' _ _ h
    exact copyA_injective m h
  · rintro w ⟨n, hn, hw⟩
    obtain ⟨v, hvw, hreach⟩ := lift_reach_copyA m x r hfar n hn w hw
    exact ⟨v, ⟨n, hn, hreach⟩, hvw⟩
  · rintro i j ⟨ni, hni, hi⟩ ⟨nj, hnj, hj⟩
    by_cases hij : i = j
    · subst hij
      have hX : i.1 ≠ (2 ^ m, 0) := fun h => hfar ni hni i (Or.inl h) hi
      have hY : i.1 ≠ (0, 2 ^ m) := fun h => hfar ni hni i (Or.inr h) hi
      simp [blockConnection, pointBlockDegree_copyA m i hX hY]
    · have hne : copyA m i ≠ copyA m j := fun h => hij (copyA_injective m h)
      simp [blockConnection, hij, hne,
        pointBlockTransport_copyA m θ ax i j hij]

/-- Local defects at far vertices of copy A are the same at levels `m` and `m+1`. -/
theorem localDefect_copyA
    (m : ℕ) (θ : ℝ) (k : ℕ) (x : Pt m) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b : Pt m,
      (b.1 = (2 ^ m, 0) ∨ b.1 = (0, 2 ^ m)) →
        ¬ ReachIn (ptAdj m) x i b)
    (hk : k ≤ 2 * r + 1) :
    localDefect (m + 1) θ k (copyA m x) = localDefect m θ k x := by
  unfold localDefect
  rw [← blockConnection_pow_diag_copyA m θ faceAxis x r hfar k hk,
    ← blockConnection_pow_diag_copyA m θ (fun _ => 2) x r hfar k hk]

end GeneralFieldTheory
