import GeneralFieldTheory.CopyB

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The inclusion of `SG(m)` into `SG(m+1)` as the third recursive copy. -/
def copyC (m : ℕ) (p : Pt m) : Pt (m + 1) :=
  ⟨shiftPoint (2 ^ m) 0 1 p.1, List.mem_toFinset.mpr
    ((mem_vertexOrder_succ_iff m _).2
      (Or.inr (Or.inr
        (List.mem_map.2 ⟨p.1, List.mem_toFinset.mp p.2, rfl⟩))))⟩

theorem copyC_injective (m : ℕ) : Function.Injective (copyC m) := by
  intro p q h
  have h' : shiftPoint (2 ^ m) 0 1 p.1 = shiftPoint (2 ^ m) 0 1 q.1 :=
    congrArg Subtype.val h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  simp only [shiftPoint] at h1 h2
  exact Subtype.ext (Prod.ext (by omega) (by omega))

theorem ptAdj_copyC_iff (m : ℕ) (p q : Pt m) :
    ptAdj (m + 1) (copyC m p) (copyC m q) ↔ ptAdj m p q := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  have hq : q.1 ∈ vertexOrder m := List.mem_toFinset.mp q.2
  have h := EdgeB_copyC hp hq
  unfold ptAdj
  have e : EdgeB (m + 1) (copyC m p).1.1 (copyC m p).1.2
      (copyC m q).1.1 (copyC m q).1.2 =
      EdgeB (m + 1) p.1.1 (p.1.2 + 2 ^ m) q.1.1 (q.1.2 + 2 ^ m) := by
    simp [copyC, shiftPoint]
  rw [e, h]

/--
Between distinct points of copy C that avoid the glue points `(0, 0)` and
`(2 ^ m, 0)`, the transport block at level `m + 1` equals the one at level
`m`, provided the axis assignment is invariant under the shift `2 * 3 ^ m`.
-/
theorem pointBlockTransport_copyC
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (hax : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (p q : Pt m) (hpq : p ≠ q)
    (hp0 : p.1 ≠ (0, 0)) (hpX : p.1 ≠ (2 ^ m, 0))
    (hq0 : q.1 ≠ (0, 0)) (hqX : q.1 ≠ (2 ^ m, 0)) :
    pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
        (copyC m p) (copyC m q) =
      pointBlockTransport m θ ax (levelOrientation m) p q := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  have hq : q.1 ∈ vertexOrder m := List.mem_toFinset.mp q.2
  have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  have hne' : (copyC m p).1 ≠ (copyC m q).1 := fun h =>
    hpq (copyC_injective m (Subtype.ext h))
  by_cases hE : ptAdj m p q
  · have hE' : ptAdj (m + 1) (copyC m p) (copyC m q) :=
      (ptAdj_copyC_iff m p q).2 hE
    rw [pointBlockTransport_edge_rep (m + 1) θ ax (levelOrientation (m + 1))
        (copyC m p) (copyC m q) hne' hE',
      pointBlockTransport_edge_rep m θ ax (levelOrientation m) p q hne hE]
    have hs : sortedPointEdge (copyC m p).1 (copyC m q).1 =
        shiftEdge (2 ^ m) 0 1 (sortedPointEdge p.1 q.1) :=
      sortedPointEdge_shift (2 ^ m) 0 1 p.1 q.1
    obtain ⟨h1, h2, h3⟩ := sortedPointEdge_props hp hq hne
    have hU : edgeUnitaryWithAxis (m + 1) θ ax
        (sortedPointEdge (copyC m p).1 (copyC m q).1) =
        edgeUnitaryWithAxis m θ ax (sortedPointEdge p.1 q.1) := by
      rw [hs]
      exact U_succ_C θ ax hax (sortedPointEdge p.1 q.1) h1 h2 h3
    have hO : levelOrientation (m + 1) (copyC m p).1 (copyC m q).1 ↔
        levelOrientation m p.1 q.1 :=
      (vIdx_succ_C_le_iff m ⟨p.1, hp, hp0, hpX⟩ ⟨q.1, hq, hq0, hqX⟩).symm
    by_cases horient : levelOrientation m p.1 q.1
    · rw [if_pos (hO.2 horient), if_pos horient, hU]
    · rw [if_neg (fun h => horient (hO.1 h)), if_neg horient, hU]
  · have hE' : ¬ ptAdj (m + 1) (copyC m p) (copyC m q) := fun h =>
      hE ((ptAdj_copyC_iff m p q).1 h)
    have hpq' : copyC m p ≠ copyC m q := fun h => hpq (copyC_injective m h)
    rw [pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
        (levelOrientation (m + 1)) _ _ hpq' hE',
      pointBlockTransport_eq_zero_of_not_adj m θ ax (levelOrientation m)
        p q hpq hE]

/-- Degrees agree on copy C away from its two glue points. -/
theorem pointBlockDegree_copyC
    (m : ℕ) (p : Pt m) (hp0 : p.1 ≠ (0, 0)) (hpX : p.1 ≠ (2 ^ m, 0)) :
    pointBlockDegree (m + 1) (copyC m p) = pointBlockDegree m p := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  unfold pointBlockDegree
  change ((pdeg (m + 1) (shiftPoint (2 ^ m) 0 1 p.1) : ℕ) : ℂ) =
    ((pdeg m p.1 : ℕ) : ℂ)
  rw [pdeg_succ_C_local m hp hp0 hpX]

/-- An edge leaving copy C starts at one of its two glue points. -/
theorem ptAdj_boundary_copyC (m : ℕ) (u v : Pt (m + 1))
    (h : ptAdj (m + 1) u v)
    (hu : ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 p = u.1)
    (hv : ¬ ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 p = v.1) :
    u.1 = (0, 2 ^ m) ∨ u.1 = (2 ^ m, 2 ^ m) := by
  obtain ⟨pu, hpu, hpue⟩ := hu
  have hsum := vertexOrder_sum_le m pu hpu
  have e1 := congrArg Prod.fst hpue
  have e2 := congrArg Prod.snd hpue
  simp only [shiftPoint] at e1 e2
  have h' : EdgeB (m + 1) u.1.1 u.1.2 v.1.1 v.1.2 = true := h
  rcases (EdgeB_succ_DABC m u.1 v.1).1 h' with hA | hB | hC
  · unfold DA at hA
    obtain ⟨h1, h2, h3, h4, h5⟩ := hA
    have huA : u.1.1 + u.1.2 ≤ 2 ^ m :=
      vertexOrder_sum_le m u.1
        ((mem_vertexOrder_iff m u.1).2 (EdgeB_mem m _ _ _ _ h5).1)
    left
    exact Prod.ext (by change u.1.1 = 0; omega)
      (by change u.1.2 = 2 ^ m; omega)
  · unfold DB at hB
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB
    right
    exact Prod.ext (by change u.1.1 = 2 ^ m; omega)
      (by change u.1.2 = 2 ^ m; omega)
  · unfold DC at hC
    obtain ⟨h1, h2, h3, h4, h5⟩ := hC
    exfalso
    apply hv
    refine ⟨(v.1.1, v.1.2 - 2 ^ m), ?_, ?_⟩
    · exact (mem_vertexOrder_iff m _).2 (EdgeB_mem m _ _ _ _ h5).2
    · apply Prod.ext <;> (simp only [shiftPoint] <;> omega)

/--
Walks of length at most `r` from the image of `x` stay inside copy C and lift
to walks in `SG(m)`, provided neither glue point of copy C is within `r`
steps of `x` there.
-/
theorem lift_reach_copyC (m : ℕ) (x : Pt m) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b : Pt m,
      (b.1 = (0, 0) ∨ b.1 = (2 ^ m, 0)) → ¬ ReachIn (ptAdj m) x i b) :
    ∀ n ≤ r, ∀ w : Pt (m + 1),
      ReachIn (ptAdj (m + 1)) (copyC m x) n w →
        ∃ v : Pt m, copyC m v = w ∧ ReachIn (ptAdj m) x n v := by
  intro n
  induction n with
  | zero =>
      intro _ w hw
      refine ⟨x, ?_, (reachIn_zero (ptAdj m) x x).2 rfl⟩
      exact ((reachIn_zero (ptAdj (m + 1)) (copyC m x) w).1 hw).symm
  | succ n ih =>
      intro hn w hw
      obtain ⟨u, hu, hadj⟩ :=
        (reachIn_succ (ptAdj (m + 1)) (copyC m x) n w).1 hw
      obtain ⟨vu, hvu, hreach⟩ := ih (by omega) u hu
      subst hvu
      have hwS : ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 0 1 p = w.1 := by
        by_contra hwS
        have hB := ptAdj_boundary_copyC m (copyC m vu) w hadj
          ⟨vu.1, List.mem_toFinset.mp vu.2, rfl⟩ hwS
        have hdisj : vu.1 = (0, 0) ∨ vu.1 = (2 ^ m, 0) := by
          rcases hB with hB | hB
          · have e1 : vu.1.1 + 0 * 2 ^ m = 0 := congrArg Prod.fst hB
            have e2 : vu.1.2 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hB
            left
            exact Prod.ext (by change vu.1.1 = 0; omega)
              (by change vu.1.2 = 0; omega)
          · have e1 : vu.1.1 + 0 * 2 ^ m = 2 ^ m := congrArg Prod.fst hB
            have e2 : vu.1.2 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.snd hB
            right
            exact Prod.ext (by change vu.1.1 = 2 ^ m; omega)
              (by change vu.1.2 = 0; omega)
        exact hfar n (by omega) vu hdisj hreach
      obtain ⟨wp, hwp, hwpe⟩ := hwS
      obtain ⟨wv, hwv⟩ : ∃ wv : Pt m, copyC m wv = w :=
        ⟨⟨wp, List.mem_toFinset.mpr hwp⟩, Subtype.ext hwpe⟩
      refine ⟨wv, hwv,
        (reachIn_succ (ptAdj m) x n wv).2 ⟨vu, hreach, ?_⟩⟩
      rw [← ptAdj_copyC_iff, hwv]
      exact hadj

/-- Locality for copy C (analogue of `blockConnection_pow_diag_copyB`). -/
theorem blockConnection_pow_diag_copyC
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (hax : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (x : Pt m) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b : Pt m,
      (b.1 = (0, 0) ∨ b.1 = (2 ^ m, 0)) → ¬ ReachIn (ptAdj m) x i b)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (blockConnection (pointBlockDegree m)
        (pointBlockTransport m θ ax (levelOrientation m)) ^ k) x x =
      (blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))) ^ k)
          (copyC m x) (copyC m x) := by
  refine pow_diag_eq_of_ball_embedding (ptAdj m) (ptAdj (m + 1))
    (fun _ _ h => ptAdj_symm h) (fun _ _ h => ptAdj_symm h) x (copyC m)
    (fun i j h => blockConnection_support_ptAdj m θ ax (levelOrientation m)
      i j h)
    (fun i j h => blockConnection_support_ptAdj (m + 1) θ ax
      (levelOrientation (m + 1)) i j h) r ?_ ?_ ?_ k hk
  · intro v v' _ _ h
    exact copyC_injective m h
  · rintro w ⟨n, hn, hw⟩
    obtain ⟨v, hvw, hreach⟩ := lift_reach_copyC m x r hfar n hn w hw
    exact ⟨v, ⟨n, hn, hreach⟩, hvw⟩
  · rintro i j ⟨ni, hni, hi⟩ ⟨nj, hnj, hj⟩
    have hi0 : i.1 ≠ (0, 0) := fun h => hfar ni hni i (Or.inl h) hi
    have hiX : i.1 ≠ (2 ^ m, 0) := fun h => hfar ni hni i (Or.inr h) hi
    have hj0 : j.1 ≠ (0, 0) := fun h => hfar nj hnj j (Or.inl h) hj
    have hjX : j.1 ≠ (2 ^ m, 0) := fun h => hfar nj hnj j (Or.inr h) hj
    by_cases hij : i = j
    · subst hij
      simp [blockConnection, pointBlockDegree_copyC m i hi0 hiX]
    · have hne : copyC m i ≠ copyC m j := fun h => hij (copyC_injective m h)
      simp [blockConnection, hij, hne,
        pointBlockTransport_copyC m θ ax hax i j hij hi0 hiX hj0 hjX]

/-- Local defects at far vertices of copy C agree at levels `m` and `m+1`. -/
theorem localDefect_copyC
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) (x : Pt m) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b : Pt m,
      (b.1 = (0, 0) ∨ b.1 = (2 ^ m, 0)) → ¬ ReachIn (ptAdj m) x i b)
    (hk : k ≤ 2 * r + 1) :
    localDefect (m + 1) θ k (copyC m x) = localDefect m θ k x := by
  have hax : ∀ j, faceAxis (2 * 3 ^ m + j) = faceAxis j := by
    intro j
    have h1 := faceAxis_shift_by_three_pow m (3 ^ m + j) hm
    have h2 := faceAxis_shift_by_three_pow m j hm
    have e : 2 * 3 ^ m + j = 3 ^ m + (3 ^ m + j) := by ring
    rw [e, h1, h2]
  unfold localDefect
  rw [← blockConnection_pow_diag_copyC m θ faceAxis hax x r hfar k hk,
    ← blockConnection_pow_diag_copyC m θ (fun _ => 2) (fun _ => rfl)
      x r hfar k hk]

end GeneralFieldTheory
