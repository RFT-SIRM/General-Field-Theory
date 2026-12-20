import GeneralFieldTheory.CopyABall

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- Sorting an edge commutes with shifting both endpoints. -/
theorem sortedPointEdge_shift (s dx dy : ℕ) (p q : Point) :
    sortedPointEdge (shiftPoint s dx dy p) (shiftPoint s dx dy q) =
      shiftEdge s dx dy (sortedPointEdge p q) := by
  unfold sortedPointEdge
  by_cases h : p ≤ q
  · have h' : shiftPoint s dx dy p ≤ shiftPoint s dx dy q := by
      rw [Prod.le_def] at h ⊢
      simp only [shiftPoint]
      omega
    rw [if_pos h', if_pos h]
    rfl
  · have h' : ¬ shiftPoint s dx dy p ≤ shiftPoint s dx dy q := by
      rw [Prod.le_def] at h ⊢
      simp only [shiftPoint]
      omega
    rw [if_neg h', if_neg h]
    rfl

/-- The endpoints of a sorted edge of distinct points are those points. -/
theorem sortedPointEdge_props {m : ℕ} {a b : Point}
    (ha : a ∈ vertexOrder m) (hb : b ∈ vertexOrder m) (hab : a ≠ b) :
    (sortedPointEdge a b).1 ∈ vertexOrder m ∧
      (sortedPointEdge a b).2 ∈ vertexOrder m ∧
      (sortedPointEdge a b).1 ≠ (sortedPointEdge a b).2 := by
  unfold sortedPointEdge
  by_cases h : a ≤ b
  · rw [if_pos h]
    exact ⟨ha, hb, hab⟩
  · rw [if_neg h]
    exact ⟨hb, ha, Ne.symm hab⟩

/-- The inclusion of `SG(m)` into `SG(m+1)` as the second recursive copy. -/
def copyB (m : ℕ) (p : Pt m) : Pt (m + 1) :=
  ⟨shiftPoint (2 ^ m) 1 0 p.1, List.mem_toFinset.mpr
    ((mem_vertexOrder_succ_iff m _).2
      (Or.inr (Or.inl
        (List.mem_map.2 ⟨p.1, List.mem_toFinset.mp p.2, rfl⟩))))⟩

theorem copyB_injective (m : ℕ) : Function.Injective (copyB m) := by
  intro p q h
  have h' : shiftPoint (2 ^ m) 1 0 p.1 = shiftPoint (2 ^ m) 1 0 q.1 :=
    congrArg Subtype.val h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  simp only [shiftPoint] at h1 h2
  exact Subtype.ext (Prod.ext (by omega) (by omega))

theorem ptAdj_copyB_iff (m : ℕ) (p q : Pt m) :
    ptAdj (m + 1) (copyB m p) (copyB m q) ↔ ptAdj m p q := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  have hq : q.1 ∈ vertexOrder m := List.mem_toFinset.mp q.2
  have h := EdgeB_copyB hp hq
  unfold ptAdj
  have e : EdgeB (m + 1) (copyB m p).1.1 (copyB m p).1.2
      (copyB m q).1.1 (copyB m q).1.2 =
      EdgeB (m + 1) (p.1.1 + 2 ^ m) p.1.2 (q.1.1 + 2 ^ m) q.1.2 := by
    simp [copyB, shiftPoint]
  rw [e, h]

/--
Between distinct points of copy B that are not the glue point `(0, 0)`, the
transport block at level `m + 1` equals the one at level `m`, provided the
axis assignment is invariant under the index shift `3 ^ m`.
-/
theorem pointBlockTransport_copyB
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (hax : ∀ k, ax (3 ^ m + k) = ax k)
    (p q : Pt m) (hpq : p ≠ q)
    (hp0 : p.1 ≠ (0, 0)) (hq0 : q.1 ≠ (0, 0)) :
    pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
        (copyB m p) (copyB m q) =
      pointBlockTransport m θ ax (levelOrientation m) p q := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  have hq : q.1 ∈ vertexOrder m := List.mem_toFinset.mp q.2
  have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  have hne' : (copyB m p).1 ≠ (copyB m q).1 := fun h =>
    hpq (copyB_injective m (Subtype.ext h))
  by_cases hE : ptAdj m p q
  · have hE' : ptAdj (m + 1) (copyB m p) (copyB m q) :=
      (ptAdj_copyB_iff m p q).2 hE
    rw [pointBlockTransport_edge_rep (m + 1) θ ax (levelOrientation (m + 1))
        (copyB m p) (copyB m q) hne' hE',
      pointBlockTransport_edge_rep m θ ax (levelOrientation m) p q hne hE]
    have hs : sortedPointEdge (copyB m p).1 (copyB m q).1 =
        shiftEdge (2 ^ m) 1 0 (sortedPointEdge p.1 q.1) :=
      sortedPointEdge_shift (2 ^ m) 1 0 p.1 q.1
    obtain ⟨h1, h2, h3⟩ := sortedPointEdge_props hp hq hne
    have hU : edgeUnitaryWithAxis (m + 1) θ ax
        (sortedPointEdge (copyB m p).1 (copyB m q).1) =
        edgeUnitaryWithAxis m θ ax (sortedPointEdge p.1 q.1) := by
      rw [hs]
      exact U_succ_B θ ax hax (sortedPointEdge p.1 q.1) h1 h2 h3
    have hO : levelOrientation (m + 1) (copyB m p).1 (copyB m q).1 ↔
        levelOrientation m p.1 q.1 :=
      (vIdx_succ_B_le_iff m ⟨p.1, hp, hp0⟩ ⟨q.1, hq, hq0⟩).symm
    by_cases horient : levelOrientation m p.1 q.1
    · rw [if_pos (hO.2 horient), if_pos horient, hU]
    · rw [if_neg (fun h => horient (hO.1 h)), if_neg horient, hU]
  · have hE' : ¬ ptAdj (m + 1) (copyB m p) (copyB m q) := fun h =>
      hE ((ptAdj_copyB_iff m p q).1 h)
    have hpq' : copyB m p ≠ copyB m q := fun h => hpq (copyB_injective m h)
    rw [pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
        (levelOrientation (m + 1)) _ _ hpq' hE',
      pointBlockTransport_eq_zero_of_not_adj m θ ax (levelOrientation m)
        p q hpq hE]

/-- Degrees agree on copy B away from its two glue points. -/
theorem pointBlockDegree_copyB
    (m : ℕ) (p : Pt m) (hp0 : p.1 ≠ (0, 0)) (hpY : p.1 ≠ (0, 2 ^ m)) :
    pointBlockDegree (m + 1) (copyB m p) = pointBlockDegree m p := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  unfold pointBlockDegree
  change ((pdeg (m + 1) (shiftPoint (2 ^ m) 1 0 p.1) : ℕ) : ℂ) =
    ((pdeg m p.1 : ℕ) : ℂ)
  rw [pdeg_succ_B_local m hp hp0 hpY]

/-- An edge leaving copy B starts at one of its two glue points. -/
theorem ptAdj_boundary_copyB (m : ℕ) (u v : Pt (m + 1))
    (h : ptAdj (m + 1) u v)
    (hu : ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 p = u.1)
    (hv : ¬ ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 p = v.1) :
    u.1 = (2 ^ m, 0) ∨ u.1 = (2 ^ m, 2 ^ m) := by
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
    exact Prod.ext (by change u.1.1 = 2 ^ m; omega)
      (by change u.1.2 = 0; omega)
  · unfold DB at hB
    obtain ⟨h1, h2, h3, h4, h5⟩ := hB
    exfalso
    apply hv
    refine ⟨(v.1.1 - 2 ^ m, v.1.2), ?_, ?_⟩
    · exact (mem_vertexOrder_iff m _).2 (EdgeB_mem m _ _ _ _ h5).2
    · apply Prod.ext <;> (simp only [shiftPoint] <;> omega)
  · unfold DC at hC
    obtain ⟨h1, h2, h3, h4, h5⟩ := hC
    right
    exact Prod.ext (by change u.1.1 = 2 ^ m; omega)
      (by change u.1.2 = 2 ^ m; omega)

/--
Walks of length at most `r` from the image of `x` stay inside copy B and lift
to walks in `SG(m)`, provided neither glue point of copy B is within `r`
steps of `x` there.
-/
theorem lift_reach_copyB (m : ℕ) (x : Pt m) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b : Pt m,
      (b.1 = (0, 0) ∨ b.1 = (0, 2 ^ m)) → ¬ ReachIn (ptAdj m) x i b) :
    ∀ n ≤ r, ∀ w : Pt (m + 1),
      ReachIn (ptAdj (m + 1)) (copyB m x) n w →
        ∃ v : Pt m, copyB m v = w ∧ ReachIn (ptAdj m) x n v := by
  intro n
  induction n with
  | zero =>
      intro _ w hw
      refine ⟨x, ?_, (reachIn_zero (ptAdj m) x x).2 rfl⟩
      exact ((reachIn_zero (ptAdj (m + 1)) (copyB m x) w).1 hw).symm
  | succ n ih =>
      intro hn w hw
      obtain ⟨u, hu, hadj⟩ :=
        (reachIn_succ (ptAdj (m + 1)) (copyB m x) n w).1 hw
      obtain ⟨vu, hvu, hreach⟩ := ih (by omega) u hu
      subst hvu
      have hwS : ∃ p ∈ vertexOrder m, shiftPoint (2 ^ m) 1 0 p = w.1 := by
        by_contra hwS
        have hB := ptAdj_boundary_copyB m (copyB m vu) w hadj
          ⟨vu.1, List.mem_toFinset.mp vu.2, rfl⟩ hwS
        have hdisj : vu.1 = (0, 0) ∨ vu.1 = (0, 2 ^ m) := by
          rcases hB with hB | hB
          · have e1 : vu.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hB
            have e2 : vu.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd hB
            left
            exact Prod.ext (by change vu.1.1 = 0; omega)
              (by change vu.1.2 = 0; omega)
          · have e1 : vu.1.1 + 1 * 2 ^ m = 2 ^ m := congrArg Prod.fst hB
            have e2 : vu.1.2 + 0 * 2 ^ m = 2 ^ m := congrArg Prod.snd hB
            right
            exact Prod.ext (by change vu.1.1 = 0; omega)
              (by change vu.1.2 = 2 ^ m; omega)
        exact hfar n (by omega) vu hdisj hreach
      obtain ⟨wp, hwp, hwpe⟩ := hwS
      obtain ⟨wv, hwv⟩ : ∃ wv : Pt m, copyB m wv = w :=
        ⟨⟨wp, List.mem_toFinset.mpr hwp⟩, Subtype.ext hwpe⟩
      refine ⟨wv, hwv,
        (reachIn_succ (ptAdj m) x n wv).2 ⟨vu, hreach, ?_⟩⟩
      rw [← ptAdj_copyB_iff, hwv]
      exact hadj

/-- Locality for copy B (analogue of `blockConnection_pow_diag_copyA`). -/
theorem blockConnection_pow_diag_copyB
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (hax : ∀ k, ax (3 ^ m + k) = ax k)
    (x : Pt m) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b : Pt m,
      (b.1 = (0, 0) ∨ b.1 = (0, 2 ^ m)) → ¬ ReachIn (ptAdj m) x i b)
    (k : ℕ) (hk : k ≤ 2 * r + 1) :
    (blockConnection (pointBlockDegree m)
        (pointBlockTransport m θ ax (levelOrientation m)) ^ k) x x =
      (blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))) ^ k)
          (copyB m x) (copyB m x) := by
  refine pow_diag_eq_of_ball_embedding (ptAdj m) (ptAdj (m + 1))
    (fun _ _ h => ptAdj_symm h) (fun _ _ h => ptAdj_symm h) x (copyB m)
    (fun i j h => blockConnection_support_ptAdj m θ ax (levelOrientation m)
      i j h)
    (fun i j h => blockConnection_support_ptAdj (m + 1) θ ax
      (levelOrientation (m + 1)) i j h) r ?_ ?_ ?_ k hk
  · intro v v' _ _ h
    exact copyB_injective m h
  · rintro w ⟨n, hn, hw⟩
    obtain ⟨v, hvw, hreach⟩ := lift_reach_copyB m x r hfar n hn w hw
    exact ⟨v, ⟨n, hn, hreach⟩, hvw⟩
  · rintro i j ⟨ni, hni, hi⟩ ⟨nj, hnj, hj⟩
    have hi0 : i.1 ≠ (0, 0) := fun h => hfar ni hni i (Or.inl h) hi
    have hiY : i.1 ≠ (0, 2 ^ m) := fun h => hfar ni hni i (Or.inr h) hi
    have hj0 : j.1 ≠ (0, 0) := fun h => hfar nj hnj j (Or.inl h) hj
    by_cases hij : i = j
    · subst hij
      simp [blockConnection, pointBlockDegree_copyB m i hi0 hiY]
    · have hne : copyB m i ≠ copyB m j := fun h => hij (copyB_injective m h)
      simp [blockConnection, hij, hne,
        pointBlockTransport_copyB m θ ax hax i j hij hi0 hj0]

/-- Local defects at far vertices of copy B agree at levels `m` and `m+1`. -/
theorem localDefect_copyB
    (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k : ℕ) (x : Pt m) (r : ℕ)
    (hfar : ∀ i ≤ r, ∀ b : Pt m,
      (b.1 = (0, 0) ∨ b.1 = (0, 2 ^ m)) → ¬ ReachIn (ptAdj m) x i b)
    (hk : k ≤ 2 * r + 1) :
    localDefect (m + 1) θ k (copyB m x) = localDefect m θ k x := by
  unfold localDefect
  rw [← blockConnection_pow_diag_copyB m θ faceAxis
      (fun j => faceAxis_shift_by_three_pow m j hm) x r hfar k hk,
    ← blockConnection_pow_diag_copyB m θ (fun _ => 2) (fun _ => rfl)
      x r hfar k hk]

end GeneralFieldTheory
