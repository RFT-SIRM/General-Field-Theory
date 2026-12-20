import GeneralFieldTheory.CornerDistance

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

section ReachLemmas

variable {V W : Type*}

theorem reachIn_add (Adj : V → V → Prop) {x u v : V} {a b : ℕ} :
    ReachIn Adj x a u → ReachIn Adj u b v → ReachIn Adj x (a + b) v := by
  induction b generalizing v with
  | zero =>
      intro h1 h2
      have h : v = u := (reachIn_zero Adj u v).1 h2
      rw [h]
      exact h1
  | succ b ih =>
      intro h1 h2
      obtain ⟨w, hw, hadj⟩ := (reachIn_succ Adj u b v).1 h2
      exact (reachIn_succ Adj x (a + b) v).2 ⟨w, ih h1 hw, hadj⟩

theorem reachIn_symm (Adj : V → V → Prop) (hs : ∀ i j, Adj i j → Adj j i) :
    ∀ n {x v : V}, ReachIn Adj x n v → ReachIn Adj v n x := by
  intro n
  induction n with
  | zero =>
      intro x v h
      exact (reachIn_zero Adj v x).2 ((reachIn_zero Adj x v).1 h).symm
  | succ n ih =>
      intro x v h
      obtain ⟨u, hu, hadj⟩ := (reachIn_succ Adj x n v).1 h
      have h1 : ReachIn Adj v 1 u :=
        (reachIn_succ Adj v 0 u).2
          ⟨v, (reachIn_zero Adj v v).2 rfl, hs u v hadj⟩
      have h2 : ReachIn Adj u n x := ih hu
      have h3 := reachIn_add Adj h1 h2
      rw [Nat.add_comm] at h3
      exact h3

theorem reachIn_map {AdjV : V → V → Prop} {AdjW : W → W → Prop} (φ : V → W)
    (hφ : ∀ a b, AdjV a b → AdjW (φ a) (φ b)) :
    ∀ n {x v : V}, ReachIn AdjV x n v → ReachIn AdjW (φ x) n (φ v) := by
  intro n
  induction n with
  | zero =>
      intro x v h
      have hv : v = x := (reachIn_zero AdjV x v).1 h
      rw [hv]
      exact (reachIn_zero AdjW (φ x) (φ x)).2 rfl
  | succ n ih =>
      intro x v h
      obtain ⟨u, hu, hadj⟩ := (reachIn_succ AdjV x n v).1 h
      exact (reachIn_succ AdjW (φ x) n (φ v)).2 ⟨φ u, ih hu, hφ u v hadj⟩

end ReachLemmas

/-! ### The three corners belong to every level -/

theorem origin_mem_vertexOrder (m : ℕ) : ((0, 0) : Point) ∈ vertexOrder m := by
  induction m with
  | zero => exact (mem_vertexOrder_iff 0 _).2 (by simp [InSG])
  | succ m ih =>
      exact List.mem_toFinset.mp (V_subset_succ m (List.mem_toFinset.mpr ih))

theorem xcorner_mem_vertexOrder (m : ℕ) :
    ((2 ^ m, 0) : Point) ∈ vertexOrder m := by
  induction m with
  | zero => exact (mem_vertexOrder_iff 0 _).2 (by simp [InSG])
  | succ m ih =>
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have h : shiftPoint (2 ^ m) 1 0 ((2 ^ m, 0) : Point) =
          ((2 ^ (m + 1), 0) : Point) := by
        apply Prod.ext
        · change 2 ^ m + 1 * 2 ^ m = 2 ^ (m + 1)
          omega
        · change 0 + 0 * 2 ^ m = 0
          omega
      rw [← h]
      exact (mem_vertexOrder_succ_iff m _).2
        (Or.inr (Or.inl (List.mem_map.2 ⟨_, ih, rfl⟩)))

theorem ycorner_mem_vertexOrder (m : ℕ) :
    ((0, 2 ^ m) : Point) ∈ vertexOrder m := by
  induction m with
  | zero => exact (mem_vertexOrder_iff 0 _).2 (by simp [InSG])
  | succ m ih =>
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have h : shiftPoint (2 ^ m) 0 1 ((0, 2 ^ m) : Point) =
          ((0, 2 ^ (m + 1)) : Point) := by
        apply Prod.ext
        · change 0 + 0 * 2 ^ m = 0
          omega
        · change 2 ^ m + 1 * 2 ^ m = 2 ^ (m + 1)
          omega
      rw [← h]
      exact (mem_vertexOrder_succ_iff m _).2
        (Or.inr (Or.inr (List.mem_map.2 ⟨_, ih, rfl⟩)))

/-! ### Neighbourhoods of a corner -/

/-- Vertices of `SG(m)` within `r` steps of a vertex with coordinates `c`. -/
noncomputable def nearCorner (m r : ℕ) (c : Point) : Finset (Pt m) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ i ≤ r, ∃ b : Pt m, b.1 = c ∧ ReachIn (ptAdj m) x i b

theorem mem_nearCorner {m r : ℕ} {c : Point} {x : Pt m} :
    x ∈ nearCorner m r c ↔
      ∃ i ≤ r, ∃ b : Pt m, b.1 = c ∧ ReachIn (ptAdj m) x i b := by
  classical
  unfold nearCorner
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem compl_farFinset_eq (m r : ℕ) :
    (farFinset m r)ᶜ =
      nearCorner m r (0, 0) ∪ nearCorner m r (2 ^ m, 0) ∪
        nearCorner m r (0, 2 ^ m) := by
  ext x
  rw [Finset.mem_compl, mem_farFinset, Finset.mem_union, Finset.mem_union,
    mem_nearCorner, mem_nearCorner, mem_nearCorner]
  constructor
  · intro h
    by_contra hc
    apply h
    intro i hi b hb hreach
    apply hc
    rcases hb with hb | hb | hb
    · exact Or.inl (Or.inl ⟨i, hi, b, hb, hreach⟩)
    · exact Or.inl (Or.inr ⟨i, hi, b, hb, hreach⟩)
    · exact Or.inr ⟨i, hi, b, hb, hreach⟩
  · rintro ((⟨i, hi, b, hb, hreach⟩ | ⟨i, hi, b, hb, hreach⟩) |
      ⟨i, hi, b, hb, hreach⟩) hfar
    · exact hfar i hi b (Or.inl hb) hreach
    · exact hfar i hi b (Or.inr (Or.inl hb)) hreach
    · exact hfar i hi b (Or.inr (Or.inr hb)) hreach

/-- Neighbourhoods of corners that are far apart are disjoint. -/
theorem disjoint_nearCorner (m r : ℕ) (hr : 2 * r < 2 ^ m) (c c' : Point)
    (h : c.1 + 2 ^ m ≤ c'.1 ∨ c'.1 + 2 ^ m ≤ c.1 ∨
      c.2 + 2 ^ m ≤ c'.2 ∨ c'.2 + 2 ^ m ≤ c.2) :
    Disjoint (nearCorner m r c) (nearCorner m r c') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
  obtain ⟨j, hj, b', hb', hreach'⟩ := mem_nearCorner.1 hx'
  have h1 := reachIn_coord_bound m x i b hreach
  have h2 := reachIn_coord_bound m x j b' hreach'
  have e1 : b.1.1 = c.1 := congrArg Prod.fst hb
  have e2 : b.1.2 = c.2 := congrArg Prod.snd hb
  have e3 : b'.1.1 = c'.1 := congrArg Prod.fst hb'
  have e4 : b'.1.2 = c'.2 := congrArg Prod.snd hb'
  omega

theorem near_disjoint (m r : ℕ) (hr : 2 * r < 2 ^ m) :
    Disjoint (nearCorner m r (0, 0)) (nearCorner m r (2 ^ m, 0)) ∧
      Disjoint (nearCorner m r (0, 0)) (nearCorner m r (0, 2 ^ m)) ∧
      Disjoint (nearCorner m r (2 ^ m, 0)) (nearCorner m r (0, 2 ^ m)) :=
  ⟨disjoint_nearCorner m r hr _ _ (Or.inl (by simp)),
   disjoint_nearCorner m r hr _ _ (Or.inr (Or.inr (Or.inl (by simp)))),
   disjoint_nearCorner m r hr _ _ (Or.inr (Or.inr (Or.inl (by simp))))⟩

/-! ### Neighbourhoods of the corners of `SG(m+1)` -/

theorem copyB_corner (m : ℕ) (b : Pt m) (hb : b.1 = (2 ^ m, 0)) :
    (copyB m b).1 = ((2 ^ (m + 1), 0) : Point) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have e1 : b.1.1 = 2 ^ m := congrArg Prod.fst hb
  have e2 : b.1.2 = 0 := congrArg Prod.snd hb
  apply Prod.ext
  · change b.1.1 + 1 * 2 ^ m = 2 ^ (m + 1)
    omega
  · change b.1.2 + 0 * 2 ^ m = 0
    omega

theorem copyC_corner (m : ℕ) (b : Pt m) (hb : b.1 = (0, 2 ^ m)) :
    (copyC m b).1 = ((0, 2 ^ (m + 1)) : Point) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have e1 : b.1.1 = 0 := congrArg Prod.fst hb
  have e2 : b.1.2 = 2 ^ m := congrArg Prod.snd hb
  apply Prod.ext
  · change b.1.1 + 0 * 2 ^ m = 0
    omega
  · change b.1.2 + 1 * 2 ^ m = 2 ^ (m + 1)
    omega

theorem image_copyA_nearCorner (m r : ℕ) (hr : 2 * r < 2 ^ m) :
    (nearCorner m r (0, 0)).image (copyA m) = nearCorner (m + 1) r (0, 0) := by
  ext y
  rw [Finset.mem_image, mem_nearCorner]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
    exact ⟨i, hi, copyA m b, hb,
      reachIn_map (AdjV := ptAdj m) (AdjW := ptAdj (m + 1)) (copyA m)
        (fun a b h => (ptAdj_copyA_iff m a b).2 h) i hreach⟩
  · rintro ⟨i, hi, c, hc, hreach⟩
    obtain ⟨O, hO⟩ : ∃ O : Pt m, O.1 = (0, 0) :=
      ⟨⟨(0, 0), List.mem_toFinset.mpr (origin_mem_vertexOrder m)⟩, rfl⟩
    have hcO : c = copyA m O := Subtype.ext (hc.trans hO.symm)
    have hrev : ReachIn (ptAdj (m + 1)) (copyA m O) i y := by
      rw [← hcO]
      exact reachIn_symm (ptAdj (m + 1)) (fun _ _ h => ptAdj_symm h) i hreach
    have hfar := far_glueA_of_near_O m r hr O O hO 0 (Nat.zero_le _)
      ((reachIn_zero (ptAdj m) O O).2 rfl)
    obtain ⟨v, hv, hvreach⟩ := lift_reach_copyA m O r hfar i hi y hrev
    exact ⟨v, mem_nearCorner.2 ⟨i, hi, O, hO,
      reachIn_symm (ptAdj m) (fun _ _ h => ptAdj_symm h) i hvreach⟩, hv⟩

theorem image_copyB_nearCorner (m r : ℕ) (hr : 2 * r < 2 ^ m) :
    (nearCorner m r (2 ^ m, 0)).image (copyB m) =
      nearCorner (m + 1) r (2 ^ (m + 1), 0) := by
  ext y
  rw [Finset.mem_image, mem_nearCorner]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
    exact ⟨i, hi, copyB m b, copyB_corner m b hb,
      reachIn_map (AdjV := ptAdj m) (AdjW := ptAdj (m + 1)) (copyB m)
        (fun a b h => (ptAdj_copyB_iff m a b).2 h) i hreach⟩
  · rintro ⟨i, hi, c, hc, hreach⟩
    obtain ⟨X, hX⟩ : ∃ X : Pt m, X.1 = (2 ^ m, 0) :=
      ⟨⟨(2 ^ m, 0), List.mem_toFinset.mpr (xcorner_mem_vertexOrder m)⟩, rfl⟩
    have hcX : c = copyB m X :=
      Subtype.ext (hc.trans (copyB_corner m X hX).symm)
    have hrev : ReachIn (ptAdj (m + 1)) (copyB m X) i y := by
      rw [← hcX]
      exact reachIn_symm (ptAdj (m + 1)) (fun _ _ h => ptAdj_symm h) i hreach
    have hfar := far_glueB_of_near_X m r hr X X hX 0 (Nat.zero_le _)
      ((reachIn_zero (ptAdj m) X X).2 rfl)
    obtain ⟨v, hv, hvreach⟩ := lift_reach_copyB m X r hfar i hi y hrev
    exact ⟨v, mem_nearCorner.2 ⟨i, hi, X, hX,
      reachIn_symm (ptAdj m) (fun _ _ h => ptAdj_symm h) i hvreach⟩, hv⟩

theorem image_copyC_nearCorner (m r : ℕ) (hr : 2 * r < 2 ^ m) :
    (nearCorner m r (0, 2 ^ m)).image (copyC m) =
      nearCorner (m + 1) r (0, 2 ^ (m + 1)) := by
  ext y
  rw [Finset.mem_image, mem_nearCorner]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
    exact ⟨i, hi, copyC m b, copyC_corner m b hb,
      reachIn_map (AdjV := ptAdj m) (AdjW := ptAdj (m + 1)) (copyC m)
        (fun a b h => (ptAdj_copyC_iff m a b).2 h) i hreach⟩
  · rintro ⟨i, hi, c, hc, hreach⟩
    obtain ⟨Y, hY⟩ : ∃ Y : Pt m, Y.1 = (0, 2 ^ m) :=
      ⟨⟨(0, 2 ^ m), List.mem_toFinset.mpr (ycorner_mem_vertexOrder m)⟩, rfl⟩
    have hcY : c = copyC m Y :=
      Subtype.ext (hc.trans (copyC_corner m Y hY).symm)
    have hrev : ReachIn (ptAdj (m + 1)) (copyC m Y) i y := by
      rw [← hcY]
      exact reachIn_symm (ptAdj (m + 1)) (fun _ _ h => ptAdj_symm h) i hreach
    have hfar := far_glueC_of_near_Y m r hr Y Y hY 0 (Nat.zero_le _)
      ((reachIn_zero (ptAdj m) Y Y).2 rfl)
    obtain ⟨v, hv, hvreach⟩ := lift_reach_copyC m Y r hfar i hi y hrev
    exact ⟨v, mem_nearCorner.2 ⟨i, hi, Y, hY,
      reachIn_symm (ptAdj m) (fun _ _ h => ptAdj_symm h) i hvreach⟩, hv⟩

/-! ### The near-corner sum is the same at levels `m` and `m + 1` -/

theorem nearSum_succ_eq (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (k r : ℕ)
    (hr : 2 * r < 2 ^ m) (hk : k ≤ 2 * r + 1) :
    ∑ y ∈ (farFinset (m + 1) r)ᶜ, localDefect (m + 1) θ k y =
      ∑ x ∈ (farFinset m r)ᶜ, localDefect m θ k x := by
  have hr' : 2 * r < 2 ^ (m + 1) := by
    have := pow_succ 2 m
    omega
  obtain ⟨d1, d2, d3⟩ := near_disjoint m r hr
  obtain ⟨d1', d2', d3'⟩ := near_disjoint (m + 1) r hr'
  have sA : ∑ y ∈ nearCorner (m + 1) r (0, 0), localDefect (m + 1) θ k y =
      ∑ x ∈ nearCorner m r (0, 0), localDefect m θ k x := by
    rw [← image_copyA_nearCorner m r hr,
      Finset.sum_image (by intro a _ b _ h; exact copyA_injective m h)]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
    exact localDefect_copyA m θ k x r
      (far_glueA_of_near_O m r hr x b hb i hi hreach) hk
  have sB : ∑ y ∈ nearCorner (m + 1) r (2 ^ (m + 1), 0),
      localDefect (m + 1) θ k y =
      ∑ x ∈ nearCorner m r (2 ^ m, 0), localDefect m θ k x := by
    rw [← image_copyB_nearCorner m r hr,
      Finset.sum_image (by intro a _ b _ h; exact copyB_injective m h)]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
    exact localDefect_copyB m hm θ k x r
      (far_glueB_of_near_X m r hr x b hb i hi hreach) hk
  have sC : ∑ y ∈ nearCorner (m + 1) r (0, 2 ^ (m + 1)),
      localDefect (m + 1) θ k y =
      ∑ x ∈ nearCorner m r (0, 2 ^ m), localDefect m θ k x := by
    rw [← image_copyC_nearCorner m r hr,
      Finset.sum_image (by intro a _ b _ h; exact copyC_injective m h)]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
    exact localDefect_copyC m hm θ k x r
      (far_glueC_of_near_Y m r hr x b hb i hi hreach) hk
  rw [compl_farFinset_eq (m + 1) r, compl_farFinset_eq m r,
    Finset.sum_union (Finset.disjoint_union_left.2 ⟨d2', d3'⟩),
    Finset.sum_union d1',
    Finset.sum_union (Finset.disjoint_union_left.2 ⟨d2, d3⟩),
    Finset.sum_union d1, sA, sB, sC]

end GeneralFieldTheory
