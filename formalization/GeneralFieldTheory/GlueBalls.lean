import GeneralFieldTheory.GlueBCLocal

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-! ### Decomposition of a ball around a glue vertex -/

theorem nearCorner_decomposition (n r : ℕ) (φ1 φ2 : Pt n → Pt (n + 1))
    (c1 c2 : Pt n) (g : Pt (n + 1)) (hg1 : φ1 c1 = g) (hg2 : φ2 c2 = g)
    (hadj1 : ∀ a b, ptAdj n a b → ptAdj (n + 1) (φ1 a) (φ1 b))
    (hadj2 : ∀ a b, ptAdj n a b → ptAdj (n + 1) (φ2 a) (φ2 b))
    (hsplit : ∀ i ≤ r, ∀ v : Pt (n + 1), ReachIn (ptAdj (n + 1)) g i v →
      (∃ j ≤ i, ∃ x : Pt n, φ1 x = v ∧ ReachIn (ptAdj n) c1 j x) ∨
      (∃ j ≤ i, ∃ x : Pt n, φ2 x = v ∧ ReachIn (ptAdj n) c2 j x)) :
    nearCorner (n + 1) r g.1 =
      (nearCorner n r c1.1).image φ1 ∪
        ((nearCorner n r c2.1).erase c2).image φ2 := by
  ext y
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, mem_nearCorner]
  constructor
  · rintro ⟨i, hi, b, hb, hreach⟩
    have hbg : b = g := Subtype.ext hb
    rw [hbg] at hreach
    have hrev := reachIn_symm (ptAdj (n + 1)) (fun _ _ h => ptAdj_symm h) i hreach
    rcases hsplit i hi y hrev with ⟨j, hj, x, hxy, hxr⟩ | ⟨j, hj, x, hxy, hxr⟩
    · left
      exact ⟨x, mem_nearCorner.2 ⟨j, by omega, c1, rfl,
        reachIn_symm (ptAdj n) (fun _ _ h => ptAdj_symm h) j hxr⟩, hxy⟩
    · by_cases hx : x = c2
      · left
        refine ⟨c1, mem_nearCorner.2
          ⟨0, Nat.zero_le _, c1, rfl, (reachIn_zero (ptAdj n) c1 c1).2 rfl⟩, ?_⟩
        calc φ1 c1 = g := hg1
          _ = φ2 c2 := hg2.symm
          _ = φ2 x := by rw [hx]
          _ = y := hxy
      · right
        exact ⟨x, Finset.mem_erase.2 ⟨hx, mem_nearCorner.2 ⟨j, by omega, c2, rfl,
          reachIn_symm (ptAdj n) (fun _ _ h => ptAdj_symm h) j hxr⟩⟩, hxy⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
      have hbc : b = c1 := Subtype.ext hb
      rw [hbc] at hreach
      have hm := reachIn_map (AdjV := ptAdj n) (AdjW := ptAdj (n + 1)) φ1 hadj1
        i hreach
      rw [hg1] at hm
      exact ⟨i, hi, g, rfl, hm⟩
    · obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 (Finset.mem_erase.1 hx).2
      have hbc : b = c2 := Subtype.ext hb
      rw [hbc] at hreach
      have hm := reachIn_map (AdjV := ptAdj n) (AdjW := ptAdj (n + 1)) φ2 hadj2
        i hreach
      rw [hg2] at hm
      exact ⟨i, hi, g, rfl, hm⟩

theorem nearCorner_decomposition_disjoint (n r : ℕ) (φ1 φ2 : Pt n → Pt (n + 1))
    (c1 c2 : Pt n)
    (hover : ∀ x1 x2, φ1 x1 = φ2 x2 → x1 = c1 ∧ x2 = c2) :
    Disjoint ((nearCorner n r c1.1).image φ1)
      (((nearCorner n r c2.1).erase c2).image φ2) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨x1, _, rfl⟩ := Finset.mem_image.1 hy1
  obtain ⟨x2, hx2, hxy⟩ := Finset.mem_image.1 hy2
  have h := hover x1 x2 hxy.symm
  exact (Finset.mem_erase.1 hx2).1 h.2

theorem sum_nearCorner_decomposition (n r : ℕ) (φ1 φ2 : Pt n → Pt (n + 1))
    (c1 c2 : Pt n) (g : Pt (n + 1)) (hg1 : φ1 c1 = g) (hg2 : φ2 c2 = g)
    (hadj1 : ∀ a b, ptAdj n a b → ptAdj (n + 1) (φ1 a) (φ1 b))
    (hadj2 : ∀ a b, ptAdj n a b → ptAdj (n + 1) (φ2 a) (φ2 b))
    (hsplit : ∀ i ≤ r, ∀ v : Pt (n + 1), ReachIn (ptAdj (n + 1)) g i v →
      (∃ j ≤ i, ∃ x : Pt n, φ1 x = v ∧ ReachIn (ptAdj n) c1 j x) ∨
      (∃ j ≤ i, ∃ x : Pt n, φ2 x = v ∧ ReachIn (ptAdj n) c2 j x))
    (hinj1 : Function.Injective φ1) (hinj2 : Function.Injective φ2)
    (hover : ∀ x1 x2, φ1 x1 = φ2 x2 → x1 = c1 ∧ x2 = c2)
    (F : Pt (n + 1) → ℂ) :
    ∑ y ∈ nearCorner (n + 1) r g.1, F y =
      ∑ x ∈ nearCorner n r c1.1, F (φ1 x) +
        ∑ x ∈ (nearCorner n r c2.1).erase c2, F (φ2 x) := by
  rw [nearCorner_decomposition n r φ1 φ2 c1 c2 g hg1 hg2 hadj1 hadj2 hsplit,
    Finset.sum_union (nearCorner_decomposition_disjoint n r φ1 φ2 c1 c2 hover),
    Finset.sum_image (by intro a _ b _ h; exact hinj1 h),
    Finset.sum_image (by intro a _ b _ h; exact hinj2 h)]

/-! ### The glue vertices are the only common points of two copies -/

theorem overlap_AB (m : ℕ) (x1 x2 : Pt m) (h : copyA m x1 = copyB m x2) :
    x1 = cornerX m ∧ x2 = cornerO m := by
  have hs := vertexOrder_sum_le m x1.1 (List.mem_toFinset.mp x1.2)
  have h' : x1.1 = shiftPoint (2 ^ m) 1 0 x2.1 := congrArg Subtype.val h
  have e1 := congrArg Prod.fst h'
  have e2 := congrArg Prod.snd h'
  simp only [shiftPoint] at e1 e2
  constructor
  · exact Subtype.ext (Prod.ext (by change x1.1.1 = 2 ^ m; omega)
      (by change x1.1.2 = 0; omega))
  · exact Subtype.ext (Prod.ext (by change x2.1.1 = 0; omega)
      (by change x2.1.2 = 0; omega))

theorem overlap_AC (m : ℕ) (x1 x2 : Pt m) (h : copyA m x1 = copyC m x2) :
    x1 = cornerY m ∧ x2 = cornerO m := by
  have hs := vertexOrder_sum_le m x1.1 (List.mem_toFinset.mp x1.2)
  have h' : x1.1 = shiftPoint (2 ^ m) 0 1 x2.1 := congrArg Subtype.val h
  have e1 := congrArg Prod.fst h'
  have e2 := congrArg Prod.snd h'
  simp only [shiftPoint] at e1 e2
  constructor
  · exact Subtype.ext (Prod.ext (by change x1.1.1 = 0; omega)
      (by change x1.1.2 = 2 ^ m; omega))
  · exact Subtype.ext (Prod.ext (by change x2.1.1 = 0; omega)
      (by change x2.1.2 = 0; omega))

theorem overlap_BC (m : ℕ) (x1 x2 : Pt m) (h : copyB m x1 = copyC m x2) :
    x1 = cornerY m ∧ x2 = cornerX m := by
  have hs1 := vertexOrder_sum_le m x1.1 (List.mem_toFinset.mp x1.2)
  have hs2 := vertexOrder_sum_le m x2.1 (List.mem_toFinset.mp x2.2)
  have h' : shiftPoint (2 ^ m) 1 0 x1.1 = shiftPoint (2 ^ m) 0 1 x2.1 :=
    congrArg Subtype.val h
  have e1 := congrArg Prod.fst h'
  have e2 := congrArg Prod.snd h'
  simp only [shiftPoint] at e1 e2
  constructor
  · exact Subtype.ext (Prod.ext (by change x1.1.1 = 0; omega)
      (by change x1.1.2 = 2 ^ m; omega))
  · exact Subtype.ext (Prod.ext (by change x2.1.1 = 2 ^ m; omega)
      (by change x2.1.2 = 0; omega))

/-! ### Walks inside the neighbourhoods of corners map into the copies -/

theorem reach_copyA_of_near (m r : ℕ) (x c : Pt m)
    (hx : x ∈ nearCorner m r c.1) :
    ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (copyA m c) j (copyA m x) := by
  obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
  have hbc : b = c := Subtype.ext hb
  rw [hbc] at hreach
  exact ⟨i, hi, reachIn_symm (ptAdj (m + 1)) (fun _ _ h => ptAdj_symm h) i
    (reachIn_map (AdjV := ptAdj m) (AdjW := ptAdj (m + 1)) (copyA m)
      (fun a b h => (ptAdj_copyA_iff m a b).2 h) i hreach)⟩

theorem reach_copyB_of_near (m r : ℕ) (x c : Pt m)
    (hx : x ∈ nearCorner m r c.1) :
    ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (copyB m c) j (copyB m x) := by
  obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
  have hbc : b = c := Subtype.ext hb
  rw [hbc] at hreach
  exact ⟨i, hi, reachIn_symm (ptAdj (m + 1)) (fun _ _ h => ptAdj_symm h) i
    (reachIn_map (AdjV := ptAdj m) (AdjW := ptAdj (m + 1)) (copyB m)
      (fun a b h => (ptAdj_copyB_iff m a b).2 h) i hreach)⟩

theorem reach_copyC_of_near (m r : ℕ) (x c : Pt m)
    (hx : x ∈ nearCorner m r c.1) :
    ∃ j ≤ r, ReachIn (ptAdj (m + 1)) (copyC m c) j (copyC m x) := by
  obtain ⟨i, hi, b, hb, hreach⟩ := mem_nearCorner.1 hx
  have hbc : b = c := Subtype.ext hb
  rw [hbc] at hreach
  exact ⟨i, hi, reachIn_symm (ptAdj (m + 1)) (fun _ _ h => ptAdj_symm h) i
    (reachIn_map (AdjV := ptAdj m) (AdjW := ptAdj (m + 1)) (copyC m)
      (fun a b h => (ptAdj_copyC_iff m a b).2 h) i hreach)⟩

end GeneralFieldTheory
