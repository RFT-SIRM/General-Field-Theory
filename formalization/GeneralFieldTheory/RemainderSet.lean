import GeneralFieldTheory.GlueSums

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The six special points of `SG(n+1)`: three outer corners and three glue vertices. -/
def Spec (n : ℕ) (b : Pt (n + 1)) : Prop :=
  b.1 = (0, 0) ∨ b.1 = (2 ^ (n + 1), 0) ∨ b.1 = (0, 2 ^ (n + 1)) ∨
  b.1 = (2 ^ n, 0) ∨ b.1 = (0, 2 ^ n) ∨ b.1 = (2 ^ n, 2 ^ n)

theorem specA (n : ℕ) (v : Pt n) (h : Spec n (copyA n v)) : IsCorner n v := by
  have hs := vertexOrder_sum_le n v.1 (List.mem_toFinset.mp v.2)
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [pow_succ]
    ring
  unfold Spec at h
  unfold IsCorner
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exfalso
    have e : v.1.1 = 2 ^ (n + 1) := congrArg Prod.fst h
    omega
  · exfalso
    have e : v.1.2 = 2 ^ (n + 1) := congrArg Prod.snd h
    omega
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso
    have e1 : v.1.1 = 2 ^ n := congrArg Prod.fst h
    have e2 : v.1.2 = 2 ^ n := congrArg Prod.snd h
    omega

theorem specB (n : ℕ) (v : Pt n) (h : Spec n (copyB n v)) : IsCorner n v := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [pow_succ]
    ring
  unfold Spec at h
  unfold IsCorner
  rcases h with h | h | h | h | h | h
  · exfalso
    have e1 : v.1.1 + 1 * 2 ^ n = 0 := congrArg Prod.fst h
    omega
  · have e1 : v.1.1 + 1 * 2 ^ n = 2 ^ (n + 1) := congrArg Prod.fst h
    have e2 : v.1.2 + 0 * 2 ^ n = 0 := congrArg Prod.snd h
    exact Or.inr (Or.inl (Prod.ext (by change v.1.1 = 2 ^ n; omega)
      (by change v.1.2 = 0; omega)))
  · exfalso
    have e1 : v.1.1 + 1 * 2 ^ n = 0 := congrArg Prod.fst h
    omega
  · have e1 : v.1.1 + 1 * 2 ^ n = 2 ^ n := congrArg Prod.fst h
    have e2 : v.1.2 + 0 * 2 ^ n = 0 := congrArg Prod.snd h
    exact Or.inl (Prod.ext (by change v.1.1 = 0; omega)
      (by change v.1.2 = 0; omega))
  · exfalso
    have e1 : v.1.1 + 1 * 2 ^ n = 0 := congrArg Prod.fst h
    omega
  · have e1 : v.1.1 + 1 * 2 ^ n = 2 ^ n := congrArg Prod.fst h
    have e2 : v.1.2 + 0 * 2 ^ n = 2 ^ n := congrArg Prod.snd h
    exact Or.inr (Or.inr (Prod.ext (by change v.1.1 = 0; omega)
      (by change v.1.2 = 2 ^ n; omega)))

theorem specC (n : ℕ) (v : Pt n) (h : Spec n (copyC n v)) : IsCorner n v := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [pow_succ]
    ring
  unfold Spec at h
  unfold IsCorner
  rcases h with h | h | h | h | h | h
  · exfalso
    have e2 : v.1.2 + 1 * 2 ^ n = 0 := congrArg Prod.snd h
    omega
  · exfalso
    have e2 : v.1.2 + 1 * 2 ^ n = 0 := congrArg Prod.snd h
    omega
  · have e1 : v.1.1 + 0 * 2 ^ n = 0 := congrArg Prod.fst h
    have e2 : v.1.2 + 1 * 2 ^ n = 2 ^ (n + 1) := congrArg Prod.snd h
    exact Or.inr (Or.inr (Prod.ext (by change v.1.1 = 0; omega)
      (by change v.1.2 = 2 ^ n; omega)))
  · exfalso
    have e2 : v.1.2 + 1 * 2 ^ n = 0 := congrArg Prod.snd h
    omega
  · have e1 : v.1.1 + 0 * 2 ^ n = 0 := congrArg Prod.fst h
    have e2 : v.1.2 + 1 * 2 ^ n = 2 ^ n := congrArg Prod.snd h
    exact Or.inl (Prod.ext (by change v.1.1 = 0; omega)
      (by change v.1.2 = 0; omega))
  · have e1 : v.1.1 + 0 * 2 ^ n = 2 ^ n := congrArg Prod.fst h
    have e2 : v.1.2 + 1 * 2 ^ n = 2 ^ n := congrArg Prod.snd h
    exact Or.inr (Or.inl (Prod.ext (by change v.1.1 = 2 ^ n; omega)
      (by change v.1.2 = 0; omega)))

theorem spec_copyA_of_corner (n : ℕ) (c : Pt n) (hc : IsCorner n c) :
    Spec n (copyA n c) := by
  unfold IsCorner at hc
  unfold Spec
  rcases hc with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem spec_copyB_of_corner (n : ℕ) (c : Pt n) (hc : IsCorner n c) :
    Spec n (copyB n c) := by
  have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [pow_succ]
    ring
  unfold IsCorner at hc
  unfold Spec
  rcases hc with h | h | h
  · have e1 : c.1.1 = 0 := congrArg Prod.fst h
    have e2 : c.1.2 = 0 := congrArg Prod.snd h
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (Prod.ext (by change c.1.1 + 1 * 2 ^ n = 2 ^ n; omega)
        (by change c.1.2 + 0 * 2 ^ n = 0; omega)))))
  · have e1 : c.1.1 = 2 ^ n := congrArg Prod.fst h
    have e2 : c.1.2 = 0 := congrArg Prod.snd h
    exact Or.inr (Or.inl
      (Prod.ext (by change c.1.1 + 1 * 2 ^ n = 2 ^ (n + 1); omega)
        (by change c.1.2 + 0 * 2 ^ n = 0; omega)))
  · have e1 : c.1.1 = 0 := congrArg Prod.fst h
    have e2 : c.1.2 = 2 ^ n := congrArg Prod.snd h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Prod.ext (by change c.1.1 + 1 * 2 ^ n = 2 ^ n; omega)
        (by change c.1.2 + 0 * 2 ^ n = 2 ^ n; omega))))))

theorem spec_copyC_of_corner (n : ℕ) (c : Pt n) (hc : IsCorner n c) :
    Spec n (copyC n c) := by
  have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [pow_succ]
    ring
  unfold IsCorner at hc
  unfold Spec
  rcases hc with h | h | h
  · have e1 : c.1.1 = 0 := congrArg Prod.fst h
    have e2 : c.1.2 = 0 := congrArg Prod.snd h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (Prod.ext (by change c.1.1 + 0 * 2 ^ n = 0; omega)
        (by change c.1.2 + 1 * 2 ^ n = 2 ^ n; omega))))))
  · have e1 : c.1.1 = 2 ^ n := congrArg Prod.fst h
    have e2 : c.1.2 = 0 := congrArg Prod.snd h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Prod.ext (by change c.1.1 + 0 * 2 ^ n = 2 ^ n; omega)
        (by change c.1.2 + 1 * 2 ^ n = 2 ^ n; omega))))))
  · have e1 : c.1.1 = 0 := congrArg Prod.fst h
    have e2 : c.1.2 = 2 ^ n := congrArg Prod.snd h
    exact Or.inr (Or.inr (Or.inl
      (Prod.ext (by change c.1.1 + 0 * 2 ^ n = 0; omega)
        (by change c.1.2 + 1 * 2 ^ n = 2 ^ (n + 1); omega))))

theorem exists_near_corner_of_not_mem_far (n r : ℕ) (x : Pt n)
    (hx : x ∉ farFinset n r) :
    ∃ i ≤ r, ∃ b : Pt n, IsCorner n b ∧ ReachIn (ptAdj n) x i b := by
  by_contra hcon
  apply hx
  rw [mem_farFinset]
  intro i hi b hb hreach
  exact hcon ⟨i, hi, b, hb, hreach⟩

theorem spec_near_of_not_mem_farImage (n r : ℕ) (y : Pt (n + 1))
    (hy : y ∈ (farImageUnion n r)ᶜ) :
    ∃ i ≤ r, ∃ b : Pt (n + 1), Spec n b ∧
      ReachIn (ptAdj (n + 1)) y i b := by
  have hmem : y.1 ∈ vertexOrder (n + 1) := List.mem_toFinset.mp y.2
  rw [Finset.mem_compl] at hy
  rcases (mem_vertexOrder_succ_iff n y.1).1 hmem with hA | hB | hC
  · obtain ⟨x, hx⟩ : ∃ x : Pt n, copyA n x = y :=
      ⟨⟨y.1, List.mem_toFinset.mpr hA⟩, Subtype.ext rfl⟩
    subst hx
    have hnf : x ∉ farFinset n r := fun hf => hy (by
      unfold farImageUnion
      exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2
        (Or.inl (Finset.mem_image.2 ⟨x, hf, rfl⟩)))))
    obtain ⟨i, hi, c, hc, hreach⟩ := exists_near_corner_of_not_mem_far n r x hnf
    exact ⟨i, hi, copyA n c, spec_copyA_of_corner n c hc,
      reachIn_map (AdjV := ptAdj n) (AdjW := ptAdj (n + 1)) (copyA n)
        (fun a b h => (ptAdj_copyA_iff n a b).2 h) i hreach⟩
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hB
    obtain ⟨x, hx⟩ : ∃ x : Pt n, copyB n x = y :=
      ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
    subst hx
    have hnf : x ∉ farFinset n r := fun hf => hy (by
      unfold farImageUnion
      exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2
        (Or.inr (Finset.mem_image.2 ⟨x, hf, rfl⟩)))))
    obtain ⟨i, hi, c, hc, hreach⟩ := exists_near_corner_of_not_mem_far n r x hnf
    exact ⟨i, hi, copyB n c, spec_copyB_of_corner n c hc,
      reachIn_map (AdjV := ptAdj n) (AdjW := ptAdj (n + 1)) (copyB n)
        (fun a b h => (ptAdj_copyB_iff n a b).2 h) i hreach⟩
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hC
    obtain ⟨x, hx⟩ : ∃ x : Pt n, copyC n x = y :=
      ⟨⟨p, List.mem_toFinset.mpr hp⟩, Subtype.ext hpe⟩
    subst hx
    have hnf : x ∉ farFinset n r := fun hf => hy (by
      unfold farImageUnion
      exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨x, hf, rfl⟩)))
    obtain ⟨i, hi, c, hc, hreach⟩ := exists_near_corner_of_not_mem_far n r x hnf
    exact ⟨i, hi, copyC n c, spec_copyC_of_corner n c hc,
      reachIn_map (AdjV := ptAdj n) (AdjW := ptAdj (n + 1)) (copyC n)
        (fun a b h => (ptAdj_copyC_iff n a b).2 h) i hreach⟩

theorem not_mem_farImage_of_spec_near (n r : ℕ) (y : Pt (n + 1))
    (h : ∃ i ≤ r, ∃ b : Pt (n + 1), Spec n b ∧
      ReachIn (ptAdj (n + 1)) y i b) : y ∈ (farImageUnion n r)ᶜ := by
  rw [Finset.mem_compl]
  intro hy
  obtain ⟨i, hi, b, hb, hreach⟩ := h
  unfold farImageUnion at hy
  rcases Finset.mem_union.1 hy with hy' | hyC
  · rcases Finset.mem_union.1 hy' with hyA | hyB
    · obtain ⟨x, hxf, hxy⟩ := Finset.mem_image.1 hyA
      subst hxy
      have hf := mem_farFinset.1 hxf
      have hfarA : ∀ j ≤ r, ∀ c : Pt n,
          (c.1 = (2 ^ n, 0) ∨ c.1 = (0, 2 ^ n)) →
            ¬ ReachIn (ptAdj n) x j c :=
        fun j hj c hc => hf j hj c (Or.inr hc)
      obtain ⟨v, hvb, hvr⟩ := lift_reach_copyA n x r hfarA i hi b hreach
      subst hvb
      exact hf i hi v (specA n v hb) hvr
    · obtain ⟨x, hxf, hxy⟩ := Finset.mem_image.1 hyB
      subst hxy
      have hf := mem_farFinset.1 hxf
      have hfarB : ∀ j ≤ r, ∀ c : Pt n,
          (c.1 = (0, 0) ∨ c.1 = (0, 2 ^ n)) →
            ¬ ReachIn (ptAdj n) x j c :=
        fun j hj c hc => hf j hj c
          (hc.elim Or.inl (fun h => Or.inr (Or.inr h)))
      obtain ⟨v, hvb, hvr⟩ := lift_reach_copyB n x r hfarB i hi b hreach
      subst hvb
      exact hf i hi v (specB n v hb) hvr
  · obtain ⟨x, hxf, hxy⟩ := Finset.mem_image.1 hyC
    subst hxy
    have hf := mem_farFinset.1 hxf
    have hfarC : ∀ j ≤ r, ∀ c : Pt n,
        (c.1 = (0, 0) ∨ c.1 = (2 ^ n, 0)) →
          ¬ ReachIn (ptAdj n) x j c :=
      fun j hj c hc => hf j hj c
        (hc.elim Or.inl (fun h => Or.inr (Or.inl h)))
    obtain ⟨v, hvb, hvr⟩ := lift_reach_copyC n x r hfarC i hi b hreach
    subst hvb
    exact hf i hi v (specC n v hb) hvr

theorem gBC_coord (n : ℕ) : (gBC n).1 = ((2 ^ n, 2 ^ n) : Point) := by
  apply Prod.ext
  · change 0 + 1 * 2 ^ n = 2 ^ n
    omega
  · change 2 ^ n + 0 * 2 ^ n = 2 ^ n
    omega

/-- The remainder set is the union of the balls around the six special vertices. -/
theorem compl_farImageUnion_eq (n r : ℕ) :
    (farImageUnion n r)ᶜ =
      (farFinset (n + 1) r)ᶜ ∪ nearCorner (n + 1) r (gAB n).1 ∪
        nearCorner (n + 1) r (gAC n).1 ∪ nearCorner (n + 1) r (gBC n).1 := by
  ext y
  rw [compl_farFinset_eq (n + 1) r]
  simp only [Finset.mem_union, mem_nearCorner]
  constructor
  · intro hy
    obtain ⟨i, hi, b, hb, hreach⟩ := spec_near_of_not_mem_farImage n r y hy
    unfold Spec at hb
    rcases hb with hb | hb | hb | hb | hb | hb
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, b, hb, hreach⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, b, hb, hreach⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, b, hb, hreach⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, b, hb, hreach⟩))
    · exact Or.inl (Or.inr ⟨i, hi, b, hb, hreach⟩)
    · exact Or.inr ⟨i, hi, b, hb.trans (gBC_coord n).symm, hreach⟩
  · rintro (((((⟨i, hi, b, hb, hr⟩ | ⟨i, hi, b, hb, hr⟩) | ⟨i, hi, b, hb, hr⟩) |
      ⟨i, hi, b, hb, hr⟩) | ⟨i, hi, b, hb, hr⟩) | ⟨i, hi, b, hb, hr⟩)
    · exact not_mem_farImage_of_spec_near n r y ⟨i, hi, b, Or.inl hb, hr⟩
    · exact not_mem_farImage_of_spec_near n r y
        ⟨i, hi, b, Or.inr (Or.inl hb), hr⟩
    · exact not_mem_farImage_of_spec_near n r y
        ⟨i, hi, b, Or.inr (Or.inr (Or.inl hb)), hr⟩
    · exact not_mem_farImage_of_spec_near n r y
        ⟨i, hi, b, Or.inr (Or.inr (Or.inr (Or.inl hb))), hr⟩
    · exact not_mem_farImage_of_spec_near n r y
        ⟨i, hi, b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))), hr⟩
    · exact not_mem_farImage_of_spec_near n r y
        ⟨i, hi, b, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hb.trans (gBC_coord n)))))), hr⟩

end GeneralFieldTheory
