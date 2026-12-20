import GeneralFieldTheory.GlueABClosure

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-! ### Degrees -/

theorem degree_psiAB_A (m : ℕ) (x : Pt m) (hx1 : 1 ≤ x.1.1) :
    pointBlockDegree (m + 1) (copyA m x) =
      pointBlockDegree (m + 1 + 1) (psiAB m (copyA m x)) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  by_cases hxX : x.1 = (2 ^ m, 0)
  · have hx : x = cornerX m := Subtype.ext hxX
    subst hx
    change pointBlockDegree (m + 1) (gAB m) =
      pointBlockDegree (m + 1 + 1) (psiAB m (gAB m))
    rw [psiAB_gAB]
    exact (pointBlockDegree_gAB_succ m).symm
  · have hxY : x.1 ≠ (0, 2 ^ m) := by
      intro h
      have e : x.1.1 = 0 := congrArg Prod.fst h
      omega
    have hx0 : x.1 ≠ (0, 0) := by
      intro h
      have e : x.1.1 = 0 := congrArg Prod.fst h
      omega
    have hX' : (copyB m x).1 ≠ (2 ^ (m + 1), 0) := by
      intro h
      have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.fst h
      have e2 : x.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd h
      apply hxX
      exact Prod.ext (by change x.1.1 = 2 ^ m; omega)
        (by change x.1.2 = 0; omega)
    have hY' : (copyB m x).1 ≠ (0, 2 ^ (m + 1)) := by
      intro h
      have e1 : x.1.1 + 1 * 2 ^ m = 0 := congrArg Prod.fst h
      omega
    calc pointBlockDegree (m + 1) (copyA m x) = pointBlockDegree m x :=
          pointBlockDegree_copyA m x hxX hxY
      _ = pointBlockDegree (m + 1) (copyB m x) :=
          (pointBlockDegree_copyB m x hx0 hxY).symm
      _ = pointBlockDegree (m + 1 + 1) (copyA (m + 1) (copyB m x)) :=
          (pointBlockDegree_copyA (m + 1) (copyB m x) hX' hY').symm
      _ = pointBlockDegree (m + 1 + 1) (psiAB m (copyA m x)) := by
          rw [psiAB_copyA]

theorem degree_psiAB_B (m : ℕ) (x : Pt m) (hx : x.1.1 < 2 ^ m)
    (hy : x.1.2 < 2 ^ m) :
    pointBlockDegree (m + 1) (copyB m x) =
      pointBlockDegree (m + 1 + 1) (psiAB m (copyB m x)) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  by_cases hxO : x.1 = (0, 0)
  · have hx' : x = cornerO m := Subtype.ext hxO
    subst hx'
    rw [← gAB_eq_copyB m, psiAB_gAB]
    exact (pointBlockDegree_gAB_succ m).symm
  · have hxX : x.1 ≠ (2 ^ m, 0) := by
      intro h
      have e : x.1.1 = 2 ^ m := congrArg Prod.fst h
      omega
    have hxY : x.1 ≠ (0, 2 ^ m) := by
      intro h
      have e : x.1.2 = 2 ^ m := congrArg Prod.snd h
      omega
    have hO' : (copyA m x).1 ≠ (0, 0) := hxO
    have hY' : (copyA m x).1 ≠ (0, 2 ^ (m + 1)) := by
      intro h
      have e : x.1.2 = 2 ^ (m + 1) := congrArg Prod.snd h
      omega
    calc pointBlockDegree (m + 1) (copyB m x) = pointBlockDegree m x :=
          pointBlockDegree_copyB m x hxO hxY
      _ = pointBlockDegree (m + 1) (copyA m x) :=
          (pointBlockDegree_copyA m x hxX hxY).symm
      _ = pointBlockDegree (m + 1 + 1) (copyB (m + 1) (copyA m x)) :=
          (pointBlockDegree_copyB (m + 1) (copyA m x) hO' hY').symm
      _ = pointBlockDegree (m + 1 + 1) (psiAB m (copyB m x)) := by
          rw [psiAB_copyB]

/-! ### Transport blocks on one side -/

theorem transport_psiAB_AA (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (3 ^ m + k) = ax k) (x x' : Pt m) (hne : x ≠ x') :
    pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
        (copyA m x) (copyA m x') =
      pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
        (psiAB m (copyA m x)) (psiAB m (copyA m x')) := by
  have hne' : copyB m x ≠ copyB m x' := fun h => hne (copyB_injective m h)
  calc pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
          (copyA m x) (copyA m x') =
        pointBlockTransport m θ ax (levelOrientation m) x x' :=
          pointBlockTransport_copyA m θ ax x x' hne
    _ = pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
          (copyB m x) (copyB m x') :=
          (pointBlockTransport_copyB_ext m θ ax hax1 x x' hne).symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (copyA (m + 1) (copyB m x)) (copyA (m + 1) (copyB m x')) :=
          (pointBlockTransport_copyA (m + 1) θ ax (copyB m x) (copyB m x')
            hne').symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (psiAB m (copyA m x)) (psiAB m (copyA m x')) := by
          rw [psiAB_copyA, psiAB_copyA]

theorem transport_psiAB_BB (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (3 ^ m + k) = ax k)
    (hax2 : ∀ k, ax (3 ^ (m + 1) + k) = ax k) (x x' : Pt m) (hne : x ≠ x') :
    pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
        (copyB m x) (copyB m x') =
      pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
        (psiAB m (copyB m x)) (psiAB m (copyB m x')) := by
  have hne' : copyA m x ≠ copyA m x' := fun h => hne (copyA_injective m h)
  calc pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
          (copyB m x) (copyB m x') =
        pointBlockTransport m θ ax (levelOrientation m) x x' :=
          pointBlockTransport_copyB_ext m θ ax hax1 x x' hne
    _ = pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
          (copyA m x) (copyA m x') :=
          (pointBlockTransport_copyA m θ ax x x' hne).symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (copyB (m + 1) (copyA m x)) (copyB (m + 1) (copyA m x')) :=
          (pointBlockTransport_copyB_ext (m + 1) θ ax hax2 (copyA m x)
            (copyA m x') hne').symm
    _ = pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1))
          (psiAB m (copyB m x)) (psiAB m (copyB m x')) := by
          rw [psiAB_copyB, psiAB_copyB]

/-! ### Entries of the block connection on one side -/

theorem entry_glueAB_AA (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (3 ^ m + k) = ax k) (x x' : Pt m) (hx1 : 1 ≤ x.1.1) :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyA m x) (copyA m x') =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiAB m (copyA m x)) (psiAB m (copyA m x')) := by
  by_cases hxx : x = x'
  · subst hxx
    simp [blockConnection, degree_psiAB_A m x hx1]
  · have hne : copyA m x ≠ copyA m x' := fun h => hxx (copyA_injective m h)
    have hne2 : psiAB m (copyA m x) ≠ psiAB m (copyA m x') := by
      intro h
      rw [psiAB_copyA, psiAB_copyA] at h
      exact hxx (copyB_injective m (copyA_injective (m + 1) h))
    have ht := transport_psiAB_AA m θ ax hax1 x x' hxx
    simp [blockConnection, hne, hne2, ht]

theorem entry_glueAB_BB (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (hax1 : ∀ k, ax (3 ^ m + k) = ax k)
    (hax2 : ∀ k, ax (3 ^ (m + 1) + k) = ax k) (x x' : Pt m)
    (hx : x.1.1 < 2 ^ m) (hy : x.1.2 < 2 ^ m) :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyB m x) (copyB m x') =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiAB m (copyB m x)) (psiAB m (copyB m x')) := by
  by_cases hxx : x = x'
  · subst hxx
    simp [blockConnection, degree_psiAB_B m x hx hy]
  · have hne : copyB m x ≠ copyB m x' := fun h => hxx (copyB_injective m h)
    have hne2 : psiAB m (copyB m x) ≠ psiAB m (copyB m x') := by
      intro h
      rw [psiAB_copyB, psiAB_copyB] at h
      exact hxx (copyA_injective m (copyB_injective (m + 1) h))
    have ht := transport_psiAB_BB m θ ax hax1 hax2 x x' hxx
    simp [blockConnection, hne, hne2, ht]

/-! ### Entries between the two sides -/

theorem not_adj_A_B (m : ℕ) (x x' : Pt m) (hxX : x.1 ≠ (2 ^ m, 0))
    (hxY : x.1 ≠ (0, 2 ^ m)) (hx'0 : x'.1 ≠ (0, 0)) :
    ¬ ptAdj (m + 1) (copyA m x) (copyB m x') := by
  intro h
  have hjA : (copyB m x').1 ∉ vertexOrder m := by
    intro hmem
    have hsum := vertexOrder_sum_le m _ hmem
    have hsum' : x'.1.1 + 1 * 2 ^ m + (x'.1.2 + 0 * 2 ^ m) ≤ 2 ^ m := hsum
    apply hx'0
    exact Prod.ext (by change x'.1.1 = 0; omega)
      (by change x'.1.2 = 0; omega)
  rcases ptAdj_boundary_copyA m (copyA m x) (copyB m x') h
      (List.mem_toFinset.mp x.2) hjA with hb | hb
  · exact hxX hb
  · exact hxY hb

theorem entry_glueAB_AB (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (x x' : Pt m)
    (hx1 : 1 ≤ x.1.1) (hxX : x.1 ≠ (2 ^ m, 0)) (hx'0 : x'.1 ≠ (0, 0))
    (hij : copyA m x ≠ copyB m x') :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyA m x) (copyB m x') =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiAB m (copyA m x)) (psiAB m (copyB m x')) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hxY : x.1 ≠ (0, 2 ^ m) := by
    intro h
    have e : x.1.1 = 0 := congrArg Prod.fst h
    omega
  have hX' : (copyB m x).1 ≠ (2 ^ (m + 1), 0) := by
    intro h
    have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.fst h
    have e2 : x.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd h
    apply hxX
    exact Prod.ext (by change x.1.1 = 2 ^ m; omega)
      (by change x.1.2 = 0; omega)
  have hY' : (copyB m x).1 ≠ (0, 2 ^ (m + 1)) := by
    intro h
    have e1 : x.1.1 + 1 * 2 ^ m = 0 := congrArg Prod.fst h
    omega
  have hij2 : copyA (m + 1) (copyB m x) ≠ copyB (m + 1) (copyA m x') := fun h =>
    hX' (eq_corner_of_copyA_eq_copyB (m + 1) _ _ h)
  have hz1 := pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
    (levelOrientation (m + 1)) _ _ hij (not_adj_A_B m x x' hxX hxY hx'0)
  have hz2 := pointBlockTransport_eq_zero_of_not_adj (m + 1 + 1) θ ax
    (levelOrientation (m + 1 + 1)) _ _ hij2
    (not_adj_A_B (m + 1) (copyB m x) (copyA m x') hX' hY' hx'0)
  rw [psiAB_copyA, psiAB_copyB]
  simp [blockConnection, hij, hij2, hz1, hz2]

theorem entry_glueAB_BA (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (x x' : Pt m)
    (hx1 : 1 ≤ x.1.1) (hxX : x.1 ≠ (2 ^ m, 0)) (hx'0 : x'.1 ≠ (0, 0))
    (hij : copyB m x' ≠ copyA m x) :
    blockConnection (pointBlockDegree (m + 1))
        (pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1)))
        (copyB m x') (copyA m x) =
      blockConnection (pointBlockDegree (m + 1 + 1))
        (pointBlockTransport (m + 1 + 1) θ ax (levelOrientation (m + 1 + 1)))
        (psiAB m (copyB m x')) (psiAB m (copyA m x)) := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [pow_succ]
    ring
  have hxY : x.1 ≠ (0, 2 ^ m) := by
    intro h
    have e : x.1.1 = 0 := congrArg Prod.fst h
    omega
  have hX' : (copyB m x).1 ≠ (2 ^ (m + 1), 0) := by
    intro h
    have e1 : x.1.1 + 1 * 2 ^ m = 2 ^ (m + 1) := congrArg Prod.fst h
    have e2 : x.1.2 + 0 * 2 ^ m = 0 := congrArg Prod.snd h
    apply hxX
    exact Prod.ext (by change x.1.1 = 2 ^ m; omega)
      (by change x.1.2 = 0; omega)
  have hY' : (copyB m x).1 ≠ (0, 2 ^ (m + 1)) := by
    intro h
    have e1 : x.1.1 + 1 * 2 ^ m = 0 := congrArg Prod.fst h
    omega
  have hij2 : copyB (m + 1) (copyA m x') ≠ copyA (m + 1) (copyB m x) := fun h =>
    hX' (eq_corner_of_copyA_eq_copyB (m + 1) _ _ h.symm)
  have hz1 := pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
    (levelOrientation (m + 1)) _ _ hij
    (fun h => not_adj_A_B m x x' hxX hxY hx'0 (ptAdj_symm h))
  have hz2 := pointBlockTransport_eq_zero_of_not_adj (m + 1 + 1) θ ax
    (levelOrientation (m + 1 + 1)) _ _ hij2
    (fun h => not_adj_A_B (m + 1) (copyB m x) (copyA m x') hX' hY' hx'0
      (ptAdj_symm h))
  rw [psiAB_copyA, psiAB_copyB]
  simp [blockConnection, hij, hij2, hz1, hz2]

end GeneralFieldTheory
