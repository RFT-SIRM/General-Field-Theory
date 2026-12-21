import GeneralFieldTheory.GlueABLocal

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- The corner `(0, 2^m)` of `SG(m)` as a point. -/
def cornerY (m : ℕ) : Pt m :=
  ⟨(0, 2 ^ m), List.mem_toFinset.mpr (ycorner_mem_vertexOrder m)⟩

/-- The glue vertex of copy C comes before every other non-glue vertex of copy C. -/
theorem vIdx_glueC_lt {m : ℕ} {q : Point} (hq : q ∈ vertexOrder m)
    (hq0 : q ≠ (0, 0)) (hqX : q ≠ (2 ^ m, 0)) :
    vIdx (m + 1) (shiftPoint (2 ^ m) 0 1 (0, 0)) <
      vIdx (m + 1) (shiftPoint (2 ^ m) 0 1 q) := by
  have hg : shiftPoint (2 ^ m) 0 1 ((0, 0) : Point) = ((0, 2 ^ m) : Point) := by
    apply Prod.ext
    · change 0 + 0 * 2 ^ m = 0
      omega
    · change 0 + 1 * 2 ^ m = 2 ^ m
      omega
  rw [hg, vIdx_succ_of_mem (ycorner_mem_vertexOrder m), vIdx_succ_C hq hq0 hqX]
  have := vIdx_lt_length' (ycorner_mem_vertexOrder m)
  omega

/-- Copy C preserves the vertex order on all pairs avoiding the corner `(2^m, 0)`. -/
theorem levelOrientation_copyC_iff (m : ℕ) (p q : Pt m) (hpq : p ≠ q)
    (hpX : p.1 ≠ (2 ^ m, 0)) (hqX : q.1 ≠ (2 ^ m, 0)) :
    levelOrientation (m + 1) (copyC m p).1 (copyC m q).1 ↔
      levelOrientation m p.1 q.1 := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  have hq : q.1 ∈ vertexOrder m := List.mem_toFinset.mp q.2
  unfold levelOrientation
  change vIdx (m + 1) (shiftPoint (2 ^ m) 0 1 p.1) ≤
      vIdx (m + 1) (shiftPoint (2 ^ m) 0 1 q.1) ↔
    vIdx m p.1 ≤ vIdx m q.1
  by_cases p0 : p.1 = (0, 0)
  · have q0 : q.1 ≠ (0, 0) := fun h => hpq (Subtype.ext (p0.trans h.symm))
    have hlt := vIdx_glueC_lt hq q0 hqX
    rw [p0, vIdx_origin]
    constructor
    · intro _
      exact Nat.zero_le _
    · intro _
      exact Nat.le_of_lt hlt
  · by_cases q0 : q.1 = (0, 0)
    · have hlt := vIdx_glueC_lt hp p0 hpX
      have hp' := vIdx_pos_of_ne (m := m) p0
      rw [q0, vIdx_origin]
      constructor
      · intro h
        exfalso
        omega
      · intro h
        exfalso
        omega
    · exact (vIdx_succ_C_le_iff m ⟨p.1, hp, p0, hpX⟩ ⟨q.1, hq, q0, hqX⟩).symm

/--
Between distinct points of copy C other than the corner `(2^m, 0)`, the glue
vertex `(0, 0)` included, the transport block at level `m + 1` equals the one at
level `m`.
-/
theorem pointBlockTransport_copyC_ext
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (hax : ∀ k, ax (2 * 3 ^ m + k) = ax k)
    (p q : Pt m) (hpq : p ≠ q) (hpX : p.1 ≠ (2 ^ m, 0))
    (hqX : q.1 ≠ (2 ^ m, 0)) :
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
    have hO := levelOrientation_copyC_iff m p q hpq hpX hqX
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

/-- The corner `(0, 2^m)` has degree two at every level. -/
theorem pdeg_cornerY_two (m : ℕ) : pdeg m ((0, 2 ^ m) : Point) = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hp : ((0, 2 ^ m) : Point) ∈ vertexOrder m :=
        ycorner_mem_vertexOrder m
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hp0 : ((0, 2 ^ m) : Point) ≠ (0, 0) := by
        intro h
        have hy := congrArg Prod.snd h
        change 2 ^ m = 0 at hy
        omega
      have hpX : ((0, 2 ^ m) : Point) ≠ ((2 ^ m, 0) : Point) := by
        intro h
        have hx := congrArg Prod.fst h
        change 0 = 2 ^ m at hx
        omega
      have hshift : ((0, 2 ^ (m + 1)) : Point) =
          shiftPoint (2 ^ m) 0 1 ((0, 2 ^ m) : Point) := by
        have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by
          rw [pow_succ]
          ring
        apply Prod.ext
        · change 0 = 0 + 0 * 2 ^ m
          omega
        · change 2 ^ (m + 1) = 2 ^ m + 1 * 2 ^ m
          omega
      calc
        pdeg (m + 1) ((0, 2 ^ (m + 1)) : Point) =
            pdeg (m + 1) (shiftPoint (2 ^ m) 0 1 ((0, 2 ^ m) : Point)) := by
              rw [hshift]
        _ = pdeg m ((0, 2 ^ m) : Point) :=
          pdeg_succ_C_local m hp hp0 hpX
        _ = 2 := ih

/-- The glue vertex of copies A and C has degree four at every level. -/
theorem pdeg_glueAC (m : ℕ) : pdeg (m + 1) ((0, 2 ^ m) : Point) = 4 := by
  have h := pdeg_succ m ((0, 2 ^ m) : Point)
  have h1 : pdeg m ((0, 2 ^ m) : Point) = 2 := pdeg_cornerY_two m
  have h2 : pdeg m ((0, 0) : Point) = 2 := pdeg_cornerO_two m
  have c1 := ycorner_mem_vertexOrder m
  have c2 := origin_mem_vertexOrder m
  have c3 : ¬ (2 ^ m ≤ 0) := by
    have := Nat.two_pow_pos m
    omega
  simp [List.mem_toFinset, c1, c2, c3, h1, h2] at h
  omega

end GeneralFieldTheory
