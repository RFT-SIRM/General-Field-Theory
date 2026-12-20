import GeneralFieldTheory.NearCorners

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

theorem vIdx_lt_length' {m : ℕ} {p : Point} (hp : p ∈ vertexOrder m) :
    vIdx m p < (vertexOrder m).length := by
  unfold vIdx
  first
    | exact List.idxOf_lt_length_iff.2 hp
    | exact List.idxOf_lt_length hp
    | exact List.idxOf_lt_length_of_mem hp

/-- The glue vertex of copy B comes before every other vertex of copy B. -/
theorem vIdx_glueB_lt {m : ℕ} {q : Point} (hq : q ∈ vertexOrder m)
    (hq0 : q ≠ (0, 0)) :
    vIdx (m + 1) (shiftPoint (2 ^ m) 1 0 (0, 0)) <
      vIdx (m + 1) (shiftPoint (2 ^ m) 1 0 q) := by
  have hg : shiftPoint (2 ^ m) 1 0 ((0, 0) : Point) = ((2 ^ m, 0) : Point) := by
    apply Prod.ext
    · change 0 + 1 * 2 ^ m = 2 ^ m
      omega
    · change 0 + 0 * 2 ^ m = 0
      omega
  rw [hg, vIdx_succ_of_mem (xcorner_mem_vertexOrder m), vIdx_succ_B hq hq0]
  have := vIdx_lt_length' (xcorner_mem_vertexOrder m)
  omega

/-- Copy B preserves the order of vertex indices on all pairs, glue vertex included. -/
theorem levelOrientation_copyB_iff (m : ℕ) (p q : Pt m) (hpq : p ≠ q) :
    levelOrientation (m + 1) (copyB m p).1 (copyB m q).1 ↔
      levelOrientation m p.1 q.1 := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  have hq : q.1 ∈ vertexOrder m := List.mem_toFinset.mp q.2
  unfold levelOrientation
  change vIdx (m + 1) (shiftPoint (2 ^ m) 1 0 p.1) ≤
      vIdx (m + 1) (shiftPoint (2 ^ m) 1 0 q.1) ↔
    vIdx m p.1 ≤ vIdx m q.1
  by_cases p0 : p.1 = (0, 0)
  · have q0 : q.1 ≠ (0, 0) := fun h => hpq (Subtype.ext (p0.trans h.symm))
    have hlt := vIdx_glueB_lt hq q0
    have hq' := vIdx_pos_of_ne (m := m) q0
    rw [p0, vIdx_origin]
    constructor
    · intro _
      exact Nat.zero_le _
    · intro _
      exact Nat.le_of_lt hlt
  · by_cases q0 : q.1 = (0, 0)
    · have hlt := vIdx_glueB_lt hp p0
      have hp' := vIdx_pos_of_ne (m := m) p0
      rw [q0, vIdx_origin]
      constructor
      · intro h
        exfalso
        omega
      · intro h
        exfalso
        omega
    · exact (vIdx_succ_B_le_iff m ⟨p.1, hp, p0⟩ ⟨q.1, hq, q0⟩).symm

/--
Between distinct points of copy B (the glue vertex included), the transport
block at level `m + 1` equals the one at level `m`.
-/
theorem pointBlockTransport_copyB_ext
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (hax : ∀ k, ax (3 ^ m + k) = ax k)
    (p q : Pt m) (hpq : p ≠ q) :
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
    have hO := levelOrientation_copyB_iff m p q hpq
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

end GeneralFieldTheory
