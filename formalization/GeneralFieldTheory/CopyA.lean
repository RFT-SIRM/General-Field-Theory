import GeneralFieldTheory.BallReach
import GeneralFieldTheory.ConcreteLocalDefect
import GeneralFieldTheory.ConcreteThirdMoment

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- Adjacency of points of `SG(m)`. -/
def ptAdj (m : ℕ) (p q : Pt m) : Prop :=
  EdgeB m p.1.1 p.1.2 q.1.1 q.1.2 = true

theorem ptAdj_symm {m : ℕ} {p q : Pt m} (h : ptAdj m p q) : ptAdj m q p := by
  unfold ptAdj at h ⊢
  exact (EdgeB_symm m _ _ _ _).trans h

/-- Transport blocks vanish between distinct non-adjacent points. -/
theorem pointBlockTransport_eq_zero_of_not_adj
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (p q : Pt m) (hpq : p ≠ q) (hna : ¬ ptAdj m p q) :
    pointBlockTransport m θ ax o p q = 0 := by
  ext i j
  have hcoord : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  have hz := pHeO_zero_of_not_edge m θ ax o hcoord hna i j
  simp [pointBlockTransport, pHeO_spinBlock, hz]

/-- The support of the block connection lies on the diagonal or on edges. -/
theorem blockConnection_support_ptAdj
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o] (i j : Pt m)
    (h : blockConnection (pointBlockDegree m)
      (pointBlockTransport m θ ax o) i j ≠ 0) :
    i = j ∨ ptAdj m i j := by
  by_cases hij : i = j
  · exact Or.inl hij
  · right
    by_contra hna
    apply h
    have hz := pointBlockTransport_eq_zero_of_not_adj m θ ax o i j hij hna
    simp [blockConnection, hij, hz]

/-- The inclusion of `SG(m)` into `SG(m+1)` as the first recursive copy. -/
def copyA (m : ℕ) (p : Pt m) : Pt (m + 1) :=
  ⟨p.1, V_subset_succ m p.2⟩

theorem copyA_injective (m : ℕ) : Function.Injective (copyA m) := by
  intro p q h
  have h' : (copyA m p).1 = (copyA m q).1 := congrArg Subtype.val h
  exact Subtype.ext h'

theorem ptAdj_copyA_iff (m : ℕ) (p q : Pt m) :
    ptAdj (m + 1) (copyA m p) (copyA m q) ↔ ptAdj m p q := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  have hq : q.1 ∈ vertexOrder m := List.mem_toFinset.mp q.2
  have h := EdgeB_copyA hp hq
  unfold ptAdj
  change EdgeB (m + 1) p.1.1 p.1.2 q.1.1 q.1.2 = true ↔ _
  rw [h]

/-- Flux edges inside copy A keep their membership and their index. -/
theorem edgeUnitaryWithAxis_succ_A_pair
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) {c d : Point}
    (hc : c ∈ vertexOrder m) (hd : d ∈ vertexOrder m) (hcd : c ≠ d) :
    edgeUnitaryWithAxis (m + 1) θ ax (c, d) =
      edgeUnitaryWithAxis m θ ax (c, d) := by
  unfold edgeUnitaryWithAxis
  by_cases hmem : (c, d) ∈ fluxEdges m
  · have hmem' : (c, d) ∈ fluxEdges (m + 1) :=
      (shiftA_mem_fluxEdges_succ_iff hc hd hcd).2 hmem
    rw [if_pos hmem', if_pos hmem, fluxIndex_succ_A hmem]
  · have hmem' : (c, d) ∉ fluxEdges (m + 1) := fun h =>
      hmem ((shiftA_mem_fluxEdges_succ_iff hc hd hcd).1 h)
    rw [if_neg hmem', if_neg hmem]

theorem edgeUnitaryWithAxis_succ_A
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) {a b : Point}
    (ha : a ∈ vertexOrder m) (hb : b ∈ vertexOrder m) (hab : a ≠ b) :
    edgeUnitaryWithAxis (m + 1) θ ax (sortedPointEdge a b) =
      edgeUnitaryWithAxis m θ ax (sortedPointEdge a b) := by
  unfold sortedPointEdge
  by_cases hle : a ≤ b
  · rw [if_pos hle]
    exact edgeUnitaryWithAxis_succ_A_pair m θ ax ha hb hab
  · rw [if_neg hle]
    exact edgeUnitaryWithAxis_succ_A_pair m θ ax hb ha (Ne.symm hab)

/--
Between distinct points of copy A, the transport block at level `m + 1`
equals the transport block at level `m`. Only the degrees at the two glue
points differ.
-/
theorem pointBlockTransport_copyA
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) (p q : Pt m) (hpq : p ≠ q) :
    pointBlockTransport (m + 1) θ ax (levelOrientation (m + 1))
        (copyA m p) (copyA m q) =
      pointBlockTransport m θ ax (levelOrientation m) p q := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  have hq : q.1 ∈ vertexOrder m := List.mem_toFinset.mp q.2
  have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  have hne' : (copyA m p).1 ≠ (copyA m q).1 := hne
  by_cases hE : ptAdj m p q
  · have hE' : ptAdj (m + 1) (copyA m p) (copyA m q) :=
      (ptAdj_copyA_iff m p q).2 hE
    rw [pointBlockTransport_edge_rep (m + 1) θ ax (levelOrientation (m + 1))
        (copyA m p) (copyA m q) hne' hE',
      pointBlockTransport_edge_rep m θ ax (levelOrientation m) p q hne hE]
    have hU : edgeUnitaryWithAxis (m + 1) θ ax
        (sortedPointEdge (copyA m p).1 (copyA m q).1) =
        edgeUnitaryWithAxis m θ ax (sortedPointEdge p.1 q.1) :=
      edgeUnitaryWithAxis_succ_A m θ ax hp hq hne
    have hO : levelOrientation (m + 1) (copyA m p).1 (copyA m q).1 ↔
        levelOrientation m p.1 q.1 :=
      vIdx_order_preserved_on_old_copy m p.1 q.1 hp hq
    by_cases horient : levelOrientation m p.1 q.1
    · rw [if_pos (hO.2 horient), if_pos horient, hU]
    · rw [if_neg (fun h => horient (hO.1 h)), if_neg horient, hU]
  · have hE' : ¬ ptAdj (m + 1) (copyA m p) (copyA m q) := fun h =>
      hE ((ptAdj_copyA_iff m p q).1 h)
    have hpq' : copyA m p ≠ copyA m q := fun h => hpq (copyA_injective m h)
    rw [pointBlockTransport_eq_zero_of_not_adj (m + 1) θ ax
        (levelOrientation (m + 1)) _ _ hpq' hE',
      pointBlockTransport_eq_zero_of_not_adj m θ ax (levelOrientation m)
        p q hpq hE]

/-- Degrees agree on copy A away from the two glue points. -/
theorem pointBlockDegree_copyA
    (m : ℕ) (p : Pt m) (hpX : p.1 ≠ (2 ^ m, 0)) (hpY : p.1 ≠ (0, 2 ^ m)) :
    pointBlockDegree (m + 1) (copyA m p) = pointBlockDegree m p := by
  have hp : p.1 ∈ vertexOrder m := List.mem_toFinset.mp p.2
  unfold pointBlockDegree
  change ((pdeg (m + 1) p.1 : ℕ) : ℂ) = ((pdeg m p.1 : ℕ) : ℂ)
  rw [pdeg_succ_A_local m hp hpX hpY]

end GeneralFieldTheory
