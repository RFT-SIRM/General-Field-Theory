import GeneralFieldTheory.ConcreteMoments
import GeneralFieldTheory.ThirdMoments
import GeneralFieldTheory.GasketTriangleGeometry
import EvgenyTheorem.PairUnit

namespace GeneralFieldTheory

open Matrix
open EvgenyTheorem

/-- Trace of a Pauli-axis rotation is independent of the selected axis. -/
theorem trace_axisRotation (a : Axis) (θ : ℝ) :
    Matrix.trace (axisRotation a θ) =
      2 * Complex.ofReal (Real.cos (θ / 2)) := by
  fin_cases a <;>
    simp [axisRotation, axisPauli, su2Rotation, Matrix.trace_fin_two,
      pauliX, pauliY, pauliZ] <;> ring

/-- Taking the adjoint does not change the trace of an axis rotation. -/
theorem trace_axisRotation_conjTranspose (a : Axis) (θ : ℝ) :
    Matrix.trace ((axisRotation a θ)ᴴ) =
      2 * Complex.ofReal (Real.cos (θ / 2)) := by
  rw [Matrix.trace_conjTranspose, trace_axisRotation]
  generalize Real.cos (θ / 2) = c
  simp [Complex.star_def, Complex.conj_ofReal] <;> ring

/-- Lexicographically ordered edge used by the upstream point operator. -/
def sortedPointEdge (p q : Point) : Point × Point :=
  if p ≤ q then (p, q) else (q, p)

/-- A stored flux edge, whichever direction it is traversed, is stored in sorted order. -/
theorem sortedPointEdge_mem_of_fluxPair
    {m : ℕ} {p q : Point} (hpq : p ≠ q)
    (hflux : IsFluxPair m p q) :
    sortedPointEdge p q ∈ fluxEdges m := by
  rcases hflux with hpqFlux | hqpFlux
  · have hle := fluxEdges_le hpqFlux
    change p ≤ q at hle
    simpa [sortedPointEdge, hle] using hpqFlux
  · have hle := fluxEdges_le hqpFlux
    change q ≤ p at hle
    have hnot : ¬ p ≤ q := by
      intro h
      exact hpq (le_antisymm h hle)
    simpa [sortedPointEdge, hnot] using hqpFlux

/-- If the unordered pair is a flux edge, its sorted representative is one of the stored edges. -/
theorem sortedPointEdge_not_mem_of_not_fluxPair
    {m : ℕ} {p q : Point}
    (hflux : ¬ IsFluxPair m p q) :
    sortedPointEdge p q ∉ fluxEdges m := by
  intro he
  apply hflux
  by_cases hle : p ≤ q
  · left
    simpa [sortedPointEdge, hle] using he
  · right
    simpa [sortedPointEdge, hle] using he

/--
On an adjacent pair, the positive transport block is the selected edge
unitary in the chosen vertex orientation, or its adjoint in the reverse
orientation. This removes the minus sign used by the operator entry.
-/
theorem pointBlockTransport_edge_rep
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (p q : Pt m) (hpq : p.1 ≠ q.1)
    (hE : EdgeB m p.1.1 p.1.2 q.1.1 q.1.2 = true) :
    pointBlockTransport m θ ax o p q =
      if o p.1 q.1 then
        edgeUnitaryWithAxis m θ ax (sortedPointEdge p.1 q.1)
      else
        (edgeUnitaryWithAxis m θ ax (sortedPointEdge p.1 q.1))ᴴ := by
  ext i j
  change -(pHeO m θ ax o p.1 q.1 i j) = _
  rw [pHeO_edge_eq m θ ax o hpq hE i j]
  by_cases horient : o p.1 q.1 <;>
    simp [sortedPointEdge, horient]

/-- On an adjacent non-flux pair the positive transport block is the identity. -/
theorem pointBlockTransport_eq_one_of_not_fluxPair
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (p q : Pt m) (hpq : p.1 ≠ q.1)
    (hE : EdgeB m p.1.1 p.1.2 q.1.1 q.1.2 = true)
    (hflux : ¬ IsFluxPair m p.1 q.1) :
    pointBlockTransport m θ ax o p q = 1 := by
  have hsorted :
      sortedPointEdge p.1 q.1 ∉ fluxEdges m :=
    sortedPointEdge_not_mem_of_not_fluxPair hflux
  have hE1 :
      edgeUnitaryWithAxis m θ ax (sortedPointEdge p.1 q.1) = 1 := by
    unfold edgeUnitaryWithAxis
    exact if_neg hsorted
  rw [pointBlockTransport_edge_rep m θ ax o p q hpq hE]
  by_cases horient : o p.1 q.1
  · rw [if_pos horient, hE1]
  · rw [if_neg horient, hE1, Matrix.conjTranspose_one]

/-- An off-graph pair has zero transport block. -/
theorem pointBlockTransport_eq_zero_of_not_edge
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (p q : Pt m) (hpq : p.1 ≠ q.1)
    (hE : EdgeB m p.1.1 p.1.2 q.1.1 q.1.2 ≠ true) :
    pointBlockTransport m θ ax o p q = 0 := by
  ext i j
  change -pHeO m θ ax o p.1 q.1 i j = 0
  exact neg_eq_zero.mpr
    (pHeO_zero_of_not_edge m θ ax o hpq hE i j)

/--
For a flux edge, the trace of its positive transport block is independent
of the axis assignment. The two possible orientations give a rotation or
its adjoint, and both have the same trace.
-/
theorem pointBlockTransport_trace_eq_of_fluxPair
    (m : ℕ) (θ : ℝ) (ax₁ ax₂ : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (p q : Pt m) (hpq : p.1 ≠ q.1)
    (hE : EdgeB m p.1.1 p.1.2 q.1.1 q.1.2 = true)
    (hflux : IsFluxPair m p.1 q.1) :
    Matrix.trace (pointBlockTransport m θ ax₁ o p q) =
      Matrix.trace (pointBlockTransport m θ ax₂ o p q) := by
  have hsorted := sortedPointEdge_mem_of_fluxPair hpq hflux
  have hE₁ :
      edgeUnitaryWithAxis m θ ax₁ (sortedPointEdge p.1 q.1) =
        axisRotation (ax₁ (fluxIndex m (sortedPointEdge p.1 q.1))) θ := by
    unfold edgeUnitaryWithAxis
    exact if_pos hsorted
  have hE₂ :
      edgeUnitaryWithAxis m θ ax₂ (sortedPointEdge p.1 q.1) =
        axisRotation (ax₂ (fluxIndex m (sortedPointEdge p.1 q.1))) θ := by
    unfold edgeUnitaryWithAxis
    exact if_pos hsorted
  rw [pointBlockTransport_edge_rep m θ ax₁ o p q hpq hE,
      pointBlockTransport_edge_rep m θ ax₂ o p q hpq hE]
  by_cases horient : o p.1 q.1
  · rw [if_pos horient, if_pos horient, hE₁, hE₂,
      trace_axisRotation, trace_axisRotation]
  · rw [if_neg horient, if_neg horient, hE₁, hE₂,
      trace_axisRotation_conjTranspose, trace_axisRotation_conjTranspose]

/--
The holonomy trace around any triangle of the pinned gasket graph is
independent of the axis assignment. The geometry theorem rules out two
flux edges; every other edge carries the identity transport.
-/
theorem pointBlockTransport_triangle_trace_eq
    (m : ℕ) (θ : ℝ) (ax₁ ax₂ : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (p q r : Pt m)
    (hpq : p.1 ≠ q.1) (hqr : q.1 ≠ r.1) (hrp : r.1 ≠ p.1)
    (hE_pq : EdgeB m p.1.1 p.1.2 q.1.1 q.1.2 = true)
    (hE_qr : EdgeB m q.1.1 q.1.2 r.1.1 r.1.2 = true)
    (hE_rp : EdgeB m r.1.1 r.1.2 p.1.1 p.1.2 = true) :
    Matrix.trace
      (pointBlockTransport m θ ax₁ o p q *
        pointBlockTransport m θ ax₁ o q r *
        pointBlockTransport m θ ax₁ o r p) =
    Matrix.trace
      (pointBlockTransport m θ ax₂ o p q *
        pointBlockTransport m θ ax₂ o q r *
        pointBlockTransport m θ ax₂ o r p) := by
  have hgeometry :=
    no_two_flux_pairs_in_triangle
      (p := p.1) (q := q.1) (r := r.1)
      hE_pq hE_qr hE_rp hpq hqr hrp
  by_cases hpqFlux : IsFluxPair m p.1 q.1
  · have hqrNoFlux : ¬ IsFluxPair m q.1 r.1 := by
      intro h
      exact hgeometry (Or.inl ⟨hpqFlux, h⟩)
    have hrpNoFlux : ¬ IsFluxPair m r.1 p.1 := by
      intro h
      exact hgeometry (Or.inr (Or.inr ⟨h, hpqFlux⟩))
    rw [pointBlockTransport_eq_one_of_not_fluxPair
          m θ ax₁ o q r hqr hE_qr hqrNoFlux,
        pointBlockTransport_eq_one_of_not_fluxPair
          m θ ax₁ o r p hrp hE_rp hrpNoFlux,
        pointBlockTransport_eq_one_of_not_fluxPair
          m θ ax₂ o q r hqr hE_qr hqrNoFlux,
        pointBlockTransport_eq_one_of_not_fluxPair
          m θ ax₂ o r p hrp hE_rp hrpNoFlux]
    simp only [Matrix.mul_one, Matrix.one_mul]
    exact pointBlockTransport_trace_eq_of_fluxPair
      m θ ax₁ ax₂ o p q hpq hE_pq hpqFlux
  · by_cases hqrFlux : IsFluxPair m q.1 r.1
    · have hrpNoFlux : ¬ IsFluxPair m r.1 p.1 := by
        intro h
        exact hgeometry (Or.inr (Or.inl ⟨hqrFlux, h⟩))
      have hpqNoFlux : ¬ IsFluxPair m p.1 q.1 := by
        intro h
        exact hgeometry (Or.inl ⟨h, hqrFlux⟩)
      rw [pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₁ o p q hpq hE_pq hpqNoFlux,
          pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₁ o r p hrp hE_rp hrpNoFlux,
          pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₂ o p q hpq hE_pq hpqNoFlux,
          pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₂ o r p hrp hE_rp hrpNoFlux]
      simp only [Matrix.mul_one, Matrix.one_mul]
      exact pointBlockTransport_trace_eq_of_fluxPair
        m θ ax₁ ax₂ o q r hqr hE_qr hqrFlux
    · by_cases hrpFlux : IsFluxPair m r.1 p.1
      · have hpqNoFlux : ¬ IsFluxPair m p.1 q.1 := by
          intro h
          exact hgeometry (Or.inr (Or.inr ⟨hrpFlux, h⟩))
        have hqrNoFlux : ¬ IsFluxPair m q.1 r.1 := by
          intro h
          exact hgeometry (Or.inr (Or.inl ⟨h, hrpFlux⟩))
        rw [pointBlockTransport_eq_one_of_not_fluxPair
              m θ ax₁ o p q hpq hE_pq hpqNoFlux,
            pointBlockTransport_eq_one_of_not_fluxPair
              m θ ax₁ o q r hqr hE_qr hqrNoFlux,
            pointBlockTransport_eq_one_of_not_fluxPair
              m θ ax₂ o p q hpq hE_pq hpqNoFlux,
            pointBlockTransport_eq_one_of_not_fluxPair
              m θ ax₂ o q r hqr hE_qr hqrNoFlux]
        simp only [Matrix.one_mul, Matrix.mul_one]
        exact pointBlockTransport_trace_eq_of_fluxPair
          m θ ax₁ ax₂ o r p hrp hE_rp hrpFlux
      · have hpqIdentity :=
          pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₁ o p q hpq hE_pq hpqFlux
        have hqrIdentity :=
          pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₁ o q r hqr hE_qr hqrFlux
        have hrpIdentity :=
          pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₁ o r p hrp hE_rp hrpFlux
        have hpqIdentity' :=
          pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₂ o p q hpq hE_pq hpqFlux
        have hqrIdentity' :=
          pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₂ o q r hqr hE_qr hqrFlux
        have hrpIdentity' :=
          pointBlockTransport_eq_one_of_not_fluxPair
            m θ ax₂ o r p hrp hE_rp hrpFlux
        rw [hpqIdentity, hqrIdentity, hrpIdentity,
            hpqIdentity', hqrIdentity', hrpIdentity']

/-- The cube of a block matrix flattens to the cube of its flattened matrix. -/
theorem flattenBlocks_cube
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (M : Matrix V V (Matrix S S ℂ)) :
    flattenBlocks (M * M * M) =
      flattenBlocks M * flattenBlocks M * flattenBlocks M := by
  rw [flattenBlocks_mul, flattenBlocks_mul]

/-- A third block trace moment passes through flattening unchanged. -/
theorem flattened_thirdMoment_eq
    {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    (degree : V → ℂ)
    (U W : V → V → Matrix S S ℂ)
    (hreverse : ∀ v w, v ≠ w →
      U v w * U w v = W v w * W w v)
    (htriangle : ∀ v u w, v ≠ u → u ≠ w → w ≠ v →
      Matrix.trace (U v u * U u w * U w v) =
      Matrix.trace (W v u * W u w * W w v)) :
    Matrix.trace
      (flattenBlocks (blockConnection degree U) *
        flattenBlocks (blockConnection degree U) *
        flattenBlocks (blockConnection degree U)) =
    Matrix.trace
      (flattenBlocks (blockConnection degree W) *
        flattenBlocks (blockConnection degree W) *
        flattenBlocks (blockConnection degree W)) := by
  rw [← flattenBlocks_cube, ← flattenBlocks_cube]
  rw [trace_flattenBlocks_eq_blockTrace, trace_flattenBlocks_eq_blockTrace]
  exact blockConnection_thirdMoment_eq_of_reverseProducts_and_triangleHolonomies
    degree U W hreverse htriangle

/-- The concrete point-model third trace follows from the generic block theorem. -/
theorem pOpO_trace_cube_axis_independent
    (m : ℕ) (θ : ℝ) (ax₁ ax₂ : ℕ → Axis)
    (o : Point → Point → Prop) [DecidableRel o]
    (hanti : OAnti m o) :
    Matrix.trace
      (pOpO m θ ax₁ o * pOpO m θ ax₁ o * pOpO m θ ax₁ o) =
    Matrix.trace
      (pOpO m θ ax₂ o * pOpO m θ ax₂ o * pOpO m θ ax₂ o) := by
  have hreverse := pointBlockTransport_reverse_products_eq
    m θ ax₁ ax₂ o hanti
  have htriangle :
      ∀ v u w : Pt m, v ≠ u → u ≠ w → w ≠ v →
        Matrix.trace
          (pointBlockTransport m θ ax₁ o v u *
            pointBlockTransport m θ ax₁ o u w *
            pointBlockTransport m θ ax₁ o w v) =
        Matrix.trace
          (pointBlockTransport m θ ax₂ o v u *
            pointBlockTransport m θ ax₂ o u w *
            pointBlockTransport m θ ax₂ o w v) := by
    intro v u w hvu huw hwv
    have hcoord_vu : v.1 ≠ u.1 := fun h => hvu (Subtype.ext h)
    have hcoord_uw : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
    have hcoord_wv : w.1 ≠ v.1 := fun h => hwv (Subtype.ext h)
    by_cases hE_vu : EdgeB m v.1.1 v.1.2 u.1.1 u.1.2 = true
    · by_cases hE_uw : EdgeB m u.1.1 u.1.2 w.1.1 w.1.2 = true
      · by_cases hE_wv : EdgeB m w.1.1 w.1.2 v.1.1 v.1.2 = true
        · exact pointBlockTransport_triangle_trace_eq
            m θ ax₁ ax₂ o v u w
            hcoord_vu hcoord_uw hcoord_wv hE_vu hE_uw hE_wv
        · have hzero₁ :=
            pointBlockTransport_eq_zero_of_not_edge
              m θ ax₁ o w v hcoord_wv hE_wv
          have hzero₂ :=
            pointBlockTransport_eq_zero_of_not_edge
              m θ ax₂ o w v hcoord_wv hE_wv
          simp [hzero₁, hzero₂]
      · have hzero₁ :=
          pointBlockTransport_eq_zero_of_not_edge
            m θ ax₁ o u w hcoord_uw hE_uw
        have hzero₂ :=
          pointBlockTransport_eq_zero_of_not_edge
            m θ ax₂ o u w hcoord_uw hE_uw
        simp [hzero₁, hzero₂]
    · have hzero₁ :=
        pointBlockTransport_eq_zero_of_not_edge
          m θ ax₁ o v u hcoord_vu hE_vu
      have hzero₂ :=
        pointBlockTransport_eq_zero_of_not_edge
          m θ ax₂ o v u hcoord_vu hE_vu
      simp [hzero₁, hzero₂]
  rw [pOpO_eq_flattenBlocks_blockConnection m θ ax₁ o,
      pOpO_eq_flattenBlocks_blockConnection m θ ax₂ o]
  exact flattened_thirdMoment_eq
    (pointBlockDegree m)
    (pointBlockTransport m θ ax₁ o)
    (pointBlockTransport m θ ax₂ o)
    hreverse htriangle

/-- Reindexing a third matrix moment preserves its trace. -/
theorem trace_cube_reindex
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) :
    Matrix.trace (M * M * M) =
      Matrix.trace
        ((M.submatrix e e) * (M.submatrix e e) * (M.submatrix e e)) := by
  rw [trace_reindex e (M * M * M)]
  simp only [Matrix.submatrix_mul_equiv]

/-- Transfer the third trace moment from Hilbert indices to point indices. -/
theorem connectionOperatorWithAxis_trace_cube_eq_point
    (m : ℕ) (θ : ℝ) (ax : ℕ → Axis) :
    Matrix.trace
        (connectionOperatorWithAxis m θ ax *
          connectionOperatorWithAxis m θ ax *
          connectionOperatorWithAxis m θ ax) =
      Matrix.trace (pOp m θ ax * pOp m θ ax * pOp m θ ax) := by
  rw [connOp_eq_submatrix m θ ax]
  exact (trace_cube_reindex (eqPtC m) (pOp m θ ax)).symm

/-- The concrete third trace moment is independent of the axis assignment. -/
theorem connectionOperatorWithAxis_third_trace_eq
    (m : ℕ) (θ : ℝ) :
    Matrix.trace (HC m θ * HC m θ * HC m θ) =
      Matrix.trace (HCprime m θ * HCprime m θ * HCprime m θ) := by
  unfold HC HCprime
  rw [connectionOperatorWithAxis_trace_cube_eq_point m θ faceAxis,
      connectionOperatorWithAxis_trace_cube_eq_point m θ (fun _ => 2),
      pOp_eq_pOpO m θ faceAxis,
      pOp_eq_pOpO m θ (fun _ => 2)]
  exact pOpO_trace_cube_axis_independent
    m θ faceAxis (fun _ => 2) (levelOrientation m) (levelOrientation_anti m)

/-- Third trace defect of the concrete SU(2) gasket operator and its control. -/
noncomputable def concreteThirdMomentDefect (m : ℕ) (θ : ℝ) : ℂ :=
  Matrix.trace (HC m θ * HC m θ * HC m θ) -
    Matrix.trace (HCprime m θ * HCprime m θ * HCprime m θ)

/-- The third trace defect vanishes at every level and angle. -/
theorem concreteThirdMomentDefect_eq_zero (m : ℕ) (θ : ℝ) :
    concreteThirdMomentDefect m θ = 0 := by
  unfold concreteThirdMomentDefect
  exact sub_eq_zero.mpr (connectionOperatorWithAxis_third_trace_eq m θ)

end GeneralFieldTheory
