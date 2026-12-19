import EvgenyTheorem.EdgeStep
import EvgenyTheorem.FluxSplit

namespace GeneralFieldTheory

open EvgenyTheorem

/-- The unordered pair of endpoints of one of the pinned gasket flux edges. -/
def IsFluxPair (m : ℕ) (p q : Point) : Prop :=
  (p, q) ∈ fluxEdges m ∨ (q, p) ∈ fluxEdges m

/-- Every stored flux edge is a unit horizontal lattice edge. -/
theorem fluxEdge_mem_shape {m : ℕ} {e : Point × Point}
    (he : e ∈ fluxEdges m) :
    e.1.1 + 1 = e.2.1 ∧ e.1.2 = e.2.2 := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  have horder := flux_edge_order m f hf
  simpa [fluxEdge, horder] using (flux_edge_shape m f hf)

/-- A flux pair is horizontal, in one of its two directions. -/
theorem isFluxPair_shape {m : ℕ} {p q : Point}
    (h : IsFluxPair m p q) :
    (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨
      (q.1 + 1 = p.1 ∧ q.2 = p.2) := by
  rcases h with h | h
  · exact Or.inl (fluxEdge_mem_shape h)
  · exact Or.inr (fluxEdge_mem_shape h)

/--
Two flux edges cannot occur in a triangle of the pinned gasket graph.
Both are horizontal unit edges. The remaining graph edge bounds the
horizontal separation of their endpoints by one, which is incompatible
with three distinct collinear vertices.
-/
private theorem two_flux_pairs_impossible
    {m : ℕ} {p q r : Point}
    (hpq : IsFluxPair m p q)
    (hqr : IsFluxPair m q r)
    (hpr : EdgeB m p.1 p.2 r.1 r.2 = true)
    (hne : p ≠ r) : False := by
  have hdist := EdgeB_dist hpr
  rcases isFluxPair_shape hpq with ⟨hpqx, hpqy⟩ | ⟨hpqx, hpqy⟩
  · rcases isFluxPair_shape hqr with ⟨hqrx, hqry⟩ | ⟨hqrx, hqry⟩
    · omega
    · apply hne
      exact Prod.ext (by omega) (hpqy.trans hqry.symm)
  · rcases isFluxPair_shape hqr with ⟨hqrx, hqry⟩ | ⟨hqrx, hqry⟩
    · apply hne
      exact Prod.ext (by omega) (hpqy.symm.trans hqry)
    · omega

/--
At most one edge of a triangle in the pinned Sierpiński gasket graph is a
flux edge. This is the geometric hypothesis needed by the third-moment
holonomy argument; it does not assert the stronger existence part of
Statement T.
-/
theorem no_two_flux_pairs_in_triangle
    {m : ℕ} {p q r : Point}
    (hpq : EdgeB m p.1 p.2 q.1 q.2 = true)
    (hqr : EdgeB m q.1 q.2 r.1 r.2 = true)
    (hrp : EdgeB m r.1 r.2 p.1 p.2 = true)
    (hne_pq : p ≠ q) (hne_qr : q ≠ r) (hne_rp : r ≠ p) :
    ¬ ((IsFluxPair m p q ∧ IsFluxPair m q r) ∨
        (IsFluxPair m q r ∧ IsFluxPair m r p) ∨
        (IsFluxPair m r p ∧ IsFluxPair m p q)) := by
  intro h
  rcases h with h | h | h
  · have hpr : EdgeB m p.1 p.2 r.1 r.2 = true := by
      rw [EdgeB_symm m]
      exact hrp
    exact two_flux_pairs_impossible h.1 h.2 hpr hne_rp.symm
  · have hqp : EdgeB m q.1 q.2 p.1 p.2 = true := by
      rw [EdgeB_symm m]
      exact hpq
    exact two_flux_pairs_impossible h.1 h.2 hqp hne_pq.symm
  · have hrq : EdgeB m r.1 r.2 q.1 q.2 = true := by
      rw [EdgeB_symm m]
      exact hqr
    exact two_flux_pairs_impossible h.1 h.2 hrq hne_qr.symm

end GeneralFieldTheory
