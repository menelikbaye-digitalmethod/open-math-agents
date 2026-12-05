import Mathlib

namespace OMA.S_mo_300150

def voronoiCell {E : Type*} [NormedAddCommGroup E] {ι : Type*} (p : ι → E) (i : ι) : Set E :=
  {y | ∀ j, dist y (p i) ≤ dist y (p j)}

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → E) (i : ι) (x : E)
    (hsep : ∀ j, j ≠ i → p j ≠ p i)
    (hx : x ∈ voronoiCell p i)
    (hne : (Finset.univ.erase i).Nonempty),
    Metric.infDist x (frontier (voronoiCell p i)) =
      Finset.inf' (Finset.univ.erase i) hne
        (fun j => (‖x - p j‖ ^ 2 - ‖x - p i‖ ^ 2) / (2 * ‖p j - p i‖)) := by
  sorry

end OMA.S_mo_300150
