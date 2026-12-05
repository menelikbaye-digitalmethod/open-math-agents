import Mathlib

/-!
# Weighted dimer sum as a permanent

Joe Boninger, *An Alexander Polynomial Refinement for Alternating Links,
with Trapezoidal Properties*, Section 4.2, Equations (12) and (13).
https://arxiv.org/abs/2608.28484

In the reduced double overlay, a dimer configuration chooses a bijection
from remaining regions to crossings and one incident edge at each matched
pair. The sum of its weight products is the permanent of the matrix of
edge-weight sums. Indexed edge types retain parallel edges, and the
identity holds over a commutative semiring, including the paper’s ring.
-/

namespace OMA.S_arxiv_2608_28484

theorem main : ∀ (ι R : Type) [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (E : ι → ι → Type) [∀ i j, Fintype (E i j)] (w : ∀ i j, E i j → R),
    (∑ m : (Σ σ : Equiv.Perm ι, ∀ j, E (σ j) j), ∏ j, w (m.1 j) j (m.2 j)) =
      Matrix.permanent (fun i j => ∑ e, w i j e : Matrix ι ι R) := by
  sorry

end OMA.S_arxiv_2608_28484
