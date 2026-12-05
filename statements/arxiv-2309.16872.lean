import Mathlib

/-!
# The normal cone of an exposed face under orthogonal projection

Daniel Hug and Paul A. Reichert,
*The support of mixed area measures involving a new class of convex bodies*,
Lemma 3.2.
https://arxiv.org/abs/2309.16872

For a convex body and a nonzero direction lying in a linear subspace, project
the body onto that subspace and take the exposed face in that direction. The
normal cone of the projected face in the subspace equals the intersection of
the original normal cone with the subspace.
-/

namespace OMA.S_arxiv_2309_16872

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def exposedFace {n : ℕ} (K : Set (Space n)) (u : Space n) : Set (Space n) :=
  {x ∈ K | ∀ y ∈ K, inner ℝ y u ≤ inner ℝ x u}

def normalCone {n : ℕ} (K F : Set (Space n)) : Set (Space n) :=
  {v | F ⊆ exposedFace K v}

theorem main : ∀ (n : ℕ) (K : Set (Space n)), K.Nonempty → IsCompact K → Convex ℝ K →
    ∀ (W : Submodule ℝ (Space n)) (u : Space n), u ∈ W → u ≠ 0 →
    let P := W.starProjection '' K
    (W : Set (Space n)) ∩ normalCone P (exposedFace P u) =
      (W : Set (Space n)) ∩ normalCone K (exposedFace K u) := by
  sorry

end OMA.S_arxiv_2309_16872
