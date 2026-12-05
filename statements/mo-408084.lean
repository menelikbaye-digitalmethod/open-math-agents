import Mathlib

/-! # Differential of exponential map with respect to the base point
Source: https://mathoverflow.net/questions/408084

The proposed map need not be defined: a constant ambient unit vector need not
be tangent. We give a smooth embedded copy of the standard Riemannian real
line in the Euclidean plane and an ambient unit vector whose positive multiples
are outside every tangent space. The plane is represented by real coordinate
pairs; its Euclidean squared length is the sum of the coordinate squares.
The derivative length identity below says the embedding has the standard
induced Riemannian metric. Thus even arbitrarily small positive steps do not
supply admissible inputs to the intrinsic Riemannian exponential.
-/
namespace OMA.S_mo_408084

theorem main :
    ∃ (ι : ℝ → ℝ × ℝ) (v : ℝ × ℝ),
      ContDiff ℝ ⊤ ι ∧
      Topology.IsEmbedding ι ∧
      (∀ x : ℝ, Function.Injective (fderiv ℝ ι x)) ∧
      (∀ x w : ℝ,
        ((fderiv ℝ ι x) w).1 ^ 2 + ((fderiv ℝ ι x) w).2 ^ 2 = w ^ 2) ∧
      v.1 ^ 2 + v.2 ^ 2 = 1 ∧
      ∀ (x : ℝ) (ε : ℝ), 0 < ε →
        ε • v ∉ Set.range (fderiv ℝ ι x) := by
  sorry

end OMA.S_mo_408084
