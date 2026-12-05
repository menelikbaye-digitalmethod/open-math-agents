import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Separability of a product map

Source: https://mathoverflow.net/questions/488551 (2025).
Credit: @yhay81

The question asks whether, for unipotent subgroups `H₁, …, H_k` of a simple group `G` that
generate `G` and have `∑ dim H_i ≥ dim G`, the product map `H₁ × ⋯ × H_k → G` is separable for
large `p`. A comment answers with an example: for `G = SL₂`, `H₁ = H₂` the upper unitriangular
matrices and `H₃` the lower unitriangular matrices, "both hypotheses are satisfied but the image
of the product map has codimension `1`".

That example is stated here over an arbitrary field `K`, with matrices `M₂(K)`: the image of
`(a, b, c) ↦ [[1, a], [0, 1]] [[1, b], [0, 1]] [[1, 0], [c, 1]]` is exactly
`{g ∈ M₂(K) : det g = 1, g₂₂ = 1}`, a hypersurface in `SL₂(K)` given by one equation; in
particular the product map is not onto `SL₂(K)`, as `[[0, 1], [-1, 0]]` is not in the image.

Not stated here: the separability question itself, and the dimension count (the codimension is
expressed by the single defining equation `g₂₂ = 1`).
-/

namespace OMA.S_mo_488551

/-- The product map `U × U × L → SL₂` has image `{g : det g = 1, g₂₂ = 1}`. -/
theorem main :
    ∀ (K : Type) [Field K],
      Set.range (fun t : K × K × K =>
          !![1, t.1; 0, 1] * !![1, t.2.1; 0, 1] * !![1, 0; t.2.2, 1]) =
        {g : Matrix (Fin 2) (Fin 2) K | g.det = 1 ∧ g 1 1 = 1} ∧
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K).det = 1 ∧
      ∀ a b c : K, !![1, a; 0, 1] * !![1, b; 0, 1] * !![1, 0; c, 1] ≠ !![0, 1; -1, 0] := by
  sorry

end OMA.S_mo_488551
