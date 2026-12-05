import Mathlib
/-! # Ehrhart-Macdonald reciprocity with multiplicities
https://mathoverflow.net/questions/391272

For an Ehrhart polynomial `L` of dimension `d`, `I t` is the interior count at positive dilation `t`. The only geometric inputs needed are the degree bound and reciprocity. Interpolate the signed counts on the negative nodes, translate to the proposed root, and test its first `k` coefficients.
-/
namespace OMA.S_mo_391272
open Polynomial
theorem main : ∀ (d : ℕ) (L : ℚ[X]) (I : ℕ → ℕ), L.natDegree ≤ d →
    (∀ t : ℕ, 0 < t → L.eval (-(t : ℚ)) = (-1 : ℚ)^d * I t) → ∀ n k : ℕ,
    (X - C (-(n : ℚ)))^k ∣ L ↔ ∀ j < k,
      ((taylor (-(n : ℚ))) (Lagrange.interpolate Finset.univ
        (fun i : Fin (d+1) => -((i.val+1 : ℕ) : ℚ))
        (fun i => (-1 : ℚ)^d * I (i.val+1)))).coeff j = 0 := by sorry
end OMA.S_mo_391272
