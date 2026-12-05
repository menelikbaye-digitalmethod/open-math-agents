import Mathlib

/-!
# The smaller characteristic polynomial for weighted Gaussian column outer products

Source: https://mathoverflow.net/questions/250310
Credit: @marcusbuffett
-/

namespace OMA.S_mo_250310

open Matrix

/-- The column identity and its spectral reduction hold sample by sample.
Taking all weights equal to one gives the usual unweighted Gram matrix. -/
theorem main :
    ∀ (n r : ℕ), r ≤ n → ∀ (H : Matrix (Fin n) (Fin r) ℂ) (α : Fin r → ℂ),
      let W := ∑ i : Fin r, α i • Matrix.vecMulVec (fun j => H j i) (fun j => star (H j i))
      W = H * Matrix.diagonal α * H.conjTranspose ∧
      W.charpoly = Polynomial.X^(n-r) * (Matrix.diagonal α * (H.conjTranspose * H)).charpoly ∧
      (H * H.conjTranspose).charpoly = Polynomial.X^(n-r) * (H.conjTranspose * H).charpoly := by
  sorry

end OMA.S_mo_250310
