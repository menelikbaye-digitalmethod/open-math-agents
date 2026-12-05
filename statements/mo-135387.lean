import Mathlib

/-!
# Counter-examples for the quasi-unipotence of monodromy over an annulus?

Source: https://mathoverflow.net/questions/135387 (shenghao, 30 June 2013).
Credit: @yhay81

The question asks whether the monodromy of a polarized variation of Hodge structure over a
complex annulus must be quasi-unipotent, as it is over a punctured disk. The comments answer
no: take the Legendre family `y^2 = x(x-1)(x-λ)` and an annulus that encloses the two singular
points `0` and `1` but not `∞`. The monodromy around the annulus is then the product of the
local monodromies around `0` and `1`, which on `H^1` are the unipotent matrices
`!![1, 2; 0, 1]` and `!![1, 0; 2, 1]`; the comment states that their product `!![5, 2; 2, 1]`
is not quasi-unipotent.

The matrix part of that answer is stated here over `ℂ`: the product of these two matrices is
`!![5, 2; 2, 1]`, and no positive power of it is unipotent, i.e. `M ^ k - 1` is not nilpotent
for any `k > 0` (this is what quasi-unipotent fails to mean).

Not stated here: the geometric part (the Legendre family, its variation of Hodge structure
and the identification of its local monodromies), and the question about the universal cover
of an annulus.
-/

namespace OMA.S_mo_135387

theorem main :
    ∀ U V : Matrix (Fin 2) (Fin 2) ℂ, U = !![1, 2; 0, 1] → V = !![1, 0; 2, 1] →
      U * V = !![5, 2; 2, 1] ∧ ∀ k : ℕ, 0 < k → ¬ IsNilpotent ((U * V) ^ k - 1) := by
  sorry

end OMA.S_mo_135387
