import Mathlib

/-!
# Norm-one hypersurfaces of F_(q^n) and F_(q^(n-1)) intersect

Source: https://mathoverflow.net/questions/307034

Credit: Sudharsan Rajendiran

Identify `F_qⁿ` with `F_(qⁿ)` and let `X_n` be the hypersurface `N x = 1`, `N` the norm to
`F_q`; similarly `X_(n-1) ⊆ F_q^(n-1)`. Embed `F_q^(n-1)` into `F_qⁿ` by an (arbitrary)
injective linear map, so that `X_(n-1)` becomes a codimension-2 subvariety. The asker asks
whether `X_n ∩ X_(n-1)` is nonempty, and expects (by a Lang–Weil heuristic) that it is,
provided `n ≥ 4`. No answer has been posted. We state the expected affirmative answer for
`F_q`-points, for every finite field, every `n ≥ 4` and every choice of identifications and
embedding. (For `n = 3` it can fail: a computer search finds injective maps over `F_5`
with empty intersection.)

Formalization conventions.
* `F` is a finite field (playing `F_q`), `E` and `E'` are field extensions of `F` of degrees
  `n` and `n - 1` (playing `F_(qⁿ)` and `F_(q^(n-1))`), and the norm is `Algebra.norm F`.
* The identifications with coordinate spaces and the embedding combine into an arbitrary
  injective `F`-linear map `L : E' → E`; the intersection is nonempty iff some `y ∈ E'`
  has `N(y) = 1` and `N(L y) = 1`.
-/

namespace OMA.S_mo_307034

theorem main :
    ∀ (F E E' : Type) [Field F] [Fintype F] [Field E] [Field E'] [Algebra F E] [Algebra F E']
      (n : ℕ), 4 ≤ n → Module.finrank F E = n → Module.finrank F E' = n - 1 →
      ∀ L : E' →ₗ[F] E, Function.Injective L →
        ∃ y : E', Algebra.norm F y = 1 ∧ Algebra.norm F (L y) = 1 := by
  sorry

end OMA.S_mo_307034
