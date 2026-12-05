import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.CharP.Defs

/-!
# Automorphism group in finite dimensional case

Source: https://mathoverflow.net/questions/405292
Credit: @yhay81

The question asks for a simple proof of the claim that `Aut(X)` is infinite dimensional when an
affine variety `X` of dimension `≥ 2` has a nontrivial `G_a`-action. A comment proposes a
counterexample: for `K = 𝔽_p` and `X = 𝔸²_K`, "`Aut(X)` can't be infinite-dimensional because
there are only finitely many functions `X → X`". A reply (YCor) says this is not correct: an
automorphism of the affine plane over `𝔽_p` is not determined by its action on `𝔽_p²`, and the
automorphisms `(x, y) ↦ (x, y + P(x))` for polynomials `P` over `𝔽_p` show that the group is
infinite.

Stated here: for every prime `p`, the automorphism group of the affine plane over `𝔽_p`, that
is, the group of `𝔽_p`-algebra automorphisms of the polynomial ring `𝔽_p[x, y]`, is infinite.
(In particular it is not determined by the finitely many maps `𝔽_p² → 𝔽_p²`.)

Not stated here: the general claim of the question, and the meaning of "infinite dimensional"
for `Aut(X)`; the source's reference works over an algebraically closed field of characteristic
zero.
-/

namespace OMA.S_mo_405292

/-- The `𝔽_p`-algebra automorphisms of `𝔽_p[x, y]` form an infinite set. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      Infinite (MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p)) := by
  sorry

end OMA.S_mo_405292
