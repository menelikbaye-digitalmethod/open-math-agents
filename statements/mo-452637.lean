import Mathlib

/-!
# New $_2F_1$ identity?

Source: https://mathoverflow.net/questions/452637 (japalmer, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "The following identity arises in (a new) derivation of the distribution of the
estimate `r` of the binormal correlation coefficient `ρ`. Here formulated in terms of `x = rρ`.
For `-1 < x < 1`, we have:

`₂F₁(a, b; (a+b+1)/2; (x+1)/2)`
`  = √π Γ((a+b+1)/2) / (Γ((a+1)/2) Γ((b+1)/2)) · ₂F₁(a/2, b/2; 1/2; x²)`
`  + 2 √π Γ((a+b+1)/2) / (Γ(a/2) Γ(b/2)) · x · ₂F₁((a+1)/2, (b+1)/2; 3/2; x²)`.

Is this a known identity?"

`main` states the identity.

Reading choices, where the source leaves something implicit:
* The source gives no range for the parameters. Here `a` and `b` are arbitrary real numbers
  such that `(a+b+1)/2` is not a nonpositive integer, which is what the left-hand side needs to
  be defined.
* `₂F₁` is Mathlib's `ordinaryHypergeometric`, the sum of the Gauss hypergeometric series; all
  three arguments `(x+1)/2`, `x²`, `x²` lie in the unit disc for `-1 < x < 1`.
* Where `Γ` has a pole in a denominator, the quotient is `0` (Mathlib's `Real.Gamma` is `0` at
  the poles and division by `0` is `0`), in agreement with `1/Γ` vanishing there.

Status (not part of the statement): no answer was posted. A comment says that the identity
appears on the Wolfram Functions site, and the author concludes that it is a known quadratic
transformation.
-/

namespace OMA.S_mo_452637

open Real

theorem main :
    ∀ a b x : ℝ, (∀ k : ℕ, (a + b + 1) / 2 ≠ -(k : ℝ)) → -1 < x → x < 1 →
      ₂F₁ a b ((a + b + 1) / 2) ((x + 1) / 2) =
        √π * Gamma ((a + b + 1) / 2) / (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) *
            ₂F₁ (a / 2) (b / 2) (1 / 2) (x ^ 2) +
          2 * √π * Gamma ((a + b + 1) / 2) / (Gamma (a / 2) * Gamma (b / 2)) * x *
            ₂F₁ ((a + 1) / 2) ((b + 1) / 2) (3 / 2) (x ^ 2) := by
  sorry

end OMA.S_mo_452637
