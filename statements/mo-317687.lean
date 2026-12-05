import Mathlib

/-!
# Is the intersection of two function fields over finite fields again a function field?

Source: https://mathoverflow.net/questions/317687
Credit: @yhay81

The question asks whether the intersection of two function fields inside a function field
over a finite field `𝔽_q` is again a function field. To explain why the base field matters,
it states as known that the answer is no over `ℚ`: for a transcendental element `x` over `ℚ`,
the intersection of `ℚ(x²)` and `ℚ((x-1)²)` is `ℚ`.

That claim over `ℚ` is stated here, with `x` the variable `X` of the field `RatFunc ℚ` of
rational functions (any transcendental `x` gives an isomorphic field `ℚ(x)`): inside
`ℚ(X)`, the intersection of the subfields `ℚ(X²)` and `ℚ((X-1)²)` is the field of constants.

Not stated here: the question about function fields over finite fields itself (a comment
answers it with Hecke correspondences of modular curves).
-/

namespace OMA.S_mo_317687

theorem main :
    IntermediateField.adjoin ℚ ({RatFunc.X ^ 2} : Set (RatFunc ℚ)) ⊓
        IntermediateField.adjoin ℚ ({(RatFunc.X - 1) ^ 2} : Set (RatFunc ℚ)) = ⊥ := by
  sorry

end OMA.S_mo_317687
