import Mathlib

/-!
# Banach spaces complemented in their ultrapowers

Source: https://mathoverflow.net/questions/244121 (Tomasz Kania, CC BY-SA 3.0).
Credit: @jeremyfo

The source: by the principle of local reflexivity, the second dual `X**` of a Banach space
`X` is complemented in some ultrapower `X^U` of `X`. Let us consider countably incomplete,
non-principal ultrafilters `U`. Suppose that for some such ultrafilter `U`, the canonical
embedding of `X` into `X^U` has complemented range. Can we conclude that `X` is complemented
in `X**`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Banach spaces are over the real numbers.
* For an ultrafilter `U` on a set `I`, the ultrapower `X^U` is the quotient of `ℓ_∞(I, X)`
  (bounded families `(x_i)` in `X`) by the closed subspace `N_U` of families with
  `lim_U ‖x_i‖ = 0`, and the canonical embedding sends `x` to the class of the constant
  family. Its range is complemented exactly when it has a bounded linear left inverse
  `X^U → X`, that is, when there is a bounded linear map `P : ℓ_∞(I, X) → X` which vanishes on
  `N_U` and sends every constant family to its value. The hypothesis is stated in this form.
* `U` is countably incomplete when some sequence of members of `U` has empty intersection.
  Such an ultrafilter is automatically non-principal.
* `X` is complemented in `X**` when the canonical embedding `X → X**` has a bounded linear
  left inverse.

Status (not part of the statement): no answer was posted under the source.
-/

namespace OMA.S_mo_244121

universe u v

theorem main :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      (∃ (I : Type v) (U : Ultrafilter I),
        (∃ s : ℕ → Set I, (∀ n, s n ∈ U) ∧ ⋂ n, s n = ∅) ∧
        ∃ P : lp (fun _ : I => X) ⊤ →L[ℝ] X,
          (∀ (f : lp (fun _ : I => X) ⊤) (x : X), (∀ i, f i = x) → P f = x) ∧
          ∀ f : lp (fun _ : I => X) ⊤,
            Filter.Tendsto (fun i => ‖f i‖) (U : Filter I) (nhds 0) → P f = 0) →
      ∃ Q : ((X →L[ℝ] ℝ) →L[ℝ] ℝ) →L[ℝ] X,
        ∀ x : X, Q (NormedSpace.inclusionInDoubleDual ℝ X x) = x := by
  sorry

end OMA.S_mo_244121
