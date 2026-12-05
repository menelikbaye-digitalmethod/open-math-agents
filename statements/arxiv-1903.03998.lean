import Mathlib

/-!
# The non-strict outer corner recursion for LLT polynomials

Per Alexandersson, *LLT polynomials, elementary symmetric functions and melting lollipops*,
Proposition 15, equation (45).
https://arxiv.org/abs/1903.03998

Adding an outer corner as an ordinary edge contributes the old polynomial plus
q times the contribution with that edge made strict, at the parameter q + 1.
The identity holds after restriction to every finite color alphabet, which
determines the full symmetric-function identity. The argument works for
arbitrary sets of ordered ordinary and strict edges.
-/

namespace OMA.S_arxiv_1903_03998

open scoped BigOperators

noncomputable def llt {n m : ℕ} {R : Type} [CommSemiring R]
    (ordinary strict : Finset (Fin n × Fin n)) (x : Fin m → R) (t : R) : R :=
  ∑ c : Fin n → Fin m,
    if ∀ e ∈ strict, c e.1 < c e.2 then
      t ^ (ordinary.filter (fun e ↦ c e.1 < c e.2)).card * ∏ i, x (c i)
    else 0

theorem main : ∀ (n m : ℕ) (R : Type) [CommSemiring R]
    (ordinary strict : Finset (Fin n × Fin n)) (e : Fin n × Fin n),
    e ∉ ordinary → ∀ (x : Fin m → R) (q : R),
      llt (insert e ordinary) strict x (q + 1) =
        llt ordinary strict x (q + 1) + q * llt ordinary (insert e strict) x (q + 1) := by
  sorry

end OMA.S_arxiv_1903_03998
