import Mathlib

/-!
# complemented ℓ_p subspaces in ℓ_p sums of spaces

Source: https://mathoverflow.net/questions/270353 (Ben W, CC BY-SA 3.0).
Credit: @jeremyfo

The source: by "subspace" I always mean an infinite-dimensional closed subspace. Write
`⊕_p ℓ_q^n := (⊕_{n=1}^∞ ℓ_q^n)_{ℓ_p}`. Question 1a. Let `1 ≤ p < ∞` and `1 ≤ q ≤ ∞`. Does
every subspace of `⊕_p ℓ_q^n` admit a complemented subspace isomorphic to `ℓ_p`? More
precisely, if `Y` is a subspace of `⊕_p ℓ_q^n`, does there exist a subspace `Z` of `Y` which
is isomorphic to `ℓ_p` and complemented in `⊕_p ℓ_q^n`?

`main` states the positive answer to Question 1a.

Reading choices, where the source leaves something implicit:
* Banach spaces are over the real numbers. `ℓ_q^n` is `ℝⁿ` with the `ℓ_q` norm, and the
  `ℓ_p`-sum is Mathlib's `lp` with exponent `p` over the family of spaces `PiLp q`; the sum
  runs over `n ≥ 1`, so the `n`-th summand below has dimension `n + 1`.
* `Z` is isomorphic to `ℓ_p` when it is linearly homeomorphic to it (such a `Z` is
  automatically closed and infinite-dimensional), and `Z` is complemented when there is a
  bounded linear projection of the whole space onto `Z`.

Status, from the answer under the source (not part of the statement): the answer says that
all the questions of the source have positive answers, by the principle of small
perturbations of Bessaga and Pełczyński.

Not stated here: Questions 1b, 2a and 2b of the source (the `c₀`-sum, and the spaces
`ℓ_p(ℓ_q)` and `ℓ_p(c₀)`).
-/

namespace OMA.S_mo_270353

open scoped ENNReal

/-- The space `⊕_p ℓ_q^n = (⊕_{n ≥ 1} ℓ_q^n)_{ℓ_p}`. -/
abbrev Sum (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Type :=
  lp (fun n : ℕ => PiLp q (fun _ : Fin (n + 1) => ℝ)) p

theorem main :
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], p ≠ ⊤ →
      ∀ Y : Submodule ℝ (Sum p q), IsClosed (Y : Set (Sum p q)) → ¬ FiniteDimensional ℝ Y →
        ∃ Z : Submodule ℝ (Sum p q), Z ≤ Y ∧
          Nonempty (lp (fun _ : ℕ => ℝ) p ≃L[ℝ] Z) ∧
          ∃ P : Sum p q →L[ℝ] Sum p q, (∀ x, P x ∈ Z) ∧ ∀ z ∈ Z, P z = z := by
  sorry

end OMA.S_mo_270353
