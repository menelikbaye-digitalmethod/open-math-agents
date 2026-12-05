import Mathlib

/-!
# A minimality problem for a class of Banach spaces

Source: https://mathoverflow.net/questions/352069 (S Argyros, CC BY-SA 4.0).
Credit: @jeremyfo

The source: consider the following class of non-Hilbertian spaces:
`X_{p,2} = (∑_{n=1}^∞ ⊕ ℓ^p_n)_2`, `1 ≤ p ≤ ∞`, `p ≠ 2`. Is it true that the only infinite
dimensional Banach space that is isomorphically embedded into anyone of them is the Hilbert
space?

`main` states the positive answer: an infinite dimensional Banach space that embeds
isomorphically into `X_{p,2}` for every `p ≠ 2` is isomorphic to `ℓ₂`.

Reading choices, where the source leaves something implicit:
* "Embedded into anyone of them" is read as "embedded into every one of them". With "some
  one of them" the answer would trivially be no, since each `X_{p,2}` embeds into itself and
  is not Hilbertian. The answer under the source uses this reading as well.
* Banach spaces are over the real numbers. `ℓ^p_n` is `ℝⁿ` with the `ℓ^p` norm, and
  `(∑ ⊕ …)_2` is the `ℓ²`-sum (Mathlib's `lp` with exponent `2` over the family of spaces
  `PiLp p`); the sum runs over `n ≥ 1`, so the `n`-th summand below has dimension `n + 1`.
* `Y` embeds isomorphically into `Z` when there is a bounded linear map `S : Y → Z` that is
  bounded below (`c ‖y‖ ≤ ‖S y‖` for some `c > 0`).
* "Is the Hilbert space" means "is isomorphic to a Hilbert space". Such a space is separable
  (it embeds into a separable space) and infinite dimensional, so this is stated as being
  linearly homeomorphic to `ℓ₂`.

Status, from the answer under the source (not part of the statement): the answer says that
such a space has type 2 and cotype 2, so by Kwapień's theorem it is isomorphic to a Hilbert
space.
-/

namespace OMA.S_mo_352069

open scoped ENNReal

universe u

/-- The space `X_{p,2} = (∑_{n ≥ 1} ⊕ ℓ^p_n)_2`. -/
abbrev Xp2 (p : ℝ≥0∞) [Fact (1 ≤ p)] : Type := lp (fun n : ℕ => PiLp p (fun _ : Fin (n + 1) => ℝ)) 2

theorem main :
    ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
      ¬ FiniteDimensional ℝ Y →
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ 2 →
        ∃ (S : Y →L[ℝ] Xp2 p) (c : ℝ), 0 < c ∧ ∀ y : Y, c * ‖y‖ ≤ ‖S y‖) →
      Nonempty (Y ≃L[ℝ] lp (fun _ : ℕ => ℝ) 2) := by
  sorry

end OMA.S_mo_352069
