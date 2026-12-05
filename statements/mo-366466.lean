import Mathlib

/-!
# Does every special C*-Frobenius algebra have a unit?

Source: https://mathoverflow.net/questions/366466

Data: a finite-dimensional complex Hilbert space `V` with a linear multiplication
`m : V ⊗ V → V` such that
* `m` is associative,
* `m m† = 1_V` (in the question's diagrammatic order, "`m† m = 𝕀`": first `m†`, then `m`),
* the Frobenius relation holds: `(1 ⊗ m) ∘ (m† ⊗ 1) = m† ∘ m` as maps `V ⊗ V → V ⊗ V`
  (in the question's diagrammatic order, "`(m† ⊗ 𝕀)(𝕀 ⊗ m) = m m†`").

Question: must `m` have a (two-sided) unit? This statement records the affirmative answer.
The follow-up "can the unit be expressed in terms of `m` and `m†`" is not part of this
statement.

Coordinates: fix an orthonormal basis `e₀, …, e_{n-1}` of `V` (so `V ≅ ℂⁿ` isometrically)
and write `m(eᵢ ⊗ eⱼ) = ∑ₖ c i j k • eₖ`. Then `m†(eₖ) = ∑ᵢⱼ conj (c i j k) • eᵢ ⊗ eⱼ`.
The three conditions become, entrywise,
* associativity: `∑ₗ c i j l * c l k p = ∑ₗ c j k l * c i l p`;
* `m m† = 1`: `∑ᵢⱼ conj (c i j k) * c i j p = δ k p`;
* Frobenius (coefficient of `eᵢ ⊗ e_q` applied to `e_a ⊗ e_b`):
  `∑ⱼ conj (c i j a) * c j b q = ∑ₚ c a b p * conj (c i q p)`.
A unit is a vector `u = ∑ⱼ uⱼ eⱼ` with `m(u ⊗ eᵢ) = m(eᵢ ⊗ u) = eᵢ` for all `i`.
-/

namespace OMA.S_mo_366466

open Complex

theorem main : ∀ (n : ℕ) (c : Fin n → Fin n → Fin n → ℂ),
    (∀ i j k p, ∑ l, c i j l * c l k p = ∑ l, c j k l * c i l p) →
    (∀ k p, ∑ i, ∑ j, starRingEnd ℂ (c i j k) * c i j p = if k = p then 1 else 0) →
    (∀ a b i q, ∑ j, starRingEnd ℂ (c i j a) * c j b q =
      ∑ p, c a b p * starRingEnd ℂ (c i q p)) →
    ∃ u : Fin n → ℂ, ∀ i k,
      (∑ j, u j * c j i k = if i = k then 1 else 0) ∧
      (∑ j, u j * c i j k = if i = k then 1 else 0) := by
  sorry

end OMA.S_mo_366466
