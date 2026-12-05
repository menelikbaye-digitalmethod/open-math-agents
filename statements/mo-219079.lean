import Mathlib

/-!
# Containment up to powers of the maximal ideal in local rings with flat elements

Source: https://mathoverflow.net/questions/219079

In MathOverflow question 219079 (rings with flat functions), let `(R, m)` be a local ring over
a field with `m^∞ := ⋂_{k} m^k ≠ {0}`. Question 1 asks when `Ĵ ⊇ (m̂)^N` (or the image of `J` in
the `m`-adic completion `R̂` contains `(m̂)^N`) forces `J ⊇ m^{N+n}` for some finite `n`, or at
least `J ⊇ m^∞` (and `J ⊇ m^N` when `m^N` is finitely generated).

Formalization choices:
- First conjunct (positive answer when `m^N` is finitely generated): for every commutative local
  ring `(R, m)`, every `N : ℕ`, and every ideal `J : Ideal R`, if `(m ^ N).FG` and
  `m ^ N ≤ J ⊔ m ^ (N + 1)` (which follows from the image of `J` in `R ⧸ m^{N+1}` or in `R̂`
  containing the image of `m^N`), then `m ^ N ≤ J`.
- Second conjunct (negative answer without finite generation of `m^N`): there exists a local
  `ℚ`-algebra integral domain `(R, m)` with `⨅ k : ℕ, m ^ k ≠ ⊥` and strictly descending powers
  `∀ k, m ^ (k + 1) < m ^ k` such that for every `N ≥ 1`, there exists an ideal `J : Ideal R`
  with `∀ k : ℕ, m ^ N ≤ J ⊔ m ^ k` (so `J` and `m ^ N` have the same image in every `R ⧸ m^k`,
  hence in the `m`-adic completion `R̂`) yet `¬ (⨅ k : ℕ, m ^ k) ≤ J` (so in particular
  `¬ m ^ (N + n) ≤ J` for all `n`).
-/

namespace OMA.S_mo_219079

/-- Nakayama's lemma gives `m ^ N ≤ J` whenever `m ^ N` is finitely generated and
`m ^ N ≤ J ⊔ m ^ (N + 1)`; without finite generation, even `∀ k, m ^ N ≤ J ⊔ m ^ k` does not
force `(⨅ k, m ^ k) ≤ J` in a local `ℚ`-algebra domain with `⨅ k, m ^ k ≠ ⊥`. -/
theorem main :
    (∀ (R : Type) [CommRing R] [IsLocalRing R] (N : ℕ) (J : Ideal R),
      (IsLocalRing.maximalIdeal R ^ N).FG →
      IsLocalRing.maximalIdeal R ^ N ≤ J ⊔ IsLocalRing.maximalIdeal R ^ (N + 1) →
      IsLocalRing.maximalIdeal R ^ N ≤ J) ∧
    (∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra ℚ R),
      (⨅ k : ℕ, IsLocalRing.maximalIdeal R ^ k) ≠ ⊥ ∧
      (∀ k : ℕ, IsLocalRing.maximalIdeal R ^ (k + 1) < IsLocalRing.maximalIdeal R ^ k) ∧
      ∀ N : ℕ, 1 ≤ N →
        ∃ J : Ideal R,
          (∀ k : ℕ, IsLocalRing.maximalIdeal R ^ N ≤ J ⊔ IsLocalRing.maximalIdeal R ^ k) ∧
          ¬ (⨅ k : ℕ, IsLocalRing.maximalIdeal R ^ k) ≤ J) := by
  sorry

end OMA.S_mo_219079
