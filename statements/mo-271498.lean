import Mathlib

/-!
# Frobenius number of a local ring

Source: https://mathoverflow.net/questions/271498 (Pham Hung Quy, 6 June 2017).

Let `(R, m)` be a complete Noetherian local domain of positive Krull dimension. For each
`m`-primary ideal `I`, let `e(I)` be the Hilbert-Samuel multiplicity of `I`, and set
`A(R) = {e(I) | I is m-primary} ∪ {0}`. The question asks whether every such local ring has a
Frobenius number, i.e., a largest integer not contained in `A(R)`.

We formalize the negative answer: there exists a 1-dimensional complete Noetherian local integral
domain `(R, m)` such that `A(R)` misses arbitrarily large positive integers (in fact, every odd
positive integer), so no Frobenius number exists.
-/

namespace OMA.S_mo_271498

/-- An ideal `I` in a local ring `(R, m)` is `m`-primary when `I ≤ m` and `m ^ n ≤ I` for some
`n : ℕ`. -/
def isMPrimary {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  I ≤ IsLocalRing.maximalIdeal R ∧ ∃ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n ≤ I

/-- In a 1-dimensional local ring `R`, an ideal `I` has Hilbert-Samuel multiplicity `e : ℕ`
when every `R ⧸ I ^ n` has finite length and `length R (R ⧸ I ^ n) / n → e` as `n → ∞`. -/
noncomputable def HasMultiplicity {R : Type} [CommRing R] (I : Ideal R) (e : ℕ) : Prop :=
  (∀ n : ℕ, Module.length R (R ⧸ I ^ n) ≠ ⊤) ∧
    Filter.Tendsto (fun n : ℕ => ((Module.length R (R ⧸ I ^ n)).toNat : ℝ) / (n : ℝ))
      Filter.atTop (nhds (e : ℝ))

theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsNoetherianRing R)
      (_ : IsLocalRing R),
      ringKrullDim R = 1 ∧
      IsAdicComplete (IsLocalRing.maximalIdeal R) R ∧
      ¬ ∃ N : ℕ, ∀ n : ℕ, N < n →
        n = 0 ∨ ∃ I : Ideal R, isMPrimary I ∧ HasMultiplicity I n := by
  sorry

end OMA.S_mo_271498
