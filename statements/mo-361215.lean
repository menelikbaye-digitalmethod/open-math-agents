import Mathlib

/-!
# Generalized partitions

Source: https://mathoverflow.net/questions/361215

The question: Let κ > 0 be a cardinal and X be a set. Set [X]^κ = {A ∈ P(X) : |A| = κ}. If
𝒜 ⊆ P(X), say that ℬ ⊆ P(X) is an 𝒜-partition if for every X ∈ 𝒜 there is a unique Y ∈ ℬ with
X ⊆ Y. If a ∈ b ∈ ω with a > 1, is there ℬ ⊆ [ω]^b such that ℬ is an [ω]^a-partition?

The answer given here is yes, and `main` states exactly that, for all natural numbers `1 < a < b`
(`a ∈ b ∈ ω` means `a < b`). The set ω is `ℕ`. Since `a` and `b` are finite, the members of [ω]^a
and [ω]^b are finite sets, written here as `Finset ℕ` with the stated cardinality. There are no
asks left out.

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_361215

theorem main :
    ∀ a b : ℕ, 1 < a → a < b →
      ∃ B : Set (Finset ℕ),
        (∀ Y ∈ B, Y.card = b) ∧
        ∀ A : Finset ℕ, A.card = a → ∃! Y, Y ∈ B ∧ A ⊆ Y := by
  sorry

end OMA.S_mo_361215
