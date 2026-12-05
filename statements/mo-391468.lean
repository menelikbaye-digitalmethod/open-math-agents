import Mathlib

/-!
# A connectivity property of set systems

Source: https://mathoverflow.net/questions/391468
Credit: @petepp2

Let `X ≠ ∅` and `𝒜 ⊆ 𝒫(X)` with `⋃ 𝒜 = X`. A set `S ⊆ X` is indivisible if for every
`T ⊆ S` with `∅ ≠ T ≠ S` some `A ∈ 𝒜` meets both `T` and `S \ T`.

Question: are there `X`, such an `𝒜` with `|A| ≥ 2` for all `A ∈ 𝒜`, and a cardinal `κ > 0` such
that both of the following hold?
1. For every `d : X → κ` some `A ∈ 𝒜` is monochromatic.
2. Every family `𝒮` of nonempty, pairwise disjoint, indivisible sets, any two of which are met by
   a common `A ∈ 𝒜`, has `|𝒮| < κ`.

A positive answer would be a counterexample to a hypergraph form of Hadwiger's conjecture. We
take `κ` to be the cardinality of a nonempty type `K`, and state the negative answer: no such
example exists.
-/

namespace OMA.S_mo_391468

/-- `S` is indivisible with respect to `𝒜`. -/
def Indivisible {X : Type} (𝒜 : Set (Set X)) (S : Set X) : Prop :=
  ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ A ∈ 𝒜, (T ∩ A).Nonempty ∧ ((S \ T) ∩ A).Nonempty

/-- MathOverflow 391468: there is no set system with the two properties above. -/
theorem main : ¬ ∃ (X K : Type) (_ : Nonempty X) (_ : Nonempty K) (𝒜 : Set (Set X)),
    ⋃₀ 𝒜 = Set.univ ∧ (∀ A ∈ 𝒜, A.Nontrivial) ∧
    (∀ d : X → K, ∃ A ∈ 𝒜, ∀ x ∈ A, ∀ y ∈ A, d x = d y) ∧
    ∀ 𝒮 : Set (Set X), (∀ S ∈ 𝒮, S.Nonempty ∧ Indivisible 𝒜 S) → 𝒮.PairwiseDisjoint id →
      (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → ∃ A ∈ 𝒜, (A ∩ S).Nonempty ∧ (A ∩ T).Nonempty) →
      Cardinal.mk 𝒮 < Cardinal.mk K := by
  sorry

end OMA.S_mo_391468
