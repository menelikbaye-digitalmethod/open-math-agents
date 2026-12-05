import Mathlib

/-!
# Cardinality of Tychonoff star compact spaces with a G-delta diagonal

Source: https://mathoverflow.net/questions/120922
Credit: @marcusbuffett

Question (MathOverflow 120922, 2013). Problem 4.8 of van Mill, Tkachuk and Wilson, Classes
defined by stars and neighbourhood assignments, asks whether a regular (Tychonoff) star compact
space with a `G_δ`-diagonal is metrizable. A topological space `X` is star compact if for every
open cover `𝒰` of `X` there is a compact subspace `K` of `X` with `X = St(K, 𝒰)`, where
`St(K, 𝒰)` is the union of the members of `𝒰` that meet `K`. The asker asks: is the cardinality
of every such regular (Tychonoff) star compact space with a `G_δ`-diagonal always less than
`2^ω₀`?

`main` states the negative answer to the question as written (a strict inequality): it is not
true that every Tychonoff star compact space with a `G_δ`-diagonal has cardinality less than
`2^ℵ₀`.

Conventions:
* Tychonoff is Mathlib's `T35Space` (completely regular and T₁); it implies regular.
* The diagonal of `X` is `Set.diagonal X ⊆ X × X`; a `G_δ`-diagonal means `IsGδ (Set.diagonal X)`.
* `x ∈ St(K, 𝒰)` means some `U ∈ 𝒰` contains `x` and meets `K`.
* The question is formalized as written, with the strict bound `< 2^ℵ₀`; the non-strict bound
  `≤ 2^ℵ₀` is a different question and is not stated here.
-/

namespace OMA.S_mo_120922

/-- `X` is star compact: for every open cover `𝒰` there is a compact `K ⊆ X` such that every
point of `X` lies in a member of `𝒰` that meets `K`. -/
def StarCompact (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ U ∈ 𝒰, x ∈ U ∧ (U ∩ K).Nonempty

/-- It is not true that every Tychonoff star compact space with a `G_δ`-diagonal has
cardinality less than `2^ℵ₀`. -/
theorem main :
    ¬ ∀ (X : Type) [TopologicalSpace X] [T35Space X],
      StarCompact X → IsGδ (Set.diagonal X) → Cardinal.mk X < 2 ^ Cardinal.aleph0 := by
  sorry

end OMA.S_mo_120922
