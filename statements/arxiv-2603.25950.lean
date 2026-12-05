import Mathlib

/-!
# Finite star-span lemma, odd fixed points of 2-groups, and dyadic quotients

Source: https://arxiv.org/abs/2603.25950, Lemma 3.3, Proposition 6.1 and Proposition 6.2
(Frank Gilson, "A One-Step Cascade Symmetric Model: Rank-1 Packets, Binary Shielding, and the
Even Exact-Cardinality Profile")

Three finite results proved in the paper are stated together.

* Lemma 3.3 (finite star-span lemma). Let ρ be a regressive predecessor map on the nonzero
  countable ordinals (ρ ξ < ξ), and let K be a finite ρ-closed set of ordinals (a finite
  ρ-window). For ξ in K the star of ξ consists of ξ and of those η in K with ρ η = ξ. Then the
  indicator vectors of the stars span the space of all functions from K to the field with two
  elements.
* Proposition 6.1. A finite 2-group acting on a finite set of odd cardinality has a fixed point.
* Proposition 6.2. Let V be a finite vector space over the field with two elements acting by
  translation on a local orbit Q = a + V, and let π be a quotient map from Q onto a set X whose
  fibres form a translation invariant equivalence relation (π q = π q' implies
  π (q + v) = π (q' + v)). Then the cardinality of X is a power of 2.

Modelling notes. In the lemma ρ is a total function on the ordinals of universe 0 and its value
at 0 is ignored, as in the paper where ρ is only defined on nonzero ordinals: an element η is a
ρ-successor of ξ when η ≠ 0 and ρ η = ξ. The hypotheses on ρ are only required on K, which is
more general than asking them on all nonzero countable ordinals; K is not required to consist of
countable ordinals. In Proposition 6.2 the local orbit Q = a + V is a torsor over the additive
group of V, and the quotient map is a surjection π from Q to X.

The paper leaves open whether its model satisfies the odd exact-cardinality profile; that open
question is not what is stated here. Only the three results above, which the paper proves, are
formalized.
-/

namespace OMA.S_arxiv_2603_25950

/-- The star vector of `ξ` in the finite window `K` for the predecessor map `ρ`: the indicator,
with values in the field with two elements, of the set consisting of `ξ` and of the elements
`η ≠ 0` of `K` with `ρ η = ξ`. -/
noncomputable def starVec (ρ : Ordinal.{0} → Ordinal.{0}) (K : Finset Ordinal.{0}) (ξ : K) :
    K → ZMod 2 :=
  fun η => if η = ξ ∨ ((η : Ordinal.{0}) ≠ 0 ∧ ρ η = ξ) then 1 else 0

theorem main :
    (∀ (ρ : Ordinal.{0} → Ordinal.{0}) (K : Finset Ordinal.{0}),
      (∀ ξ ∈ K, ξ ≠ 0 → ρ ξ < ξ ∧ ρ ξ ∈ K) →
      Submodule.span (ZMod 2) (Set.range (starVec ρ K)) = ⊤) ∧
    (∀ (G : Type*) [Group G] [Finite G] (S : Type*) [MulAction G S] [Finite S],
      IsPGroup 2 G → Odd (Nat.card S) → ∃ s : S, ∀ g : G, g • s = s) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
      (Q : Type*) [AddTorsor V Q] (X : Type*) (π : Q → X),
      Function.Surjective π →
      (∀ (q q' : Q) (v : V), π q = π q' → π (v +ᵥ q) = π (v +ᵥ q')) →
      ∃ k : ℕ, Nat.card X = 2 ^ k) := by
  sorry

end OMA.S_arxiv_2603_25950
