import Mathlib

/-!
# Rank of indecomposable finite abelian 2-groups under a group of order 2

Source: https://mathoverflow.net/questions/413928
Credit: @marcusbuffett

Question (MathOverflow 413928). Let a finite group `A` act faithfully on a finite abelian
`2`-group `G`. An `A`-invariant subgroup `H` is an `A`-direct factor if `G = H × K` for some
`A`-invariant subgroup `K`, and `G` is `A`-indecomposable if it has no proper nontrivial
`A`-direct factor. The rank of `G` is `log₂ |G / Φ(G)|`. When `A = 1` an indecomposable `G`
has rank `1`, and when `G` is elementary abelian and `A` has order `2` the rank is `1` or `2`.
"Easy version": if `A` is cyclic of order `2`, can one say something about the rank of an
`A`-indecomposable abelian `2`-group `G`, i.e. is it bounded?

`main` states the negative answer: the rank is not bounded.

Conventions:
* `G` is written additively; it is a `2`-group when every element is killed by a power of `2`.
* For a finite abelian `2`-group the Frattini subgroup is `Φ(G) = 2G`, so the rank is
  `Nat.log 2 |G / 2G|`, where `2G` is the range of `g ↦ 2 • g`.
* `G = H × K` (internal direct product) means `H ⊓ K = ⊥` and `H ⊔ K = ⊤`.
-/

namespace OMA.S_mo_413928

/-- The subgroup `H` is invariant under the action of `A`. -/
def IsInvariant (A : Type) {G : Type} [Group A] [AddCommGroup G] [DistribMulAction A G]
    (H : AddSubgroup G) : Prop :=
  ∀ a : A, ∀ g ∈ H, a • g ∈ H

/-- `G` is `A`-indecomposable: whenever `G = H × K` with `H` and `K` both `A`-invariant,
one of the two factors is trivial. -/
def IsIndecomposable (A G : Type) [Group A] [AddCommGroup G] [DistribMulAction A G] : Prop :=
  ∀ H K : AddSubgroup G, IsInvariant A H → IsInvariant A K → H ⊓ K = ⊥ → H ⊔ K = ⊤ →
    H = ⊥ ∨ K = ⊥

/-- The rank `log₂ |G / Φ(G)|` of a finite abelian `2`-group, using `Φ(G) = 2G`. -/
noncomputable def rank (G : Type) [AddCommGroup G] : ℕ :=
  Nat.log 2 (Nat.card (G ⧸ (nsmulAddMonoidHom 2 : G →+ G).range))

/-- There is no bound on the rank of a finite abelian `2`-group that is indecomposable under
a faithful action of a cyclic group of order `2`. -/
theorem main :
    ¬ ∃ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] (A : Type) [Group A]
      [DistribMulAction A G] [FaithfulSMul A G],
      (∀ g : G, ∃ k : ℕ, 2 ^ k • g = 0) → IsCyclic A → Nat.card A = 2 →
        IsIndecomposable A G → rank G ≤ N := by
  sorry

end OMA.S_mo_413928
