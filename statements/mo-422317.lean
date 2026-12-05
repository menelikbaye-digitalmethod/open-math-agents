import Mathlib

/-!
# MathOverflow 422317: countable reduced abelian p-groups as infinite direct sums

Source: https://mathoverflow.net/questions/422317
Credit: Sudharsan Rajendiran

The question asks whether every countably infinite reduced abelian `p`-group can be written as an
infinite direct sum of non-trivial groups. The asker proves this when the group has no elements of
infinite height (Pruefer) and reduces the general case to the existence of infinitely many cyclic
summands; the answer supports the positive direction via Kaplansky's theorem on indicators. We state
the positive answer.

Conventions: the group is an additive commutative group `G` that is countable and infinite;
being a `p`-group means every element is killed by some power of the prime `p`; reduced means the only
divisible subgroup is the trivial one. An infinite direct sum of non-trivial groups is an internal
direct sum decomposition `DirectSum.IsInternal H` of `G` into non-trivial subgroups `H i` indexed by
an infinite type.
-/

namespace OMA.S_mo_422317

/-- Every element of `G` is annihilated by some power of `p`. -/
def IsAddPGroup (p : ℕ) (G : Type) [AddCommGroup G] : Prop :=
  ∀ g : G, ∃ k : ℕ, p ^ k • g = 0

/-- A subgroup is divisible: every element is an `n`-th multiple of an element of the subgroup,
for every positive integer `n`. -/
def IsDivisibleSubgroup {G : Type} [AddCommGroup G] (H : AddSubgroup G) : Prop :=
  ∀ h ∈ H, ∀ n : ℕ, 0 < n → ∃ x ∈ H, n • x = h

/-- `G` is reduced: it has no non-trivial divisible subgroup. -/
def IsReduced (G : Type) [AddCommGroup G] : Prop :=
  ∀ H : AddSubgroup G, IsDivisibleSubgroup H → H = ⊥

open Classical in
theorem main :
    ∀ (p : ℕ) (G : Type) [AddCommGroup G] [Countable G] [Infinite G],
      p.Prime → IsAddPGroup p G → IsReduced G →
        ∃ (ι : Type) (_ : Infinite ι) (H : ι → AddSubgroup G),
          (∀ i, H i ≠ ⊥) ∧ DirectSum.IsInternal H := by
  sorry

end OMA.S_mo_422317
