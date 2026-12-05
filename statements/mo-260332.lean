import Mathlib

/-!
# Finite groups with all irreducible representations one dimensional

Source: https://mathoverflow.net/questions/260332
Credit: @marcusbuffett

Question (MathOverflow 260332, 2017). Let `k` be a field of characteristic `p` and `G` a finite
group. If every irreducible representation of `G` over `k` is one dimensional, then `G` is an
extension of a `p`-group (namely the commutator subgroup `G'`) by an abelian group. The asker
asks why this extension `1 → G' → G → G/G' → 1` should split, that is, why `G'` should have a
complement in `G`.

`main` states the negative answer: the extension need not split. There are a prime `p`, a field
`k` of characteristic `p` and a finite group `G` all of whose irreducible representations over
`k` are one dimensional, such that the commutator subgroup of `G` has no complement in `G`.

Conventions:
* A representation is `Representation k G V` on a finite-dimensional `k`-vector space `V`
  (every irreducible representation of a finite group is finite dimensional). It is
  irreducible when `V` is nonzero and its only `G`-invariant subspaces are `⊥` and `⊤`.
* `G'` is Mathlib's `commutator G`; the extension splits when `G'` has a complement, i.e.
  `Subgroup.IsComplement' (commutator G) H` for some subgroup `H`.
-/

namespace OMA.S_mo_260332

/-- Every irreducible finite-dimensional representation of `G` over `k` is one dimensional. -/
def AllIrrepsOneDim (k G : Type) [Field k] [Group G] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V), Nontrivial V →
    (∀ W : Submodule k V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
    Module.finrank k V = 1

/-- It is not true that, for every field `k` of prime characteristic `p` and every finite group
`G` all of whose irreducible representations over `k` are one dimensional, the commutator
subgroup `G'` has a complement in `G`. -/
theorem main :
    ¬ ∀ (p : ℕ) (k : Type) [Field k] [CharP k p] (G : Type) [Group G] [Finite G],
      p.Prime → AllIrrepsOneDim k G → ∃ H : Subgroup G, (commutator G).IsComplement' H := by
  sorry

end OMA.S_mo_260332
