import Mathlib

/-!
# Complete reducibility, in linear algebra and in topology

Source: https://mathoverflow.net/questions/405127
Credit: @bry789123-star

The post states that, in (purely algebraic) linear algebra, the two definitions of complete
reducibility of a representation of a group `G` on a vector space `V` are equivalent:
(1) `V` splits into a (finite or infinite) direct sum of irreducible subrepresentations, and
(2) every subrepresentation has a complementary subrepresentation. This is stated here for an
arbitrary group, an arbitrary field and a possibly infinite-dimensional space. A
subrepresentation is a `G`-invariant subspace; irreducible means nonzero with no invariant
subspaces other than `0` and itself (standard definitions); the direct sum is internal. The
post's actual question (the topological versions of these definitions) is not stated here.
-/

namespace OMA.S_mo_405127

/-- `W` is a subrepresentation: a `G`-invariant subspace. -/
def IsSubrep {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (W : Submodule k V) : Prop :=
  ∀ g : G, ∀ v ∈ W, ρ g v ∈ W

/-- `W` is an irreducible subrepresentation: invariant, nonzero, and its only invariant
subspaces are `0` and `W`. -/
def IsIrreducibleSubrep {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (W : Submodule k V) : Prop :=
  IsSubrep ρ W ∧ W ≠ ⊥ ∧ ∀ U : Submodule k V, IsSubrep ρ U → U ≤ W → U = ⊥ ∨ U = W

theorem main : ∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V),
    (∃ (ι : Type) (W : ι → Submodule k V),
        (∀ i, IsIrreducibleSubrep ρ (W i)) ∧ iSupIndep W ∧ ⨆ i, W i = ⊤) ↔
      (∀ W : Submodule k V, IsSubrep ρ W →
        ∃ W' : Submodule k V, IsSubrep ρ W' ∧ IsCompl W W') := by
  sorry

end OMA.S_mo_405127
