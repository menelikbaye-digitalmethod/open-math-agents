import Mathlib

/-!
Source: https://mathoverflow.net/questions/407051

Which groups are full automorphism groups of arc-transitive undirected
graphs? We give a permutation-group criterion which is a finite search
when the input group is finite. Try faithful permutation actions of G of
degree at most twice its cardinality. For each action, try the empty set
or a single orbit of a pair of distinct points. This orbit must be closed
under reversal, and its setwise stabilizer under simultaneous permutation
of both entries must be exactly the given permutation group.

The graph side uses simple undirected graphs. An arc is an ordered pair of
adjacent vertices. Arc transitivity requires an automorphism carrying any
arc to any other. Isolated vertices and graphs without edges are allowed.
The full automorphism group is realized as its subgroup of permutations
of the vertices. The injection into two copies of G expresses the degree
bound for finite and infinite groups alike.
The MathOverflow comments clarified the meaning of symmetric graph but
did not give a characterization.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_407051

def autos {V : Type*} (A : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ x y, A.Adj (σ x) (σ y) ↔ A.Adj x y}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x y
    exact (ha (b x) (b y)).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    simpa using (ha (a.symm x) (a.symm y)).symm

def arcTransitive {V : Type*} (A : SimpleGraph V) : Prop :=
  ∀ x y u v, A.Adj x y → A.Adj u v → ∃ σ : autos A, σ.val x = u ∧ σ.val y = v

universe u

theorem main : ∀ (G : Type u) [Group G],
    (∃ (V : Type u) (A : SimpleGraph V), arcTransitive A ∧ Nonempty (G ≃* autos A)) ↔
    ∃ (S : Type u) (_ : S ↪ Bool × G) (ρ : G →* Equiv.Perm S), Function.Injective ρ ∧
      ∃ O : Set (S × S),
        (O = ∅ ∨ ∃ a b : S, a ≠ b ∧ O = Set.range (fun g : G => (ρ g a,ρ g b))) ∧
        (∀ x y : S, (x,y) ∈ O ↔ (y,x) ∈ O) ∧
        ∀ σ : Equiv.Perm S, σ ∈ ρ.range ↔ ∀ x y : S, (σ x,σ y) ∈ O ↔ (x,y) ∈ O := by
  sorry

end OMA.S_mo_407051

