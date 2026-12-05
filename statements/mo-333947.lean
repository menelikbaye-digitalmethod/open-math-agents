import Mathlib

/-!
# MathOverflow 333947: Polish groups with no small subgroups

Source: https://mathoverflow.net/questions/333947
Credit: @YevhenDiachenko0

A Polish group is a topological group whose space is separable and completely metrizable; a group has
no small subgroups if some neighbourhood of the identity contains no nontrivial subgroup. The question
has three parts: Question 1 was settled in its comments (see its edit), Question 2 is withdrawn there as
too vague, and the precise one that remains is Question 3, stated here:
is it true that every non-locally compact, non-abelian, pro-discrete, Polish group has no small subgroups?

Conventions. Pro-discrete means: isomorphic as a topological group to the inverse limit of an inverse
system of discrete groups over a nonempty directed set (the limit sits in the product of the discrete
groups with the induced topology). Non-locally compact is the negation of `LocallyCompactSpace`.
The groups live in `Type`; a Polish group has at most continuum many elements, so this loses nothing.
-/

namespace OMA.S_mo_333947

/-- The inverse limit of an inverse system of groups `A i` with transition maps
`f i j : A j →* A i` for `i ≤ j`: the subgroup of the product `∀ i, A i` of compatible families. -/
def invLimit {I : Type} [Preorder I] (A : I → Type) [∀ i, Group (A i)]
    (f : ∀ i j, i ≤ j → (A j →* A i)) : Subgroup (∀ i, A i) where
  carrier := {x | ∀ i j (h : i ≤ j), f i j h (x j) = x i}
  mul_mem' := fun {x y} hx hy i j h => by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, hx i j h, hy i j h]
  one_mem' := fun i j h => by
    rw [Pi.one_apply, Pi.one_apply, map_one]
  inv_mem' := fun {x} hx i j h => by
    rw [Pi.inv_apply, Pi.inv_apply, map_inv, hx i j h]

/-- `G` is pro-discrete: as a topological group it is isomorphic to the inverse limit of an inverse
system of discrete groups over a (nonempty) directed set, the limit carrying the topology induced
by the product of the discrete topologies. -/
def ProDiscrete (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (I : Type) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
    (A : I → Type) (_ : ∀ i, Group (A i)) (f : ∀ i j, i ≤ j → (A j →* A i)),
    (∀ i x, f i i le_rfl x = x) ∧
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) x, f i j hij (f j k hjk x) = f i k (hij.trans hjk) x) ∧
    letI : ∀ i, TopologicalSpace (A i) := fun _ => ⊥
    ∃ e : G ≃* invLimit A f, Continuous e ∧ Continuous e.symm

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    PolishSpace G → ¬ LocallyCompactSpace G → (¬ ∀ a b : G, a * b = b * a) → ProDiscrete G →
    ∃ U ∈ nhds (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ := by
  sorry

end OMA.S_mo_333947
