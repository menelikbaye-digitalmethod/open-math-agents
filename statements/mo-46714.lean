import Mathlib

/-!
# When do the profinite and pro-`p` topologies on a group coincide?

Source: https://mathoverflow.net/questions/46714 (asked by Alves)

On a group `G` one can define two topologies by taking as a basis of neighbourhoods of `1` all
normal subgroups of finite index (the profinite topology), resp. all normal subgroups of index a
power of a prime `p` (the pro-`p` topology). Under what conditions do these two topologies
coincide? As the question notes, coinciding is equivalent to: for each normal subgroup `N` of
finite index there is a normal subgroup `P` of `p`-power index with `P ⊆ N`; a trivial situation
where this holds is when each finite quotient of `G` is a `p`-group.

Formalization notes:
* We use the reformulation given in the question (every normal subgroup of finite index contains
  a normal subgroup of `p`-power index) in place of the topologies themselves.
* The phrase every finite quotient of `G` is a `p`-group means that every normal subgroup of finite index
  has index a power of `p`.
* `main` states that the two topologies coincide exactly in this trivial situation.
-/

namespace OMA.S_mo_46714

/-- Every finite-index normal subgroup contains a normal subgroup of `p`-power index if and only
if every finite quotient of `G` is a `p`-group. -/
theorem main : ∀ (G : Type) [Group G] (p : ℕ), p.Prime →
    ((∀ N : Subgroup G, N.Normal → N.FiniteIndex →
        ∃ P : Subgroup G, P.Normal ∧ (∃ k : ℕ, P.index = p ^ k) ∧ P ≤ N) ↔
      (∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∃ k : ℕ, N.index = p ^ k)) := by
  sorry

end OMA.S_mo_46714
