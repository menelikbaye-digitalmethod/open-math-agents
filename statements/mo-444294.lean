import Mathlib

/-!
# Poset defined on pairs of subgroups

Source: https://mathoverflow.net/questions/444294
Credit: @zarnab222-dev

For a group G the source considers the set P(G) of pairs (H, N) of subgroups of G with N a normal subgroup
of H, with the relation (H, N) <= (H', N') iff N' is contained in N and H is contained in
N H' = {n h : n in N, h in H'}, and states: it is immediate to check that this is a partial order on P(G).
This states that claim, for every group G.
Conventions: N normal in H means N <= H and N is normal as a subgroup of H (`(N.subgroupOf H).Normal`);
a partial order is a reflexive, transitive and antisymmetric relation (`IsPartialOrder`).
-/

namespace OMA.S_mo_444294

/-- A pair (H, N) of subgroups of G with N a normal subgroup of H. -/
structure NPair (G : Type) [Group G] where
  H : Subgroup G
  N : Subgroup G
  le : N ≤ H
  normal : (N.subgroupOf H).Normal

/-- The relation (H, N) <= (H', N') iff N' is contained in N and H is contained in N H'. -/
def rel {G : Type} [Group G] (x y : NPair G) : Prop :=
  y.N ≤ x.N ∧ ∀ h ∈ x.H, ∃ n ∈ x.N, ∃ h' ∈ y.H, h = n * h'

theorem main : ∀ (G : Type) [Group G], IsPartialOrder (NPair G) rel := by
  sorry

end OMA.S_mo_444294
