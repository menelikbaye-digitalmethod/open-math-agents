import Mathlib

/-!
# When can a locally compact group be approximated by discrete subgroups?

Source: https://mathoverflow.net/questions/227829
Credit: @xor2k

The question (MathOverflow 227829) reads:
  Let G be a locally compact group. (I am really most interested in the case where G is a
  metrizable group.) Say that G is 'approximable by discrete subgroups' if there is a sequence
  of countable/finite locally compact subgroups G_1 ⊆ G_2 ⊆ G_3 ⊆ ... ⊆ G such that for all n,
  G/G_n is a compact group and ⋃_n G_n is dense in G.
  This property clearly holds for (ℝ^n, +), addition on the torus, and products of finite groups.
  Question 1: Is there a characterization of locally compact groups 'approximable by discrete
  subgroups'? For example, is every metrizable locally compact group 'approximable by discrete
  subgroups'? Every Lie group?

What is stated: the yes-or-no question 'is every metrizable locally compact group approximable
by discrete subgroups?', as `main`. The request for a characterization (no candidate given), the
sub-question about Lie groups and the vague Question 2 are not stated.

Reading choices (each one makes the property weaker, that is easier to have):
* countable/finite: the subgroup G_n is at most countable as a set (finite allowed).
* locally compact subgroup: G_n with the subspace topology is a locally compact space.
* G/G_n is a compact group: the space of left cosets `G ⧸ G_n` with the quotient topology is
  compact; normality of G_n is not required.
* G_1 ⊆ G_2 ⊆ ...: a monotone sequence of subgroups indexed by the natural numbers (starting
  at 0 instead of 1).
* The groups are topological groups (`IsTopologicalGroup`) in the universe `Type`, written
  multiplicatively; locally compact and metrizable are the Mathlib classes.
-/

namespace OMA.S_mo_227829

/-- `G` is approximable by discrete subgroups: there is an increasing sequence of at most
countable subgroups, each locally compact in the subspace topology and with compact coset
space, whose union is dense in `G`. -/
def ApproximableByDiscreteSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ H : ℕ → Subgroup G, Monotone H ∧
    (∀ n, (H n : Set G).Countable) ∧
    (∀ n, LocallyCompactSpace (H n)) ∧
    (∀ n, CompactSpace (G ⧸ H n)) ∧
    Dense (⋃ n, (H n : Set G))

/-- Every metrizable locally compact group is approximable by discrete subgroups. -/
theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TopologicalSpace.MetrizableSpace G],
    ApproximableByDiscreteSubgroups G := by
  sorry

end OMA.S_mo_227829
