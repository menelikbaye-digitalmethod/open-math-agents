import Mathlib

/-!
# Topology of marked groups for different number of generators

Source: https://mathoverflow.net/questions/141190

A `k`-marked group is a group together with an ordered generating `k`-tuple. Marked groups up to
the obvious identification correspond to the normal subgroups `N` of the free group `F_k`, the
marked group being `F_k ⧸ N`. The space `𝓜_k` of `k`-marked groups is the set of normal
subgroups of `F_k` with the topology induced from the product topology on `{0, 1}^{F_k}`, the
set of all subsets of `F_k`. A basic open set prescribes, for finitely many words `w`, whether
`w ∈ N`. The space `𝓜_k` is compact and totally disconnected.

Question: can `𝓜_k` be homeomorphic to `𝓜_ℓ` when `k ≠ ℓ`? The question is yes/no, and `main`
states the answer yes: there are `k ≠ ℓ` with `𝓜_k ≃ₜ 𝓜_ℓ`. A disproof shows that the spaces
`𝓜_k` are pairwise non-homeomorphic.

Formalization: `F_k = FreeGroup (Fin k)`, and `MarkedGroups k` is the subtype of normal subgroups
of `F_k`. Its topology is the coarsest one for which every membership map `N ↦ (w ∈ N)` is
continuous into `Prop` with the discrete topology, i.e. the subspace topology of
`{0, 1}^{F_k}`.

The cases with fewer than two generators do not make the statement easy. `𝓜_0` is a point,
`𝓜_1` (the subgroups `nℤ` of `ℤ`) is countably infinite, and `𝓜_k` is uncountable for `k ≥ 2`.
So a homeomorphism `𝓜_k ≃ₜ 𝓜_ℓ` with `k ≠ ℓ` forces `k, ℓ ≥ 2`, which is the case the question
is about.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_141190

def MarkedGroups (k : ℕ) : Type :=
  {N : Subgroup (FreeGroup (Fin k)) // N.Normal}

instance (k : ℕ) : TopologicalSpace (MarkedGroups k) :=
  ⨅ w : FreeGroup (Fin k),
    TopologicalSpace.induced (fun N : MarkedGroups k => w ∈ N.1) (⊥ : TopologicalSpace Prop)

theorem main : ∃ k l : ℕ, k ≠ l ∧ Nonempty (MarkedGroups k ≃ₜ MarkedGroups l) := by
  sorry

end OMA.S_mo_141190
