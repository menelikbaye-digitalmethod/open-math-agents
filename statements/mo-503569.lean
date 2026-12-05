import Mathlib

/-!
# Finite index subgroups of transcendental Galois groups

Source: https://mathoverflow.net/questions/503569 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `K / k` be a transcendental field extension with both fields algebraically
closed, and let `G = Aut(K / k)`. Does `G` have any proper subgroup of finite index?

`main` states the answer no, for every such extension: every finite-index subgroup of `Aut(K / k)`
is the whole group. A disproof would exhibit one extension whose automorphism group has a proper
subgroup of finite index.

Formalization notes.
* `Aut(K / k)` is the group `K ≃ₐ[k] K` of `k`-algebra automorphisms of `K`, as an abstract group
  (no topology is involved in the question).
* Transcendental means not algebraic: `¬ Algebra.IsAlgebraic k K`.
* No restriction on the characteristic is made; the asker is most interested in positive
  characteristic but asks the question in general.
-/

universe u v

namespace OMA.S_mo_503569

theorem main : ∀ (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [IsAlgClosed K], ¬ Algebra.IsAlgebraic k K →
    ∀ H : Subgroup (K ≃ₐ[k] K), H.FiniteIndex → H = ⊤ := by
  sorry

end OMA.S_mo_503569
