import Mathlib

/-!
# Simple automorphism groups of field extensions of infinite transcendence degree

Source: https://mathoverflow.net/questions/130401
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The question (MathOverflow 130401): Let `k` be an algebraically closed field and let `K/k` be a
field extension of infinite transcendence degree where `K` is algebraically closed. Is it true that
`Aut_k(K)` is a simple group? The question is motivated by work of Lascar, who proves the statement
for `k` the field of algebraic numbers and `K = ℂ`.

The question has no answer on the site. We state the affirmative answer; a refutation of this
statement would answer the question in the negative.

Conventions.
* `k` and `K` are fields with `K` a `k`-algebra, both algebraically closed (`IsAlgClosed`).
* Infinite transcendence degree is `ℵ₀ ≤ Algebra.trdeg k K`, with Mathlib's transcendence degree
  (a cardinal).
* `Aut_k(K)` is the group `K ≃ₐ[k] K` of `k`-algebra automorphisms of `K`, and simple is
  Mathlib's `IsSimpleGroup` (nontrivial, and every normal subgroup is trivial or the whole group).
-/

namespace OMA.S_mo_130401

/-- For algebraically closed fields `k ⊆ K` with `K/k` of infinite transcendence degree, the group
of `k`-automorphisms of `K` is simple. -/
theorem main : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K],
    Cardinal.aleph0 ≤ Algebra.trdeg k K → IsSimpleGroup (K ≃ₐ[k] K) := by
  sorry

end OMA.S_mo_130401
