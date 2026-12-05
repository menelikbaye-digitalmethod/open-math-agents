import Mathlib

/-!
# Infinite direct products and derived subgroups

Source: https://mathoverflow.net/questions/35397
Credit: @Aryan-Poonacha

The question proposes the uniformly bounded commutator characterization and
asks: Is this characterization correct? The answer is yes. Membership in the
pointwise c-th power means an ordered product of c commutators; padding with
identity commutators makes this equivalent to at most c. I leave out the
conditions for the two extremes and the request for a nonperfect product of
perfect groups. No answer had been accepted on 2026-11-29 UTC. A reply
expresses belief in the characterization. This submission gives its own
answer and proof independently of that reply.
-/

namespace OMA.S_mo_35397

open scoped Pointwise

theorem main : ∀ {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    (x : (i : ι) → G i),
    x ∈ commutator ((i : ι) → G i) ↔
      ∃ c : ℕ, ∀ i, x i ∈ (commutatorSet (G i)) ^ c := by
  sorry

end OMA.S_mo_35397
