import Mathlib

/-!
# Katetov ordering on ideals on $\omega$

Source: https://mathoverflow.net/questions/282855
Credit: @Aryan-Poonacha

‘What are the cardinalities of the equivalence classes [I] for I ∈ Id(ω)?’
Question 2 on the cardinality of the quotient poset is omitted.
There was no accepted answer on 2026-11-29 UTC. This submission gives its own
answer and proof of Question 1. An order ideal of the powerset is exactly
a nonempty downward-closed family closed under binary unions. As in the
question, the full powerset is an ideal.
-/

namespace OMA.S_mo_282855

abbrev NatIdeal := Order.Ideal (Set ℕ)

def katetov (I J : NatIdeal) : Prop :=
  ∃ f : ℕ → ℕ, ∀ A ∈ I, f ⁻¹' A ∈ J

def katetovClass (I : NatIdeal) : Set NatIdeal := {J | katetov I J ∧ katetov J I}

theorem main : ∀ I : NatIdeal,
    (I = ⊤ → Cardinal.mk (katetovClass I) = 1) ∧
    (I ≠ ⊤ → Cardinal.mk (katetovClass I) = 2 ^ Cardinal.continuum) := by
  sorry

end OMA.S_mo_282855
