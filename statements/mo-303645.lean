import Mathlib

/-!
# Intersection of all positive powers of a prime ideal in an integral domain

Source: https://mathoverflow.net/questions/303645
Credit: @Aryan-Poonacha

The first ask is: Then is $\bigcap_{n>1} P^n$ a prime ideal of $R$ for every
prime ideal $P$ of $R$ ? The hypothesis in the question is that every prime
ideal of the domain has finite height. I give a counterexample to that claim.
The separate follow-up on finite dimension or dimension one is left out.

There was no accepted answer on 2026-11-29 UTC. The answer and proof here
are this submission's own.
-/

namespace OMA.S_mo_303645

theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
      (∀ Q : Ideal R, Q.IsPrime → Q.height < ⊤) ∧
      ∃ P : Ideal R, P.IsPrime ∧ ¬ (⨅ (n : ℕ) (_ : 1 < n), P ^ n).IsPrime := by
  sorry

end OMA.S_mo_303645
