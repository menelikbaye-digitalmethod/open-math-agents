import Mathlib

/-!
# Contractions of primes from a Dedekind domain

Source: https://mathoverflow.net/questions/414865
The question asks whether a prime of B is in the image of the contraction map
if and only if it contains no units of A: I think that $\mathfrak{p}\in Spec B$
is in the image of the contraction map $\mathfrak{P} \mapsto \mathfrak{P}\cap B$
if and only if $\mathfrak{p}$ contains no units of $A$, but I can not find a proof
neither a counterexample.

The inclusion is expressed by an injective ring homomorphism. The source also
rephrases the question in terms of the extended ideal and discusses conductors;
these are left out. The question had no accepted answer on 2026-11-29 UTC.
The answer and proof are this submission's own.
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_414865

theorem main : ∀ (B A : Type) [CommRing B] [CommRing A] [IsDedekindDomain A]
    (ι : B →+* A), Function.Injective ι → ringKrullDim B = 1 → ringKrullDim A = 1 →
    ∀ p : Ideal B, p.IsPrime →
      ((∃ P : Ideal A, P.IsPrime ∧ P.comap ι = p) ↔ ∀ b ∈ p, ¬ IsUnit (ι b)) := by
  sorry

end OMA.S_mo_414865
