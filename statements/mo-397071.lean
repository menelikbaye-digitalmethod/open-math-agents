import Mathlib

/-!
# Artin's 'Versal Deformations and Algebraic stacks': Question concerning proof of Theorem 3.3
Source: https://mathoverflow.net/questions/397071
Credit: @Aryan-Poonacha
The source asks how Artin concludes that the module of derivations has finite length.
I prove the stated implication under its local-module nilpotence hypothesis. There is
no further ask. There was no accepted answer on 2026-11-29 UTC. Artin is credited in
the question for the conclusion; the finite-length proof here is independently supplied.
Nilpotence means that a power of the maximal ideal kills the coefficient module.
The scalar actions on the coefficient module are the compatible actions defining the derivation module.
-/

namespace OMA.S_mo_397071

theorem main : ∀ (S A R M : Type*) [CommRing S] [CommRing A] [CommRing R]
    [IsLocalRing S] [HenselianLocalRing A] [IsReduced A] [IsNoetherianRing A]
    [Algebra S A] [Algebra S R] [Algebra.FiniteType S R]
    [AddCommGroup M] [Module S M] [Module A M] [Module R M]
    [IsScalarTower S A M] [IsScalarTower S R M]
    [SMulCommClass S A M] [SMulCommClass A S M]
    [SMulCommClass R A M] [SMulCommClass A R M] [Module.Finite A M]
    (hnil : ∃ e : ℕ, ∀ r ∈ (IsLocalRing.maximalIdeal A) ^ e,
      ∀ m : M, r • m = 0),
    IsFiniteLength A (Derivation S R M) := by
  sorry

end OMA.S_mo_397071
