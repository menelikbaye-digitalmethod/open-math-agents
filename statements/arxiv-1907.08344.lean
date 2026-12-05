import Mathlib

/-!
# Controlling colength after intersecting with a maximal ideal power

Craig Huneke, Linquan Ma, Pham Hung Quy, and Ilya Smirnov,
*Asymptotic Lech's inequality*, colength bound in the proof of Lemma 5.10.
https://arxiv.org/abs/1907.08344

Intersecting a primary ideal with the Nth power of the maximal ideal
can increase its colength by at most the colength of that power.
The bound is written additively, with colengths measured by module length.
-/

namespace OMA.S_arxiv_1907_08344

theorem main : ∀ {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (_ : I.radical = IsLocalRing.maximalIdeal R) (N : ℕ),
    Module.length R (R ⧸ (I ⊓ IsLocalRing.maximalIdeal R ^ N)) ≤
      Module.length R (R ⧸ I) + Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ N) := by
  sorry

end OMA.S_arxiv_1907_08344
