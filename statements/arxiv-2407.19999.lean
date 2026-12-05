import Mathlib

/-!
# Stable annihilators of direct sums

Özgür Esentepe, *Auslander-Reiten annihilators*, Lemma 2.5(5).
https://arxiv.org/abs/2407.19999

A scalar annihilates the stable endomorphism module exactly when scalar multiplication
factors through a finite free module. Finite projectives over the local base ring are
free. The stable annihilator of a direct sum is the intersection of the two stable
annihilators.
-/

namespace OMA.S_arxiv_2407_19999

def stableAnnihilator (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Set R :=
  {r | ∃ (n : ℕ) (a : M →ₗ[R] (Fin n → R)) (b : (Fin n → R) →ₗ[R] M),
    ∀ x, b (a x) = r • x}

theorem main : ∀ (R M N : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N],
    stableAnnihilator R (M × N) = stableAnnihilator R M ∩ stableAnnihilator R N := by
  sorry

end OMA.S_arxiv_2407_19999
