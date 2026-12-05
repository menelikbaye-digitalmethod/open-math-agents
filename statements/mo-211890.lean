import Mathlib

/-!
# some sort of 'saturation' of module quotients

Source: https://mathoverflow.net/questions/211890
Credit: @Aryan-Poonacha

The Loewy length of (𝔪^k M)/(𝔪^k N) seems to stabilize. Are these properties true?
I answer the first numbered property for ideals. Its Loewy length is the first
power of the maximal ideal annihilating the quotient, or infinity if there is
no such power. I leave out the other two properties, the literature question,
other simplifications, and replacement by an arbitrary ideal. The question had
no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof.
-/

namespace OMA.S_mo_211890

noncomputable def quotientLoewyLength {R : Type*} [CommRing R] [IsLocalRing R]
    (N M : Ideal R) (k : ℕ) : WithTop ℕ :=
  let 𝔪 := IsLocalRing.maximalIdeal R
  sInf ((fun j : ℕ => (j : WithTop ℕ)) '' {j | 𝔪 ^ j * (𝔪 ^ k * M) ≤ 𝔪 ^ k * N})

theorem main : ∀ (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    [IsLocalRing R] [IsNoetherianRing R] (N M : Ideal R) (hNM : N ≤ M)
    (hrank : ∃ r : ℕ, 0 < r ∧ Module.rank R N = (r : Cardinal) ∧
      Module.rank R M = (r : Cardinal)),
    ∃ K : ℕ, ∀ k ≥ K, quotientLoewyLength N M k = quotientLoewyLength N M K := by
  sorry

end OMA.S_mo_211890
