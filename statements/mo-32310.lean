import Mathlib

/-!
# MathOverflow 32310

Source: https://mathoverflow.net/questions/32310

Let R be a Noetherian commutative ring and M, N be finitely generated R-modules.
Do the sets of minimal primes of Ext^i_R(M, N) (for a fixed pair of M, N)
become periodic for i ≫ 0?

This formalizes that original question (the title). A later edit proposes a
weaker Question 2: whether the union of all those minimal primes over i > 0
is a finite set. The statement below is Question 1, using Mathlib's
CategoryTheory.Abelian.Ext and the minimal primes of the annihilator of
that Ext module, which are the minimal primes of its support.
-/

open CategoryTheory

namespace OMA.S_mo_32310

universe u

/-- The set of minimal primes of the support of `Ext^i_R(M, N)`. -/
noncomputable def minimalPrimesExt (R : Type u) [CommRing R]
    (M N : ModuleCat.{u} R) (i : ℕ) [HasExt.{u} (ModuleCat.{u} R)] :
    Set (Ideal R) :=
  (Module.annihilator R (Abelian.Ext M N i)).minimalPrimes

theorem main :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R]
      (M N : ModuleCat.{u} R)
      [Module.Finite R M] [Module.Finite R N]
      [HasExt.{u} (ModuleCat.{u} R)],
      ∃ t period : ℕ, 0 < period ∧
        ∀ i : ℕ, t ≤ i →
          minimalPrimesExt R M N i = minimalPrimesExt R M N (i + period) := by
  sorry

end OMA.S_mo_32310
