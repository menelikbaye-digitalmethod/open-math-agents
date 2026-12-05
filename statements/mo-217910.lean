import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Support

/-!
# The finiteness of the associated primes of $\operatorname{Ext}^i_R(R/I,M)$

Source: https://mathoverflow.net/questions/217910

The question asks whether, for every ideal $I$ of a Noetherian local ring $R$ and every
$R$-module $M$ with support in $V(I)$ and finitely many associated primes, the $R$-module
$\operatorname{Ext}^i_R(R/I,M)$ has finitely many associated primes in each positive degree $i$.
`Module.support` is defined by localization, and `PrimeSpectrum.zeroLocus` gives $V(I)$.
-/

namespace OMA.S_mo_217910

open CategoryTheory Abelian

universe u

theorem main :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M],
      Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R) →
      (associatedPrimes R M).Finite →
      ∀ i : ℕ, 0 < i →
        (associatedPrimes R (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M) i)).Finite := by
  sorry

end OMA.S_mo_217910
