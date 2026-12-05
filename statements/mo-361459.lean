import Mathlib

/-!
Source: https://mathoverflow.net/questions/361459

The affine integral curve is `C = Spec A` with `A` a domain of finite type over a field `k`
and of Krull dimension one; its normalization is `Spec B` with `B` the integral closure of `A`
in its fraction field. A finite surjective `g : D → C` is `Spec A' → Spec A` for a
module-finite `A`-algebra `A'` inducing a surjection on prime spectra; `D` may be non-reduced
but is assumed generically reduced (the local ring at each minimal prime is reduced), as the
asker allows. The question asks whether `A' → A' ⊗[A] B`, the ring map of the base change
`D' → D`, is always injective.
-/

open scoped TensorProduct

namespace OMA.S_mo_361459

theorem main :
    ∀ (k A A' : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
      [Algebra.FiniteType k A] [CommRing A'] [Algebra A A'] [Module.Finite A A'],
      ringKrullDim A = 1 →
      Function.Surjective (PrimeSpectrum.comap (algebraMap A A')) →
      (∀ (P : Ideal A') [P.IsPrime], P ∈ minimalPrimes A' →
        IsReduced (Localization.AtPrime P)) →
      Function.Injective (algebraMap A' (A' ⊗[A] integralClosure A (FractionRing A))) := by
  sorry

end OMA.S_mo_361459
