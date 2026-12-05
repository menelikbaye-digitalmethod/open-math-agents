import Mathlib

/-!
# A degree bound on geometric fibers of finite morphisms

Source: https://mathoverflow.net/questions/365822
Credit: @marcusbuffett

In affine coordinates, the distinct geometric points over a closed
point correspond to distinct algebra maps into the algebraically
closed ground field extending the evaluation at that point. Any
finite family of such points has at most the degree of the extension
of fraction fields. The target coordinate ring is integrally closed.
-/

namespace OMA.S_mo_365822

theorem main :
    ∀ (k A B K L : Type) [Field k] [IsAlgClosed k]
      [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra k A]
      [CommRing B] [IsDomain B] [Algebra k B] [Algebra A B]
      [IsScalarTower k A B] [Algebra.IsIntegral A B]
      [Field K] [Algebra A K] [IsFractionRing A K]
      [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L]
      [Algebra K L] [IsScalarTower A K L] [IsScalarTower A B L]
      [FiniteDimensional K L]
      (p : A →ₐ[k] k) (m : ℕ)
      (q : Fin m ↪ {q : B →ₐ[k] k // ∀ a : A, q (algebraMap A B a) = p a}),
      m ≤ Module.finrank K L := by
  sorry

end OMA.S_mo_365822
