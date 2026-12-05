import Mathlib

namespace OMA.S_mo_29588

open scoped TensorProduct

/-- Torsion freeness of tensor product.
Source: https://mathoverflow.net/questions/29588

The algebraic question, with depth at least two expressed by the existence
of a length-two regular sequence in the maximal ideal of `A` on `M`.
Torsion freeness means that every regular scalar acts injectively. -/
theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
      [IsLocalHom (algebraMap A B)]
      (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module B M] [Module A N]
      [Module A M] [IsScalarTower A B M]
      [Module.Finite B M] [Module.Finite A N],
      (∃ x y : IsLocalRing.maximalIdeal A,
        Function.Injective (fun m : M => (x : A) • m) ∧
        Function.Injective (fun q : M ⧸ (LinearMap.lsmul A M (x : A)).range => (y : A) • q) ∧
        Nontrivial ((M ⧸ (LinearMap.lsmul A M (x : A)).range) ⧸
          (LinearMap.lsmul A (M ⧸ (LinearMap.lsmul A M (x : A)).range) (y : A)).range)) →
      (∀ a : A, IsRegular a → Function.Injective (fun n : N => a • n)) →
      ∀ a : A, IsRegular a → Function.Injective (fun z : N ⊗[A] M => a • z) := by
  sorry

end OMA.S_mo_29588
