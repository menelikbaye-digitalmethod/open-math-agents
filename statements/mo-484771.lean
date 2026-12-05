import Mathlib

/-!
# The scalar Frobenius identity for a right integral on a Hopf algebra

Source: https://mathoverflow.net/questions/484771

The question asks for a direct proof of the expanded Frobenius identity.
Each sum here is Sweedler notation expanded using a finite representation
of the appropriate comultiplication. The right integral need not be nondegenerate.
-/

namespace OMA.S_mo_484771

open Coalgebra

noncomputable def sweed {H : Type*} [Ring H] [HopfAlgebra ℂ H] (x : H) (f : H → H → ℂ) : ℂ :=
  ∑ i ∈ (ℛ ℂ x).index, f i.1 i.2

theorem main : ∀ {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    (l : H →ₗ[ℂ] ℂ), (∀ a : H, ∑ i ∈ (ℛ ℂ a).index, l i.1 • i.2 = l a • (1:H)) →
    ∀ x y h k : H,
      sweed x (fun p q => sweed k (fun r s => l (h*p)*l (r*q)*l (s*y))) =
      sweed h (fun p q => sweed y (fun r s => l (p*x)*l (q*r)*l (k*s))) := by
  sorry

end OMA.S_mo_484771
