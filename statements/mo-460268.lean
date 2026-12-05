import Mathlib

/-! In the semidirect product attached to a representation, the commutators
with g on the vector group are exactly g • v - v. Their linear span is the
range of g - 1, and g acts trivially modulo that subspace.

Source: https://mathoverflow.net/questions/460268
-/

namespace OMA.S_mo_460268

open SemidirectProduct
open scoped commutatorElement

def action {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : G →* (V ≃ₗ[k] V)) : G →* MulAut (Multiplicative V) where
  toFun g := (ρ g).toAddEquiv.toMultiplicative
  map_one' := by
    ext x
    change (ρ 1) (Multiplicative.toAdd x) = Multiplicative.toAdd x
    simp
  map_mul' g h := by
    ext x
    change (ρ (g * h)) (Multiplicative.toAdd x) = ρ g (ρ h (Multiplicative.toAdd x))
    simp

theorem main :
    ∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
      (ρ : G →* (V ≃ₗ[k] V)) (g : G),
      let φ := action ρ
      let D : V →ₗ[k] V := (ρ g).toLinearMap - LinearMap.id
      (∀ v : V,
        ⁅inr (φ := φ) g, inl (φ := φ) (Multiplicative.ofAdd v)⁆ =
          inl (φ := φ) (Multiplicative.ofAdd (ρ g v - v))) ∧
      Submodule.span k (Set.range fun v : V => ρ g v - v) = D.range ∧
      ∀ v : V, (Submodule.Quotient.mk (ρ g v) : V ⧸ D.range) =
        Submodule.Quotient.mk v := by sorry

end OMA.S_mo_460268
