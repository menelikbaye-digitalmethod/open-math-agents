import Mathlib
/-! # Normalizers in linear algebraic groups
https://mathoverflow.net/questions/453342

We use the affine algebraic group presentation of a linear algebraic group: a closed affine variety with regular product and inverse. A polynomial separates each exterior point of a Zariski closed set from the set. Connectedness means no partition into two nonempty relatively closed sets.
-/
namespace OMA.S_mo_453342
open Set MvPolynomial

def ZClosed {k : Type} [Field k] {n : ℕ} (s : Set (Fin n → k)) : Prop :=
  ∀ x, x ∉ s → ∃ p : MvPolynomial (Fin n) k, (∀ y ∈ s, eval y p = 0) ∧ eval x p ≠ 0

def ZConn {k : Type} [Field k] {n : ℕ} (s : Set (Fin n → k)) : Prop :=
  ∀ u v, ZClosed u → ZClosed v → s ⊆ u ∪ v → s ∩ (u ∩ v) = ∅ → s ⊆ u ∨ s ⊆ v

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Type) [Group G] (n : ℕ) (c : G → Fin n → k),
  Function.Injective c → ZClosed (range c) → ZConn (range c) →
  (∀ i, ∃ p : MvPolynomial (Fin n ⊕ Fin n) k, ∀ x y, eval (Sum.elim (c x) (c y)) p = c (x*y) i) →
  (∀ i, ∃ p : MvPolynomial (Fin n) k, ∀ x, eval (c x) p = c x⁻¹ i) →
  ∀ H : Subgroup G, H ≠ ⊤ → ZClosed (c '' (H : Set G)) → ZConn (c '' (H : Set G)) →
  Subgroup.normalizer (H : Set G) = H → ∃ h ∈ H, ∀ g : G, g*h*g⁻¹ ∈ H → g ∈ H := by sorry
end OMA.S_mo_453342
