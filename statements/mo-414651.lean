import Mathlib

/-! # Weyl group and Galois action on cubic surfaces
https://mathoverflow.net/questions/414651

In marked blow-up coordinates, recover the full action from its restriction by clearing the denominator K² = 3 in the orthogonal projection. -/
namespace OMA.S_mo_414651
abbrev Pic := ℤ × (Fin 6 → ℤ)
def K : Pic := (-3, fun _ => 1)
def pair (x y : Pic) : ℤ := x.1*y.1 - ∑ i, x.2 i * y.2 i
def rootPart (x : Pic) : Pic := (3:ℤ) • x - pair x K • K
abbrev E6 := {x : Pic // pair x K = 0}
theorem main : ∀ (F : Pic ≃ₗ[ℤ] Pic), F K = K → (∀ x y, pair (F x) (F y) = pair x y) →
  (∀ r : E6, pair (F r.val) K = 0) ∧ ∀ x : Pic, ∃ h : pair (rootPart x) K = 0,
    ∀ g : E6 → E6, (∀ r, (g r).val = F r.val) → ∀ y : Pic,
      y = F x ↔ (3:ℤ) • y = (g ⟨rootPart x,h⟩).val + pair x K • K := by sorry
end OMA.S_mo_414651
