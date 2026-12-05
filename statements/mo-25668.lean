import Mathlib
/-! # Tangent sheaf of P¹ × P¹
https://mathoverflow.net/questions/25668

We use the affine atlas presentation of the tangent bundle. A section is a
family of polynomial vector fields on the four copies of A², agreeing after
coordinate change on overlaps. Coefficients are indexed by the component
and the two monomial exponents. We use the frame `∂x` on the finite line
and `-∂u` on the infinity line, where `u=1/x` (and similarly for y).
Thus `∂x = u² (-∂u)`. Equality on overlaps can be checked on the common
torus: all chart and overlap rings inject into its Laurent polynomial ring.
-/
namespace OMA.S_mo_25668
abbrev Idx := Bool × ℤ × ℤ
abbrev Chart := Bool × Bool
/-- Convert a chart monomial in its signed tangent frame to torus coordinates. -/
def change (c : Chart) (t : Idx) : Idx := (t.1, if c.1 then -t.2.1 + (if t.1 then 2 else 0) else t.2.1, if c.2 then -t.2.2 + (if t.1 then 0 else 2) else t.2.2)
def regular (t : Idx) : Prop := 0 ≤ t.2.1 ∧ 0 ≤ t.2.2
/-- Global sections in the four-chart presentation: a polynomial tangent
field on each chart, with equal restrictions in common torus coordinates. -/
def tangentSections (k : Type*) [Field k] : Submodule k (Chart → Idx →₀ k) where
  carrier := {f | (∀ c t, ¬regular t → f c t = 0) ∧ ∀ c t, f c t = f (false,false) (change c t)}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨fun c t h => by simp [hf c t h, hg c t h], fun c t => by simp [Pi.add_apply, Finsupp.add_apply, hf' c t, hg' c t]⟩
  smul_mem' := by
    rintro a f ⟨hf,hf'⟩
    exact ⟨fun c t h => by simp [hf c t h], fun c t => by simp [Pi.smul_apply, Finsupp.smul_apply, hf' c t]⟩

theorem main : ∀ (k : Type*) [Field k] [IsAlgClosed k], Module.finrank k (tangentSections k) = 6 := by sorry
end OMA.S_mo_25668
