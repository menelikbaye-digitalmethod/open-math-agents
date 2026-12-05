import Mathlib

/-! # Kernel of the geometric intersection form
https://mathoverflow.net/questions/448379

We test the proposed assertion on the closed oriented two-torus. In winding
coordinates the free homotopy classes of maps from the circle are pairs of
integers (the fundamental group is abelian), iteration multiplies both
coordinates, and geometric intersection is the absolute determinant, including
for nonprimitive classes. No quotient by reversal is taken in free homotopy.
-/
namespace OMA.S_mo_448379
abbrev Curve := ℤ × ℤ
abbrev Chains := Curve →₀ ℤ
def geom (x y : Curve) : ℤ := |x.1 * y.2 - x.2 * y.1|
noncomputable def pairWith (y : Curve) : Chains →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun x => geom x y)
noncomputable def e (x : Curve) : Chains := Finsupp.single x 1
def relations : Set Chains := {r | ∃ (x : Curve) (n : ℕ), r = e (n • x) - (n : ℤ) • e x}
def prim (x : Curve) : Prop := ¬ ∃ (y : Curve) (n : ℕ), 1 < n ∧ x = n • y

theorem main : (∀ z : Chains, (∀ y, pairWith y z = 0) ↔ z ∈ Submodule.span ℤ relations) ∧
  (∀ z : Chains, (∀ x ∈ z.support, prim x) → (∀ y, prim y → pairWith y z = 0) → z = 0) := by sorry
end OMA.S_mo_448379
