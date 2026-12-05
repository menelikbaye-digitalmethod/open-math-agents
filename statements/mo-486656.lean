import Mathlib

/-!
# A zero-set test for local generating functions in the plane
Source: https://mathoverflow.net/questions/486656
Credit: @RGerhardt-Pressmind. We work with smooth germs at the origin.
Write x dy - dφ = A dx + B dy. At least one of A,B has nonzero
differential there because the exterior derivative is dx ∧ dy.
Test either regular coefficient: its local zero set must be contained in
the zero set of the other coefficient. The values of both coefficients at
the origin must vanish. This spells out when the factorization discussed
by Robert Bryant on the source page exists. An area-preserving map germ is
a local diffeomorphism by the inverse function theorem.
-/
namespace OMA.S_mo_486656
noncomputable section
open Filter
open scoped Topology ContDiff

abbrev Plane := ℝ × ℝ
abbrev GermFun := Plane → ℝ

def dx (f : GermFun) (z : Plane) := (fderiv ℝ f z) (1,0)
def dy (f : GermFun) (z : Plane) := (fderiv ℝ f z) (0,1)
def A (φ : GermFun) (z : Plane) := -dx φ z
def B (φ : GermFun) (z : Plane) := z.1 - dy φ z
/-- Smooth on a common neighborhood for every derivative order. -/
def smooth (f : GermFun) := ∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ f z
def jac (u v : GermFun) (z : Plane) := dx u z * dy v z - dy u z * dx v z

def Generates (φ : GermFun) : Prop :=
  ∃ u v : GermFun, smooth u ∧ smooth v ∧ u 0 = 0 ∧ v 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0 : Plane), jac u v z = 1 ∧
      A φ z = u z * dx v z ∧ B φ z = u z * dy v z

def Tests (a b : GermFun) : Prop :=
  fderiv ℝ a 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 (0 : Plane), a z = 0 → b z = 0

def Criterion (φ : GermFun) : Prop :=
  A φ 0 = 0 ∧ B φ 0 = 0 ∧ (Tests (A φ) (B φ) ∨ Tests (B φ) (A φ))

theorem main : ∀ φ : GermFun, smooth φ → (Generates φ ↔ Criterion φ) := by
  sorry

end
end OMA.S_mo_486656
