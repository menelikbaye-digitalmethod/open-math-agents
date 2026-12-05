import Mathlib
/-! # Quivers as noncommutative curves
https://mathoverflow.net/questions/392724

Genus subquestion: the constant rank-one representation plays the role of the structure sheaf. Its framed self-extensions in vertexwise split coordinates have arrow matrices [[1,a],[0,1]]. Intertwiners inducing the identity on subobject and quotient are shears at the vertices. We identify the resulting extension classes with graph cohomology and compute their dimension. -/
namespace OMA.S_mo_392724
noncomputable section
variable {V E : Type} (s t : E → V)
def cob : (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun f e := f (t e) - f (s e)
  map_add' f g := by ext; simp; ring
  map_smul' r f := by ext; simp; ring
abbrev Components := Quot (fun x y : V => ∃ e, s e = x ∧ t e = y)
abbrev HOne := (E → ℚ) ⧸ LinearMap.range (cob s t)
def shear (u : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1,u;0,1]
def extensionEquiv (a b : E → ℚ) := ∃ g : V → ℚ, ∀ e,
  shear (g (t e)) * shear (a e) = shear (b e) * shear (g (s e))
theorem main : ∀ (V E : Type) [Fintype V] [Fintype E] (s t : E → V),
    (∀ a b : E → ℚ, extensionEquiv s t a b ↔
      (Submodule.Quotient.mk a : HOne s t) = Submodule.Quotient.mk b) ∧
    Module.finrank ℚ (HOne s t) + Fintype.card V = Fintype.card E + Nat.card (Components s t) := by sorry
end
end OMA.S_mo_392724
