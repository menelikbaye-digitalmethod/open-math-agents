import Mathlib
/-! # On relative commutant inside crossed product
https://mathoverflow.net/questions/342588

Matrix-entry description in the regular representation. `d` and `u` are the diagonal and left translation generators, specified by their coordinate formulas. Double commutants denote generated von Neumann algebras.
-/
namespace OMA.S_mo_342588
noncomputable section
abbrev K (G H : Type*) [NormedAddCommGroup H] := lp (fun _ : G => H) 2
variable {G H : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev Op (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] := V →L[ℂ] V
def entry (x : Op (K G H)) (i j : G) (v : H) : H := x (lp.single 2 j v) i
abbrev C {A : Type*} [Mul A] (s : Set A) := Set.centralizer s
theorem main : ∀ (M : VonNeumannAlgebra H) (α : G →* (M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra))
    (d : M.toStarSubalgebra → Op (K G H)) (u : G → Op (K G H)),
    (∀ a (f : K G H) i, d a f i = ((α i⁻¹ a : M.toStarSubalgebra) : Op H) (f i)) →
    (∀ h (f : K G H) i, u h f i = f (h⁻¹ * i)) →
    let P := C (C (Set.range d ∪ Set.range u))
    (C (Set.range d) ∩ P = {x ∈ P | ∀ a i j v, ((α i⁻¹ a : M.toStarSubalgebra) : Op H) (entry x i j v) = entry x i j (((α j⁻¹ a : M.toStarSubalgebra) : Op H) v)}) ∧
    (C (C (C (Set.range u))) ∩ P = {x ∈ P | ∀ h i j v, entry x (h*i) (h*j) v = entry x i j v}) := by sorry
end
end OMA.S_mo_342588
