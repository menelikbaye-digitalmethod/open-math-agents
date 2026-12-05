import Mathlib

/-! # Spherical harmonics, sl₂, and algebra gradings
https://mathoverflow.net/questions/391275

We use the spherical harmonic realization of the summands: V₂ consists of
restrictions of linear forms, and V₄ of restrictions of harmonic homogeneous
quadratics. A quadratic xᵀAx has Laplacian 2 tr(A).
-/
namespace OMA.S_mo_391275

abbrev Sphere := {x : Fin 3 → ℝ // ∑ i, x i ^ 2 = 1}

def V2 : Set (Sphere → ℂ) := {f | ∃ a : Fin 3 → ℂ, ∀ x, f x = ∑ i, a i * (x.val i : ℂ)}

def V4 : Set (Sphere → ℂ) := {f | ∃ A : Fin 3 → Fin 3 → ℂ, (∑ i, A i i) = 0 ∧ ∀ x, f x = ∑ i, ∑ j, A i j * (x.val i : ℂ) * (x.val j : ℂ)}

theorem main : ∃ f ∈ V2, ∃ g ∈ V2, f * g ∉ V4 := by sorry

end OMA.S_mo_391275
