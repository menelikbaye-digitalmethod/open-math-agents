import Mathlib

/-! # Semistability of restrictions of a semistable vector bundle over a reducible nodal curve
https://mathoverflow.net/questions/387504

Use the one-node subbundle test. The common node fiber is V (the gluing identifies the two fibers). Each component profile lists (node subspace, Euler characteristic) of saturated subbundles. For a pair of subbundles the sheaf of matching sections is the kernel of the difference of evaluations at the node: its Euler characteristic is the sum minus the dimension of the sum of the node subspaces. Every subsheaf is contained in this kernel for its saturated component images, with quotient of finite length. Thus testing these pairs is equivalent to weighted semistability. On a smooth component ordinary semistability is the Euler-characteristic slope test on its profile.

A sufficient numerical condition in arbitrary rank: one component Euler characteristic lies at either endpoint of its Teixidor interval. Then both restrictions are semistable. -/
namespace OMA.S_mo_387504
abbrev Profile (V : Type*) [AddCommGroup V] [Module ℂ V] := Set (Submodule ℂ V × ℤ)

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A B : Profile V) (x y : ℤ) (w : ℝ),
    let r : ℝ := Module.finrank ℂ V
    let t : ℝ := x + (y : ℝ) - r
    let d := fun (U : Submodule ℂ V) => (Module.finrank ℂ U : ℝ)
    0 < r → 0 < w → w < 1 → (⊥, 0) ∈ A → (⊤, x) ∈ A → (⊥, 0) ∈ B → (⊤, y) ∈ B →
    (∀ a ∈ A, ∀ b ∈ B, r * ((a.2 : ℝ) + b.2 - d (a.1 ⊔ b.1)) ≤ t * (w * d a.1 + (1-w) * d b.1)) →
    ((x : ℝ) = w*t ∨ (x : ℝ) = w*t+r) →
    (∀ a ∈ A, r * a.2 ≤ (x : ℝ) * d a.1) ∧ (∀ b ∈ B, r * b.2 ≤ (y : ℝ) * d b.1) := by sorry
end OMA.S_mo_387504
