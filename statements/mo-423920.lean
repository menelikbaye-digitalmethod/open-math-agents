import Mathlib

/-! # Relation between closed curve cones of small Q-factorial modifications
https://mathoverflow.net/questions/423920

Numerical-space formulation. Transport the divisor spaces to `D = N¹(X)ℝ`
by strict transform and the curve spaces to its dual by the contragredient
identifications. Index the nef chambers including the original model `o`.
`kleiman` and `nef_test` express closed-curve/nef duality on each model.
-/
namespace OMA.S_mo_423920

def polar {D : Type*} [AddCommGroup D] [Module ℝ D] (s : Set D) : Set (Module.Dual ℝ D) :=
  {c | ∀ d ∈ s, 0 ≤ c d}

theorem main : ∀ {D I : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D] [Finite I]
    (o : I) (nef : I → Set D) (curves : I → Set (Module.Dual ℝ D)) (mov : Set D)
    (chambers : mov = ⋃ i, nef i)
    (kleiman : ∀ i, curves i = polar (nef i))
    (nef_test : ∀ i, nef i = {d | ∀ c ∈ curves i, 0 ≤ c d}),
    polar mov = ⋂ i, curves i ∧
    ∀ i, (curves i ⊆ curves o ↔ nef o ⊆ nef i) ∧
         (curves o ⊆ curves i ↔ nef i ⊆ nef o) := by sorry

end OMA.S_mo_423920
