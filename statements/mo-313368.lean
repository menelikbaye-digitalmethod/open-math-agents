import Mathlib

/-!
# A nonzero scalar example in a group algebra

Source: https://mathoverflow.net/questions/313368

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For any group, the group-algebra element (1/2)·1 is nonzero and has the
finite-support inverse (2/3)·1 for 1+α. The scalar Neumann series is also
summed explicitly. These facts provide the nonzero scalar example; the
formalization does not treat nonscalar α or a von Neumann algebra topology.
-/
namespace OMA.S_mo_313368

theorem main : ∀ {G : Type*} [Group G],
    let a : MonoidAlgebra ℂ G := MonoidAlgebra.single (1 : G) (1/2 : ℂ)
    let b : MonoidAlgebra ℂ G := MonoidAlgebra.single (1 : G) (2/3 : ℂ)
    a ≠ 0 ∧ (1+a)*b = 1 ∧
      HasSum (fun n : ℕ => (-1 : ℂ)^n * (1/2 : ℂ)^n) (2/3 : ℂ) := by
  sorry
end OMA.S_mo_313368
