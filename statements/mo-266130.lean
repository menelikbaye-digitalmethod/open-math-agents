import Mathlib
/-! # Generalized Stallings theorem
Source: https://mathoverflow.net/questions/266130
A negative extrapolation to abelian groups with ordinary projective dimension:
for every n ≥ 2, Z/n has a length-one free resolution but is not free.
The injective first map, exactness, and surjective last map explicitly express
projective dimension at most one, since both resolving modules are free Z-modules.
-/
namespace OMA.S_mo_266130
theorem main : ∀ n : ℕ, 2 ≤ n →
  ∃ (f : ℤ →ₗ[ℤ] ℤ) (g : ℤ →ₗ[ℤ] ZMod n),
    Module.Free ℤ ℤ ∧ Function.Injective f ∧ Function.Exact f g ∧
    Function.Surjective g ∧ ¬ Module.Free ℤ (ZMod n) := by sorry
end OMA.S_mo_266130
