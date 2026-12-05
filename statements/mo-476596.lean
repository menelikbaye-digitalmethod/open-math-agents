import Mathlib
/-! # Realizing arithmetic hierarchy in algebraic number theory
Source: https://mathoverflow.net/questions/476596

Every recursive four-variable matrix over natural numbers has a recursive
matrix over the number field ℚ, with exactly the same Π⁰₄ quantified truth
value, via one computable surjective coordinate map. Here recursive means
Mathlib's `Computable`, using its standard `Primcodable` instances.
-/
namespace OMA.S_mo_476596
 theorem main :
 ∃ e : ℚ → ℕ, Computable e ∧ Function.Surjective e ∧
 ∀ f : ℕ × (ℕ × (ℕ × ℕ)) → ℕ, Computable f →
 ∃ g : ℚ × (ℚ × (ℚ × ℚ)) → ℕ, Computable g ∧
 (∀ x y z w, g (x,y,z,w) = f (e x,e y,e z,e w)) ∧
 ((∀ x : ℕ, ∃ y : ℕ, ∀ z : ℕ, ∃ w : ℕ, f (x,y,z,w) = 0) ↔
  (∀ x : ℚ, ∃ y : ℚ, ∀ z : ℚ, ∃ w : ℚ, g (x,y,z,w) = 0)) := by sorry
end OMA.S_mo_476596
