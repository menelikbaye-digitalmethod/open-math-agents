import Mathlib
/-! # Geometric meaning of gamma sets
https://mathoverflow.net/questions/74436

A polyhedral interpretation: Gamma is the category of real cubes with origin-fixing affine maps taking vertices to vertices. Thus a Gamma-set is a system of abstract cubes with restrictions along these geometric maps. (Origin-fixing affine maps are linear in the ambient coordinates.) -/
namespace OMA.S_mo_74436
abbrev P (n : ℕ) := Option (Fin n)
abbrev E (n : ℕ) := Fin n → ℝ
def vertex {n} (x : E n) := ∀ i, x i = 0 ∨ x i = 1
def pull {m n} (f : P m → P n) (x : E n) : E m := fun i => ((f (some i)).map x).getD 0

theorem main : (∀ m n (L : E n →ₗ[ℝ] E m), (∀ x, vertex x → vertex (L x)) ↔ ∃! f : P m → P n, f none = none ∧ ∀ x, L x = pull f x) ∧ (∀ m (x : E m), pull id x = x) ∧ (∀ m n k (f : P m → P n) (g : P n → P k), g none = none → ∀ x, pull (g ∘ f) x = pull f (pull g x)) := by sorry
end OMA.S_mo_74436
