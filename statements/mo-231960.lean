import Mathlib
/-! # All pairs shortest path with maximum distance
https://mathoverflow.net/questions/231960 -/
namespace OMA.S_mo_231960
inductive Route {V W : Type} [Zero W] [Add W] (edge : V → V → Option W) : List V → V → V → List V → W → Prop
| stop {seen x} : Route edge seen x x [] 0
| step {seen x y z p a b} : y ∉ seen → edge x y = some a → Route edge (y::seen) y z p b → Route edge seen x z (y::p) (a+b)
variable {n : Nat} {W : Type} [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
/-- Vertices are numbered; lists of path vertices omit the starting vertex. -/
theorem main : ∃ alg : (Fin n → Fin n → Option W) → W → Fin n → Fin n → Option (List (Fin n) × W), ∀ e T, (∀ x y, e x y = e y x) → (∀ x y a, e x y = some a → 0 ≤ a) → ∀ s t, (alg e T s t = none ↔ ¬ ∃ p d, Route e [s] s t p d ∧ d < T) ∧ ∀ p d, alg e T s t = some (p,d) → Route e [s] s t p d ∧ d < T ∧ ∀ q b, Route e [s] s t q b → d ≤ b := by sorry
end OMA.S_mo_231960
