import Mathlib
/-! # Second-order perturbation expansion for singular value decomposition
https://mathoverflow.net/questions/243472 -/
namespace OMA.S_mo_243472
open Filter Asymptotics
abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

def IsSVD {n m : ℕ} (A : Mat n m) (U : Mat n n) (D : Mat n m) (V : Mat m m) : Prop :=
  U.transpose * U = 1 ∧ V.transpose * V = 1 ∧
  (∀ i j, i.val ≠ j.val → D i j = 0) ∧ (∀ i j, 0 ≤ D i j) ∧ A = U * D * V.transpose

def TaylorTwo (f : ℝ → ℝ) : Prop := ∃ a b : ℝ, HasDerivAt f a 0 ∧
  (fun t => f t - (f 0 + a*t + b*t^2)) =o[nhds 0] (fun t => t^2)

theorem main : ∀ (n m : ℕ) (A P : Mat n m) (U : Mat n n) (D : Mat n m) (V : Mat m m),
  IsSVD A U D V → ∃ (u : ℝ → Mat n n) (d : ℝ → Mat n m) (v : ℝ → Mat m m),
  u 0 = U ∧ d 0 = D ∧ v 0 = V ∧ (∀ᶠ t in nhds 0, IsSVD (A + t • P) (u t) (d t) (v t)) ∧
  (∀ i j, TaylorTwo (fun t => u t i j)) ∧ (∀ i j, TaylorTwo (fun t => d t i j)) ∧
  (∀ i j, TaylorTwo (fun t => v t i j)) := by sorry
end OMA.S_mo_243472
