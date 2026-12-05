import Mathlib
/-! # Can Orientability of Manifolds be Generalized to TSP Instances?
https://mathoverflow.net/questions/307030
Within every orientability class one can force any prescribed nearest-neighbor order without changing tour cost comparisons. -/
namespace OMA.S_mo_307030
abbrev V (n : ℕ) := Fin n
abbrev Weight (n : ℕ) := V n → V n → ℕ
def SymCost {n} (w : Weight n) := (∀ x y, w x y = w y x) ∧ (∀ x, w x x = 0) ∧ ∀ x y, x ≠ y → 0 < w x y
def maxPair {n} (w : Weight n) (a b c d : V n) := w a c + w b d ≤ w a b + w c d ∧ w a d + w b c ≤ w a b + w c d
def acceptable {n} (w : Weight n) (m : V n → V n) := Function.Involutive m ∧ (∀ x, m x ≠ x) ∧ ∀ x y, x ≠ y → m x ≠ y → ¬ maxPair w x (m x) y (m y)
def remAdj {n} (w : Weight n) (m : V n → V n) (x y : V n) := x ≠ y ∧ m x ≠ y ∧ ¬ maxPair w x y (m x) (m y)
def orientable {n} (w : Weight n) := ∀ m, acceptable w m → ¬ ∀ x y, Relation.ReflTransGen (remAdj w m) x y
def cost {n} (w : Weight n) (t : Equiv.Perm (V n)) := ∑ i, w (t i) (t (finRotate n i))
def greedy {n} (w : Weight n) (t : Equiv.Perm (V n)) := ∀ i j : V n, i.val + 1 < j.val → w (t i) (t (finRotate n i)) < w (t i) (t j)
theorem main : ∀ n : ℕ, 4 ≤ n → Even n → ∀ w : Weight n, SymCost w → ∀ t : Equiv.Perm (V n), ∃ u : Weight n, SymCost u ∧ (orientable u ↔ orientable w) ∧ (∃ C, ∀ s, cost u s = cost w s + C) ∧ greedy u t := by sorry
end OMA.S_mo_307030
