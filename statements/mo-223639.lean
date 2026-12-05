import Mathlib

/-!
MathOverflow 223639. A lower-degree polynomial with certified sublevel inclusion.
https://mathoverflow.net/questions/223639
Credit: @marcusbuffett

Expand the input about a chosen center (the variables below are
displacements). Keep its constant and linear terms, then add an explicit
positive multiple of the squared Euclidean norm. The result majorizes
the input on the unit ball and is strictly positive off that ball.
All coefficients are obtained by arithmetic on the expanded input.
-/
namespace OMA.S_mo_223639

def squareNorm {n} (x : Fin n → ℝ) := ∑ i, x i ^ 2

def linear {n} (a x : Fin n → ℝ) := ∑ i, a i * x i

def input {n m} (c : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (d : Fin m → ℕ) (v : ∀ j, Fin (d j) → Fin n) (x : Fin n → ℝ) : ℝ :=
  c + linear a x + ∑ j, b j * ∏ i, x (v j i)

noncomputable def quadratic {n m} (c : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :=
  c + linear a x + (1 + |c| + (∑ i, |a i|) + ∑ j, |b j|) * squareNorm x

theorem main : ∀ (n m : ℕ) (c : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (d : Fin m → ℕ) (v : ∀ j, Fin (d j) → Fin n), (∀ j, 2 ≤ d j) →
    (quadratic c a b 0 = input c a b d v 0) ∧
    (∀ x, squareNorm x ≤ 1 → input c a b d v x ≤ quadratic c a b x) ∧
    (∀ x, 1 ≤ squareNorm x → 0 < quadratic c a b x) ∧
    {x | quadratic c a b x ≤ 0} ⊆ {x | input c a b d v x ≤ 0} := by sorry
end OMA.S_mo_223639
