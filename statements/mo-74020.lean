import Mathlib

/-! # A nonlinear system with special structure
https://mathoverflow.net/questions/74020

Exact-data characteristic transport gives a solution on every regular chart.
The given hypotheses do not guarantee determination from boundary ratios,
uniform stability under ratio noise, or solvability at singular nodes.
-/
namespace OMA.S_mo_74020
noncomputable section
abbrev P := ℝ × ℝ

def square : Set P := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1

def dx (z : P → ℝ) (p : P) := fderiv ℝ z p (1,0)
def dy (z : P → ℝ) (p : P) := fderiv ℝ z p (0,1)
def ratio (z : P → ℝ) (p : P) := dx z p / dy z p

def SolvesAt (a b c d z : P → ℝ) (p : P) : Prop :=
  DifferentiableAt ℝ z p ∧ c p * z p + d p ≠ 0 ∧ dy z p ≠ 0 ∧
    (a p * z p + b p) / (c p * z p + d p) = ratio z p

theorem main :
    (∀ (a b c d : P → ℝ) (g : ℝ → ℝ) (X : P → P) (L : P → ℝ) (U : Set P),
      IsOpen U → Differentiable ℝ g → (∀ q ∈ U, DifferentiableAt ℝ L (X q)) →
      (∀ q ∈ U, L (X q) = q.1) →
      (∀ q ∈ U, HasDerivAt (fun t => X (q.1,t))
        (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) q.2) →
      ∃ z : P → ℝ, (∀ s : ℝ, (s,0) ∈ U → z (X (s,0)) = g s) ∧
        ∀ q ∈ U, let p := X q; DifferentiableAt ℝ z p ∧ z p = g q.1 ∧
          (c p * z p + d p ≠ 0 → dy z p ≠ 0 → SolvesAt a b c d z p)) ∧
    -- Identical ratios even on the entire square need not determine any node.
    (∃ a b c d : P → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
      ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧ ∀ K : ℝ, ∃ z w : P → ℝ,
      ContDiff ℝ ⊤ z ∧ ContDiff ℝ ⊤ w ∧ ∀ p : P,
        SolvesAt a b c d z p ∧ SolvesAt a b c d w p ∧
        ratio z p = ratio w p ∧ w p - z p = K) ∧
    -- Uniformly small perturbations of the ratios (in particular at the boundary)
    -- can mask order-one changes at every grid node, even with invertible ratios.
    (∀ ε : ℝ, 0 < ε → ∃ a b c d z w : P → ℝ,
      ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧ ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧
      ContDiff ℝ ⊤ z ∧ ContDiff ℝ ⊤ w ∧
      ∀ p ∈ square, a p * d p - b p * c p ≠ 0 ∧
        SolvesAt a b c d z p ∧ SolvesAt a b c d w p ∧
        |ratio z p - ratio w p| < ε ∧ 1 ≤ |z p - w p|) ∧
    -- An isolated singular node can make the original quotient unsolvable.
    (∃ a b c d z : P → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
      ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧ ContDiff ℝ ⊤ z ∧
      (∀ p : P, p ≠ (0,0) → SolvesAt a b c d z p) ∧
      ∀ w : P → ℝ, ¬ SolvesAt a b c d w (0,0)) := by sorry
end
end OMA.S_mo_74020
