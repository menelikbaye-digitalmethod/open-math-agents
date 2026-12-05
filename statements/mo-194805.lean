import Mathlib

/-!
# Comparing two weighted sums over a finite-field polynomial ring

Source: https://mathoverflow.net/questions/194805

With r = q^(-γ), the inequality below gives S' ≤ (4 q^(2γ)) S whenever
the sums are finite. The sums are defined as extended nonnegative reals.
-/

open scoped ENNReal

namespace OMA.S_mo_194805

structure Five (K : Type) [Semiring K] where
  x₁ : Polynomial K
  x₂ : Polynomial K
  x₃ : Polynomial K
  x₅ : Polynomial K
  x₆ : Polynomial K

def Five.nonzero {K : Type} [Field K] (p : Five K) : Prop :=
  p.x₁ ≠ 0 ∧ p.x₂ ≠ 0 ∧ p.x₃ ≠ 0 ∧ p.x₅ ≠ 0 ∧ p.x₆ ≠ 0

def Five.totalDegree {K : Type} [Field K] (p : Five K) : ℕ :=
  p.x₁.natDegree + p.x₂.natDegree + p.x₃.natDegree + p.x₅.natDegree + p.x₆.natDegree

def Source {K : Type} [Field K] (n : Polynomial K) :=
  {p : Five K // p.nonzero ∧ p.x₁ + p.x₂ + p.x₃ = n ∧ p.x₁ + p.x₂ = p.x₅ + p.x₆}

def Target {K : Type} [Field K] (n : Polynomial K) :=
  {p : Five K × Polynomial K // p.1.nonzero ∧ p.2 ≠ 0 ∧
    p.1.x₁ + p.1.x₂ + p.1.x₃ = n ∧ p.1.x₁ + p.2 = p.1.x₅ + p.1.x₆}

theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (γ : ℝ), 0 < γ → ∀ n : Polynomial K,
      let r := ENNReal.ofReal ((Fintype.card K : ℝ) ^ (-γ))
      r ^ 2 * (∑' p : Source n, r ^ p.val.totalDegree) ≤
        4 * (∑' p : Target n, r ^ (p.val.1.totalDegree + p.val.2.natDegree)) := by sorry

end OMA.S_mo_194805
