import Mathlib

/-!
# Seeking insights on bounded set positive solutions for a set of linear systems in $\mathbb{R}^n$

Source: https://mathoverflow.net/questions/460433 (Diego Fonseca, 15 December 2023)
Credit: @sobrien032

> Conjecture $\ddagger$: Assuming $\mathcal{B}_{A}\neq\emptyset$, there should exist a bounded
> set $\mathcal{Y}\subset\mathbb{R}^{n}_{+}$ such that $\mathcal{Y}\cap \mathcal{Y}_{b}\neq\emptyset$
> for every $b\in\mathcal{B}_{A}$.

`main` states Conjecture $\ddagger$.

* The dimensions `k`, `m`, and `n` are finite natural numbers. The spaces are real
  coordinate spaces `Fin k → ℝ`, `Fin m → ℝ`, and `Fin n → ℝ` with their usual
  finite-product topology. The matrix is real and acts by `Matrix.mulVec`.
* `nonnegativeOrthant n` is $\mathbb{R}^n_+$, including zero coordinates as
  clarified by Diego Fonseca in the question's comments. `solutionFiber A f b`
  is $\mathcal{Y}_b$, and `feasibleParameters A f B` is $\mathcal{B}_A$.
* `f` is continuous on its whole domain, and `B` is compact. Boundedness is
  `Bornology.IsBounded` for the finite-product norm, equivalent to boundedness
  for the Euclidean norm.
* The union of all fibers is background terminology. The requests for a review
  of the posted argument, a simpler proof and references do not add a
  mathematical condition to the conjecture.
-/

namespace OMA.S_mo_460433

def nonnegativeOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  {y | ∀ i, 0 ≤ y i}

def solutionFiber {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin k → ℝ) → (Fin m → ℝ)) (b : Fin k → ℝ) : Set (Fin n → ℝ) :=
  {y | y ∈ nonnegativeOrthant n ∧ A.mulVec y = f b}

def feasibleParameters {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin k → ℝ) → (Fin m → ℝ)) (B : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {b ∈ B | (solutionFiber A f b).Nonempty}

theorem main : ∀ (k m n : ℕ) (f : (Fin k → ℝ) → (Fin m → ℝ))
    (B : Set (Fin k → ℝ)) (A : Matrix (Fin m) (Fin n) ℝ),
    Continuous f → IsCompact B → (feasibleParameters A f B).Nonempty →
    ∃ Y : Set (Fin n → ℝ), Bornology.IsBounded Y ∧ Y ⊆ nonnegativeOrthant n ∧
      ∀ b ∈ feasibleParameters A f B, (Y ∩ solutionFiber A f b).Nonempty := by
  sorry

end OMA.S_mo_460433
