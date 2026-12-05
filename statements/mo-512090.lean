import Mathlib

/-!
# Sparse Müntz systems on an increasing sequence and its limit

Source: https://mathoverflow.net/questions/512090
Credit: @shingokmg

The discussion asks how completeness on a single increasing sequence
depends on its exponents once the reciprocal sum converges. We state
the question suggested by the author's two examples in a weighted
L² space for uniform approximation on the same compact set. The
monomials use the positive exponents in the question.
-/

namespace OMA.S_mo_512090

open Filter

def pointSet (x : ℕ → ℝ) : Set ℝ := insert 1 (Set.range x)

def SparseExponents (e : ℕ → ℝ) : Prop :=
  StrictMono e ∧ (∀ j, 0 < e j) ∧ Summable (fun j => (e j)⁻¹)

def UniformlyComplete (K : Set ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ (f : ContinuousMap K ℝ) (ε : ℝ), 0 < ε →
    ∃ (s : Finset ℕ) (a : ℕ → ℝ), ∀ x : K,
      |f x - ∑ j ∈ s, a j * Real.rpow (x : ℝ) (e j)| < ε

theorem main : ∃ x : ℕ → ℝ,
    StrictMono x ∧ (∀ i, 0 < x i ∧ x i < 1) ∧ Tendsto x atTop (nhds 1) ∧
    ∃ eDense eNonDense : ℕ → ℝ,
      SparseExponents eDense ∧ SparseExponents eNonDense ∧
      UniformlyComplete (pointSet x) eDense ∧
      ¬ UniformlyComplete (pointSet x) eNonDense := by
  sorry

end OMA.S_mo_512090
