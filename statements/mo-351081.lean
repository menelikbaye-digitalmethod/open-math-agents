import Mathlib

/-! # Pointwise vs. local homotopy equivalences of continuous and smooth complexes of real vector bundles
https://mathoverflow.net/questions/351081

We use the cochain complex on the real line having the trivial real line bundle
in every integer degree and zero differential. A degreewise bundle map is
specified by scalar multipliers. Since the differential is zero, the two
chain homotopy inverse equations are precisely the two inverse equations.
-/
namespace OMA.S_mo_351081

def FiberEquiv (f : ℤ → ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ g : ℤ → ℝ, ∀ n, g n * f n x = 1 ∧ f n x * g n = 1

def EquivOn (f : ℤ → ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∃ g : ℤ → ℝ → ℝ, (∀ n, ContinuousOn (g n) U) ∧
    ∀ n x, x ∈ U → g n x * f n x = 1 ∧ f n x * g n x = 1

theorem main : ∃ f : ℤ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (f n)) ∧
    FiberEquiv f 0 ∧ ∀ U : Set ℝ, IsOpen U → 0 ∈ U → ¬ EquivOn f U := by sorry

end OMA.S_mo_351081
