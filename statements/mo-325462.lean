import Mathlib

/-!
# Continuous functions are dense in the bounded Borel functions for sigma(X, M)

Source: https://mathoverflow.net/questions/325462
Credit: @zarnab222-dev

X is the space of bounded Borel functions on [0,1] and M the space of finite Borel measures on
[0,1]; the question asks for the largest F in M such that C[0,1] is sequentially dense in X for
the weak topology sigma(X, F). In an update the asker states: If we asked C[0,1] be dense (not
sequentially dense) in (X, sigma(X, F)), then one could have taken simply F = M. Indeed, for any
finite set of measures mu_1, ..., mu_n from M we know that C[0,1] is dense in
L^1([0,1], |mu_1| + ... + |mu_n|). This file states that density claim for F = M in its
neighbourhood form: for every bounded Borel function f on [0,1], all finite (positive) Borel
measures mu_1, ..., mu_n on [0,1] and every eps > 0, there is a continuous g on [0,1] with
|integral g d mu_i - integral f d mu_i| < eps for every i. The interval is the subtype
Set.Icc 0 1 of R. Signed measures are not covered; for them one applies the statement to the
positive and negative parts. The sequential question itself is not addressed.
-/

namespace OMA.S_mo_325462

open MeasureTheory

theorem main : ∀ (f : Set.Icc (0 : ℝ) 1 → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    ∀ (n : ℕ) (μ : Fin n → Measure (Set.Icc (0 : ℝ) 1)), (∀ i, IsFiniteMeasure (μ i)) →
    ∀ ε : ℝ, 0 < ε → ∃ g : C(Set.Icc (0 : ℝ) 1, ℝ),
      ∀ i, |∫ x, g x ∂(μ i) - ∫ x, f x ∂(μ i)| < ε := by
  sorry

end OMA.S_mo_325462
