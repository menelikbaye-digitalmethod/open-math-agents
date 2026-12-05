import Mathlib
/-! # Boundedness of the zero level indicators in BV
https://mathoverflow.net/questions/355109

Counterexample on the smooth bounded interval (0,1). For globally smooth functions the classical derivatives compute the Sobolev norm. In one dimension the essential variation is the infimum over a.e. representatives of the pointwise variation (sums of increments over ordered disjoint intervals).
-/
namespace OMA.S_mo_355109
open MeasureTheory Set Filter
abbrev D := Ioo (0:ℝ) 1
noncomputable def z (f : ℝ → ℝ) (x : ℝ) : ℝ := if f x = 0 then 1 else 0

def VarBound (u : ℝ → ℝ) (C : ℝ) := ∃ v : ℝ → ℝ, (∀ᵐ x ∂volume.restrict D, v x = u x) ∧ ∀ (k : ℕ) (a b : ℕ → ℝ), (∀ i < k, a i ∈ D ∧ b i ∈ D ∧ a i < b i) → (∀ i, i+1 < k → b i ≤ a (i+1)) → ∑ i ∈ Finset.range k, |v (b i) - v (a i)| ≤ C

theorem main : ∃ f : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ (↑(⊤ : ℕ∞)) (f n)) ∧ (∀ n x, 0 ≤ f n x) ∧ (∃ C : ℝ, ∀ n, (∀ x ∈ Icc (0:ℝ) 1, |f n x| ≤ C) ∧ (∫ x in D, (f n x)^2 + (deriv (f n) x)^2 + (deriv (deriv (f n)) x)^2) ≤ C) ∧ (∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧ ∀ h : ℝ → ℝ, IntegrableOn h D → Tendsto (fun n => ∫ x in D, h x * z (f n) x) atTop (nhds (∫ x in D, h x * g x))) ∧ ¬ ∃ C, ∀ n, VarBound (z (f n)) C := by sorry
end OMA.S_mo_355109
