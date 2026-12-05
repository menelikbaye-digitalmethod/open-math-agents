import Mathlib
/-! # How can I find the spectrum of this operator?
https://mathoverflow.net/questions/160534

The displayed differential expression does not determine a spectrum without a
coefficient and a domain (including endpoint conditions).  The theorem gives
uniform boundary-condition dependence and an additional coefficient dependence,
using smooth even constant coefficients and standard fourth-order endpoint
conditions. -/
namespace OMA.S_mo_160534

def eigen (h : ℝ) (L : ℝ → ℝ) (bc : (ℝ → ℝ) → Prop) (μ : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContDiff ℝ 4 f ∧ bc f ∧ (∃ x ∈ Set.Icc (-h) h, f x ≠ 0) ∧
    ∀ x ∈ Set.Icc (-h) h, iteratedDeriv 4 f x + deriv (fun s => L s * deriv f s) x = μ * f x

def evenCoeff (L : ℝ → ℝ) : Prop := ∀ s : ℝ, L (-s) = L s

def hinged (h : ℝ) (f : ℝ → ℝ) : Prop :=
  f (-h) = 0 ∧ f h = 0 ∧ iteratedDeriv 2 f (-h) = 0 ∧ iteratedDeriv 2 f h = 0

def periodicEnds (h : ℝ) (f : ℝ → ℝ) : Prop := ∀ n : ℕ, n < 4 → iteratedDeriv n f (-h) = iteratedDeriv n f h

theorem main :
  (∀ h : ℝ, 0 < h →
    eigen h (fun _ => 0) (periodicEnds h) 0 ∧
      ¬ eigen h (fun _ => 0) (hinged h) 0) ∧
  (∃ L₀ L₁ : ℝ → ℝ, evenCoeff L₀ ∧ evenCoeff L₁ ∧
    ¬ eigen Real.pi L₀ (hinged Real.pi) 0 ∧
    eigen Real.pi L₁ (hinged Real.pi) 0) := by sorry
end OMA.S_mo_160534
