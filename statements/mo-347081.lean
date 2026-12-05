import Mathlib

namespace OMA.S_mo_347081

open MeasureTheory ProbabilityTheory

/--
Let $X_1, \dots, X_n$ be independent Gaussians with $X_k \sim N(\mu_k, 1)$,
$Z = \max_{1 \le k \le n} X_k$, and $M = \max_{1 \le k \le n} \mu_k$.
We establish expectation bounds, upper- and lower-tail concentration bounds, and a
quantitative comparison bound for the expectation gap between one shifted mean
$(\mu_1 = \dots = \mu_{n-1} = 0, \mu_n = \mu \ge 0)$ and the all-zero-means case.
-/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (n : ℕ) (hn : 0 < n) (μ : Fin n → ℝ) (X : Fin n → Ω → ℝ),
      (∀ k, Measurable (X k)) →
      iIndepFun X P →
      (∀ k, P.map (X k) = gaussianReal (μ k) 1) →
      let Z : Ω → ℝ := fun ω => Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k => X k ω)
      let M : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ μ
      Integrable Z P ∧
      M ≤ ∫ ω, Z ω ∂P ∧
      (∀ lam : ℝ, 0 < lam →
        ∫ ω, Z ω ∂P ≤ Real.log (∑ k : Fin n, Real.exp (lam * μ k)) / lam + lam / 2) ∧
      ∫ ω, Z ω ∂P ≤ M + Real.sqrt (2 * Real.log n) ∧
      (∀ t : ℝ, 0 ≤ t →
        (P {ω | M + Real.sqrt (2 * Real.log n) + t ≤ Z ω}).toReal ≤ Real.exp (-t ^ 2 / 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        (P {ω | Z ω ≤ M - t}).toReal ≤ Real.exp (-t ^ 2 / 2)) ∧
      (∀ (μₙ : ℝ), 0 ≤ μₙ → 2 ≤ n →
        (∀ k : Fin n, μ k = if k.val + 1 < n then 0 else μₙ) →
        let Y : Fin n → Ω → ℝ := fun k ω =>
          if k.val + 1 < n then X k ω else X k ω - μₙ
        let Z₀ : Ω → ℝ := fun ω =>
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k => Y k ω)
        Integrable Z₀ P ∧
        0 ≤ ∫ ω, Z ω ∂P - ∫ ω, Z₀ ω ∂P ∧
        ∫ ω, Z ω ∂P - ∫ ω, Z₀ ω ∂P ≤ μₙ ∧
        (μₙ ≤ Real.sqrt (Real.log (n - 1 : ℝ) / 2) →
          ∫ ω, Z ω ∂P - ∫ ω, Z₀ ω ∂P ≤
            μₙ * (Real.exp (-Real.sqrt (n - 1 : ℝ) / (3 * Real.exp 1)) +
              Real.exp (-(Real.sqrt (Real.log (n - 1 : ℝ) / 2) - μₙ) ^ 2 / 2)))) := by
  sorry

end OMA.S_mo_347081
