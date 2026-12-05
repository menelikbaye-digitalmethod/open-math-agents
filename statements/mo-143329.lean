import Mathlib

namespace OMA.S_mo_143329

open MeasureTheory ProbabilityTheory

/--
Suppose $X_1 \sim D_{s_1}$ and $X_2 \sim D_{s_2}$ are independent discrete Gaussian random
variables on $\mathbb{Z}$ with p.m.f. $D_s(k) = \exp(-k^2 / s^2) / Z_s$, where
$Z_s = \sum_{k \in \mathbb{Z}} \exp(-k^2 / s^2)$.
We prove that the product $X_1 X_2$ has finite exponential moments for all $0 < \lambda < 2/(s_1 s_2)$
and satisfies exponential (sub-exponential) upper tail bounds at every rate $\lambda < 2/(s_1 s_2)$,
together with a matching lower tail bound at quadratic points $t = k^2$ showing that $X_1 X_2$
is not sub-Gaussian.
-/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (s₁ s₂ : ℝ), 0 < s₁ → 0 < s₂ →
      let rho : ℝ → ℤ → ℝ := fun s k => Real.exp (-(k : ℝ) ^ 2 / s ^ 2)
      let Z : ℝ → ℝ := fun s => ∑' k : ℤ, rho s k
      ∀ (X₁ X₂ : Ω → ℤ),
      Measurable X₁ → Measurable X₂ → IndepFun X₁ X₂ P →
      (∀ k : ℤ, (P {ω | X₁ ω = k}).toReal = rho s₁ k / Z s₁) →
      (∀ k : ℤ, (P {ω | X₂ ω = k}).toReal = rho s₂ k / Z s₂) →
      (∀ lam : ℝ, 0 < lam → lam < 2 / (s₁ * s₂) →
        Integrable (fun ω => Real.exp (lam * |(X₁ ω : ℝ) * X₂ ω|)) P ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
          (P {ω | t ≤ |(X₁ ω : ℝ) * X₂ ω|}).toReal ≤ C * Real.exp (-lam * t)) ∧
      (∀ k : ℕ,
        (Z s₁ * Z s₂)⁻¹ * Real.exp (-(s₁⁻¹ ^ 2 + s₂⁻¹ ^ 2) * (k : ℝ) ^ 2) ≤
          (P {ω | (k : ℝ) ^ 2 ≤ |(X₁ ω : ℝ) * X₂ ω|}).toReal) ∧
      (¬ ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        (P {ω | t ≤ |(X₁ ω : ℝ) * X₂ ω|}).toReal ≤ C * Real.exp (-c * t ^ 2)) := by
  sorry

end OMA.S_mo_143329
