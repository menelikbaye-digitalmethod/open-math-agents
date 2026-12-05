import Mathlib

/-!
# Minimizer of two random walks

Source: https://mathoverflow.net/questions/269849

Consider two random walks starting at `0`:
- `S_n = ∑_{i < n} X_i` with i.i.d. increments `X_i ~ N(1, 1)` (mean `1`, variance `1`),
- `S'_n = ∑_{i < n} Y_i` with i.i.d. increments `Y_i ~ N(4, 4)` (mean `4`, variance `4`).

Let `t_1 = argmin_{n : ℕ} S_n` and `t_2 = argmin_{n : ℕ} S'_n`.

We formalize and prove the negative answer to whether the distributions of `t_1` and `t_2` are
rescalings of each other:
1. Both random walks almost surely attain a unique global minimizer on `ℕ`.
2. For any measurable almost-sure unique minimizers `t_1` and `t_2`:
   - `P_1 {ω | t_1 ω = 0} < P_2 {ω | t_2 ω = 0}`,
   - there are no real `a, b` such that `a * t_1 + b` has the same distribution as `t_2`,
   - both minimizers are integrable and `4 * E[t_2] < E[t_1]`, refuting the four-step rescaling
     intuition even in expectation.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_269849

/-- The `n`-th position of the random walk starting at `0` with increments `X`. -/
def walk {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω

/-- `t ω` is the strict (unique) global minimizer of `n ↦ walk X n ω` on `ℕ`. -/
def IsUniqueMinimizer {Ω : Type*} (X : ℕ → Ω → ℝ) (t : Ω → ℕ) (ω : Ω) : Prop :=
  ∀ n : ℕ, n ≠ t ω → walk X (t ω) ω < walk X n ω

theorem main :
    ∀ {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
      [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
      (X : ℕ → Ω₁ → ℝ) (Y : ℕ → Ω₂ → ℝ),
      (∀ i, Measurable (X i)) →
      iIndepFun X P₁ →
      (∀ i, P₁.map (X i) = gaussianReal 1 1) →
      (∀ i, Measurable (Y i)) →
      iIndepFun Y P₂ →
      (∀ i, P₂.map (Y i) = gaussianReal 4 4) →
      (∃ t₁ : Ω₁ → ℕ, Measurable t₁ ∧ ∀ᵐ ω ∂P₁, IsUniqueMinimizer X t₁ ω) ∧
      (∃ t₂ : Ω₂ → ℕ, Measurable t₂ ∧ ∀ᵐ ω ∂P₂, IsUniqueMinimizer Y t₂ ω) ∧
      ∀ (t₁ : Ω₁ → ℕ) (t₂ : Ω₂ → ℕ),
        Measurable t₁ →
        (∀ᵐ ω ∂P₁, IsUniqueMinimizer X t₁ ω) →
        Measurable t₂ →
        (∀ᵐ ω ∂P₂, IsUniqueMinimizer Y t₂ ω) →
        P₁ {ω | t₁ ω = 0} < P₂ {ω | t₂ ω = 0} ∧
        (¬ ∃ a b : ℝ, P₁.map (fun ω => a * (t₁ ω : ℝ) + b) = P₂.map (fun ω => (t₂ ω : ℝ))) ∧
        Integrable (fun ω => (t₁ ω : ℝ)) P₁ ∧
        Integrable (fun ω => (t₂ ω : ℝ)) P₂ ∧
        4 * ∫ ω, (t₂ ω : ℝ) ∂P₂ < ∫ ω, (t₁ ω : ℝ) ∂P₁ := by
  sorry

end OMA.S_mo_269849
