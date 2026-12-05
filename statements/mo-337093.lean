import Mathlib

namespace OMA.S_mo_337093

noncomputable def σ : ℝ := 2 / (3 * Real.sqrt 3)
noncomputable def xstar : ℝ := 1 / Real.sqrt 3

noncomputable def P : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, x => x 0
  | n + 1, x => (P n (fun i => x i.castSucc)) ^ 3 + σ * x (Fin.last (n + 1))

noncomputable def Q (n : ℕ) (ε : ℝ) : ENNReal :=
  MeasureTheory.volume
    (Set.Icc (fun _ : Fin (n + 1) => (-1 : ℝ)) (fun _ => 1) ∩
      P n ⁻¹' Set.Ioo (xstar - ε) (xstar + ε))

/-- Estimating the measure of a pre-image of a polynomial.
Source: https://mathoverflow.net/questions/337093.
The cubic has two distinct real roots, contrary to the source's uniqueness claim.
Here xstar is its unique root in [-1,1]. The measure is unnormalized Lebesgue
measure on the full (n+1)-dimensional cube. -/
theorem main :
    (∀ x : ℝ, x ^ 3 + σ = x ↔ x = xstar ∨ x = -2 * xstar) ∧
    (∃! x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 ∧ x ^ 3 + σ = x) ∧
    ∀ ε : ℝ, 0 < ε →
      (∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ n ≥ k,
        ENNReal.ofReal (c * 2 ^ n) ≤ Q n ε ∧ Q n ε ≤ ENNReal.ofReal (2 ^ (n + 1))) ∧
      ¬ (∃ i₀ : ℕ, ∀ i > i₀, Q (i + 1) ε ≤ Q i ε) := by
  sorry
end OMA.S_mo_337093
