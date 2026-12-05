import Mathlib

/-!
# Lower-tail large deviations for the log-Gamma polymer

Source: Claeys and Mauersberger, https://arxiv.org/abs/2410.18818
Credit: @romechenko

Conjecture 1.1 with the model and rate function from (1.1) and (1.8)–(1.10).
Index the square from zero, so a parameter d represents a square of side
length n = d + 1. The cutoff is the infimum of the positive solutions of
(1.8), which is a singleton in the stated range by Proposition 3.4.
-/

namespace OMA.S_arxiv_2410_18818

open MeasureTheory
open scoped BigOperators ENNReal

abbrev Site (d : ℕ) := Fin (d + 1) × Fin (d + 1)
abbrev Path (d : ℕ) := Fin (2 * d + 1) → Site d

def IsUpRight {d : ℕ} (p : Path d) : Prop :=
  p 0 = (0, 0) ∧ p (Fin.last (2 * d)) = (Fin.last d, Fin.last d) ∧
    ∀ i : Fin (2 * d),
      let a := p i.castSucc
      let b := p i.succ
      (b.1.val = a.1.val + 1 ∧ b.2 = a.2) ∨
        (b.1 = a.1 ∧ b.2.val = a.2.val + 1)

noncomputable def partitionFunction {d : ℕ} (weights : Site d → ℝ) : ℝ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (fun p : Path d => IsUpRight p), ∏ i, weights (p i)

noncomputable def weightLaw (θ : ℝ) : Measure ℝ :=
  volume.withDensity fun x =>
    ENNReal.ofReal (if 0 < x then
      Real.rpow x (-2 * θ - 1) * Real.exp (-1 / x) / Real.Gamma (2 * θ)
      else 0)

noncomputable def normalizedLogTail (d : ℕ) (s θ : ℝ) : ℝ :=
  let n : ℝ := d + 1
  let law : Measure (Site d → ℝ) := Measure.pi (fun _ => weightLaw θ)
  show ℝ from -Real.log ((law {w | Real.log (partitionFunction w) ≤ 2 * n * s / θ}).toReal) / n ^ 2

noncomputable def typicalLevel (θ : ℝ) : ℝ :=
  -θ * (Complex.digamma (θ : ℂ)).re

/-- The two digamma values in (1.8) are complex conjugates. -/
noncomputable def digammaTerm (s θ b u : ℝ) : ℝ :=
  2 * θ * (Complex.digamma ((θ : ℂ) + Complex.I * ((u * θ * b / 2 : ℝ) : ℂ))).re + 2 * s

noncomputable def cutoff (s θ : ℝ) : ℝ :=
  sInf {b : ℝ | 0 < b ∧
    (∫ u in (0 : ℝ)..1, digammaTerm s θ b u / (Real.pi * Real.sqrt (1 - u ^ 2))) = 0}

noncomputable def rateIntegrand (s θ : ℝ) : ℝ :=
  let b := cutoff s θ
  b ^ 2 * (∫ u in (0 : ℝ)..1, digammaTerm s θ b u * Real.sqrt (1 - u ^ 2) / (2 * Real.pi))

noncomputable def rateFunction (s θ : ℝ) : ℝ :=
  -(∫ t in s..typicalLevel θ, rateIntegrand t θ)

theorem main :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ N : ℕ, ∀ d : ℕ, N ≤ d →
          ∀ θ s : ℝ, 0 < θ → θ < θ₀ → ε < s → s < typicalLevel θ →
            |normalizedLogTail d s θ - rateFunction s θ| < δ := by
  sorry

end OMA.S_arxiv_2410_18818
