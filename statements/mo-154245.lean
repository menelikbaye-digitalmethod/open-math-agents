import Mathlib

/-!
# Asymptotic symmetry of row averages in a triangular array

Source: https://mathoverflow.net/questions/154245
Credit: @harryxo

The question asks whether the row averages of independent positive random
variables with common mean $m$ and row-$i$ variance $i^c-1$, where $0<c<1$,
converge in distribution to a law symmetric about its mean. The limiting law
is the point mass at $m$.

Formalization notes:
* Row index `n` represents the source's row `n+1`, with exactly `n+1` entries.
* The array lives on a probability space. Joint independence uses the dependent
  pair of row and position. Entries in each row have the same law.
* The variables are positive almost surely. The `MemLp` hypothesis expresses
  that the stated finite variance is a genuine second moment.
* The mean and variance conditions already determine the limit. The source's
  qualitative description of the shape and approximate tails is unnecessary
  for this conclusion.
-/

open Filter MeasureTheory ProbabilityTheory

namespace OMA.S_mo_154245

universe u

noncomputable def rowAverage {Ω : Type u}
    (X : (n : ℕ) → Fin (n + 1) → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((↑(n + 1) : ℝ)⁻¹) * ∑ j : Fin (n + 1), X n j ω

theorem main : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (n : ℕ) → Fin (n + 1) → Ω → ℝ) (m c : ℝ),
    0 < c → c < 1 →
    iIndepFun (fun ij : Σ n : ℕ, Fin (n + 1) ↦ X ij.1 ij.2) P →
    (∀ n j, IdentDistrib (X n j) (X n 0) P P) →
    (∀ n j, ∀ᵐ ω ∂P, 0 < X n j ω) →
    (∀ n j, MemLp (X n j) 2 P) →
    (∀ n j, ∫ ω, X n j ω ∂P = m) →
    (∀ n, variance (X n 0) P = (↑(n + 1) : ℝ) ^ c - 1) →
    TendstoInDistribution (rowAverage X) atTop (fun _ : Ω ↦ m) (fun _ ↦ P) P := by
  sorry

end OMA.S_mo_154245
