import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Bounds on prior-weighted inverse visit counts

Question by dohmatob, MathOverflow 328739, April 2019.
https://mathoverflow.net/questions/328739/

The path of observations is arbitrary. The visit count includes the current
time. The prior is a probability vector on all k outcomes, including any
outcomes that the path has yet to visit. The two displayed inequalities in
the question are stated separately for exponents below and equal to one.
-/
namespace OMA.S_mo_328739
open scoped BigOperators

def visits {T k : ℕ} (s : Fin T → Fin k) (t : Fin T) (x : Fin k) : ℕ :=
  (Finset.univ.filter (fun j => j ≤ t ∧ s j = x)).card

noncomputable def weightedVisits {T k : ℕ} (s : Fin T → Fin k)
    (μ : Fin k → ℝ) (α : ℝ) : ℝ :=
  ∑ t, (visits s t (s t) : ℝ)^(-α) * μ (s t)

noncomputable def priorNorm {k : ℕ} (μ : Fin k → ℝ) (α : ℝ) : ℝ :=
  (∑ i, |μ i|^(1/α))^α

theorem main :
    ∀ (T k : ℕ) (s : Fin T → Fin k) (μ : Fin k → ℝ),
      0 < T → 0 < k → (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
      (∀ α : ℝ, 0 < α → α < 1 →
        weightedVisits s μ α ≤ (priorNorm μ α * (T : ℝ)^(1-α) - α)/(1-α)) ∧
      weightedVisits s μ 1 ≤ Real.log (T : ℝ) + 1 := by
  sorry

end OMA.S_mo_328739
