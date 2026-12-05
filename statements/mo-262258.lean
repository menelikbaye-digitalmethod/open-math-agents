import Mathlib

/-!
# Variance of the trace walk sum for a random Hermitian matrix
Source: https://mathoverflow.net/questions/262258

Use ordered pairs of closed walks for the covariance expansion. Individual
independence of matrix entries need not imply independence of the two
walk products, so the restricted sum retains every pair whose products
may be dependent. For k = 2, the upper-triangular squared magnitudes occur
twice in the sum and therefore have variance coefficient four.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_262258

def nextStep {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

noncomputable def walk {Ω : Type*} {n k : ℕ} (x : Fin n → Fin n → Ω → ℂ)
    (w : Fin k → Fin n) (ω : Ω) : ℝ :=
  (∏ i : Fin k, x (w i) (w (nextStep i)) ω).re

noncomputable def square {Ω : Type*} {n : ℕ} (x : Fin n → Fin n → Ω → ℂ)
    (p : Fin n × Fin n) (ω : Ω) : ℝ :=
  Complex.normSq (x p.1 p.2 ω)

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (x : Fin n → Fin n → Ω → ℂ),
      (∀ i j ω, x j i ω = star (x i j ω)) →
      (∀ k : ℕ, Even k → (∀ w : Fin k → Fin n, MemLp (walk x w) 2 μ) →
        variance (fun ω => ∑ w : Fin k → Fin n, walk x w ω) μ =
          ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, covariance (walk x a) (walk x b) μ) ∧
      ((∀ p : Fin n × Fin n, MemLp (square x p) 2 μ) →
        (∀ p q : Fin n × Fin n, p.1 ≤ p.2 → q.1 ≤ q.2 → p ≠ q →
          IndepFun (square x p) (square x q) μ) →
        variance (fun ω => ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) μ =
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
            (if p.1 = p.2 then 1 else 4) * variance (square x p) μ) := by
  sorry

end OMA.S_mo_262258
