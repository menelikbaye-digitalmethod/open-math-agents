import Mathlib

noncomputable section

namespace OMA.S_mo_137383

def localFactor {k : ℕ} (d : Fin (k+1) → ℤ) (p : ℕ) : ℝ :=
  (1 - (((Finset.univ.image (fun i => d i % (p : ℤ))).card : ℝ) / p)) /
    (1 - 1 / (p : ℝ))^(k+1)

def partialSeries {k : ℕ} (d : Fin (k+1) → ℤ) (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range N).filter Nat.Prime, localFactor d p

def primeTupleCount {k : ℕ} (x : ℝ) (d : Fin (k+1) → ℤ) : ℕ :=
  ((Finset.Icc (-d 0) ⌊x⌋).filter
    (fun n => ∀ i, 0 ≤ n + d i ∧ Nat.Prime (n + d i).toNat)).card

/-- Sieve bound for prime k-tuples, https://mathoverflow.net/questions/137383.
The displayed singular-series bound, uniformly for all ordered integer tuples
of the requested sizes and all sufficiently large x. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ C X : ℝ, 0 < C ∧ 2 ≤ X ∧
  ∀ x : ℝ, X ≤ x → ∀ k : ℕ, (k : ℝ) + 1 ≤ (Real.log (Real.log x)) ^ ((1/2 : ℝ) + ε) →
  ∀ d : Fin (k+1) → ℤ, StrictMono d → ∃ S : ℝ,
    Filter.Tendsto (partialSeries d) Filter.atTop (nhds S) ∧
    (primeTupleCount x d : ℝ) ≤ S * (C * (k+1))^(k+1) * x / (Real.log x)^(k+1) := by
  sorry

end OMA.S_mo_137383
