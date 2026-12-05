import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Real

/-! OEIS A166483, conjecture of Daniel Tisdale.
https://oeis.org/A166483

Index each initial segment of the k-almost primes by its upper cutoff N. As N
increases this visits the successive prefixes in increasing order, repeating a
prefix between consecutive k-almost primes. There are infinitely many for each
k ≥ 2, for example 2^(k-1) times a varying odd prime.
-/

namespace OMA.S_oeis_a166483

def factorsThrough (k N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun d => d.primeFactorsList.length = k

def period (k N : ℕ) : ℕ := ∏ d ∈ factorsThrough k N, d

/-- Count the integers in [1,L] divisible by at least one member of s. -/
def covered (s : Finset ℕ) (L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, if ∃ d ∈ s, d ∣ i + 1 then 1 else 0

noncomputable def proportion (k N : ℕ) : ℝ :=
  (covered (factorsThrough k N) (period k N) : ℝ) / period k N

theorem main : ∀ k : ℕ, 2 ≤ k →
    Filter.Tendsto (proportion k) Filter.atTop (nhds ((1 : ℝ) / 2^(k-1))) := by
  sorry

end OMA.S_oeis_a166483
