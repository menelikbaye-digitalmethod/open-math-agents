import OMAStatements.S_oeis_a064337

-- Reduction oeis-a064337.R1 of A064337: Minimal prime numbers with increasing prime differences.
-- Credit: @hafidh561
--
-- The target says `term i ~ K * (i+1)^2 * log (i+1)` for some `K > 0`.  Write
--   S n = p_0 + ... + p_{n-1}      (p_k = primeAt k, so S (i+1) is the sum of the first i+1 primes)
-- and split `term i = S (i+1) + (term i - S (i+1))` into the partial sums of the primes and the
-- accumulated prime gaps (the gap between the lower bound `S (i+1)` plus earlier gaps and the next
-- prime).  The two pieces are different mathematics:
--   H1 is the classical asymptotic sum_{k<n} p_k ~ (1/2) n^2 log n, a corollary of the prime
--      number theorem (summation by parts) that is not in Mathlib;
--   H2 is the number-theoretic core: the accumulated gaps are o(n^2 log n) for this sequence.
-- Neither is close to the target alone: H1 says nothing about the rounding-up steps, H2 says
-- nothing about the growth of the partial sums.  `main` proves the target from them with K = 1/2.
-- After this reduction the open content is exactly H2.  Note that H2 is NOT a consequence of the
-- best published prime-gap bound: Baker-Harman-Pintz gives g(x) = O(x^0.525), i.e. gap_i =
-- O(i^1.05 (log i)^0.525) at the scale i^2 log i, whose sum over i <= n is O(n^2.05), still larger
-- than n^2 log n; a Cramer-type bound g(x) = O(log^2 x) (or any bound on the gaps at the specific
-- points of this sequence) would suffice.


namespace OMA.R_oeis_a064337_R1

open Filter Topology
open OMA.S_oeis_a064337 (primeAt term)

def H1 : Prop :=
  Tendsto (fun i : ℕ => (∑ k ∈ Finset.range (i + 1), (primeAt k : ℝ)) /
      (((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)))
    atTop (nhds (1 / 2))

def H2 : Prop :=
  Tendsto (fun i : ℕ =>
      ((term i : ℝ) - (∑ k ∈ Finset.range (i + 1), (primeAt k : ℝ))) /
        (1 / 2 * ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)))
    atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064337.main := by
  intro h1 h2
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, (primeAt k : ℝ)
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hshift0 : Tendsto (fun i : ℕ => S (i + 1) / (((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)))
      atTop (nhds (1 / 2)) := by
    simpa [S, H1] using h1
  have hshift : Tendsto (fun i : ℕ =>
      S (i + 1) / (1 / 2 * ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)))
      atTop (nhds 1) := by
    have h2' : Tendsto (fun i : ℕ =>
        2 * (S (i + 1) / (((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1))))
        atTop (nhds (2 * (1 / 2))) := hshift0.const_mul 2
    have h2'' : Tendsto (fun i : ℕ =>
        2 * (S (i + 1) / (((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1))))
        atTop (nhds 1) := by simpa using h2'
    refine h2''.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    have hgt : (1 : ℝ) < (i : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      linarith
    have hp : (0 : ℝ) < Real.log ((i : ℝ) + 1) := Real.log_pos hgt
    have hA : ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hsum : Tendsto (fun i : ℕ =>
      S (i + 1) / (1 / 2 * ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)) +
      ((term i : ℝ) - S (i + 1)) / (1 / 2 * ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)))
      atTop (nhds (1 + 0)) := hshift.add h2
  have hsum1 : Tendsto (fun i : ℕ =>
      S (i + 1) / (1 / 2 * ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)) +
      ((term i : ℝ) - S (i + 1)) / (1 / 2 * ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)))
      atTop (nhds 1) := by simpa using hsum
  refine hsum1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with i hi
  have hgt : (1 : ℝ) < (i : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have hp : (0 : ℝ) < Real.log ((i : ℝ) + 1) := Real.log_pos hgt
  have hc : (1 / 2 * ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)) ≠ 0 := by positivity
  field_simp
  ring

end OMA.R_oeis_a064337_R1
