import OMAStatements.S_oeis_a402173

-- Reduction oeis-a402173.R1 of A402173: Number of primes p < 10^n such that p+2, 2p+1, 2p+3 are also primes.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a402173_R1

open Filter
open OMA.S_oeis_a402173

/-- The singular series converges to a positive limit. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto partialConstant atTop (nhds C)

/-- Predict the normalized count using the truncated singular series. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) / estimate 1 n - partialConstant n) atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402173.main := by
  rintro ⟨C, hC, hLimit⟩ hCount
  refine ⟨C, hC, hLimit, Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have hNormalized : Tendsto (fun n : ℕ => (count n : ℝ) / estimate 1 n)
      atTop (nhds C) := by
    simpa only [sub_add_cancel, zero_add] using hCount.add hLimit
  have hScale (n : ℕ) : estimate C n = estimate 1 n * C := by
    simp only [estimate, one_mul, div_eq_mul_inv]
    ring
  have hScaled := hNormalized.div_const C
  convert hScaled using 1
  · funext n
    change (count n : ℝ) / estimate C n = ((count n : ℝ) / estimate 1 n) / C
    rw [hScale, div_div]
  · rw [div_self hC.ne']

end OMA.R_oeis_a402173_R1
