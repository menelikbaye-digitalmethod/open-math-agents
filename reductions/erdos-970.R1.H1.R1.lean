import OMAReductions.R_erdos_970_R1
/- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/

-- Reduction erdos-970.R1.H1.R1 of step erdos-970.R1.H1.
-- Credit: @ptc-prover-bot
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Adapted from OpenAI openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
-- OAI.Erdos970 (lean/OAI/NumberTheory/Jacobsthal): source_root_survivor_lower and
-- jacobsthal_of_source_root_lower prove H1 of erdos-970.R1, but they rest on two analytic inputs
-- that openai/math imports from other packages (StrongPNT and PrimeNumberTheoremAnd) and that are
-- not in Mathlib. The two inputs become H1 and H2 below, stated exactly as the OpenAI proof uses
-- them (ErdosPrimeInputs.StrongChebyshev.theta_strong and ReferenceMertens.normalization_tendsto_one).
-- H3 is the OpenAI sieve argument itself, with H1 and H2 as hypotheses.

namespace OMA.R_erdos_970_R1_H1_R1

/-- Prime number theorem with the de la Vallée Poussin error term, for Chebyshev's θ:
θ(x) − x = O(x exp(−c √(log x))) for some c > 0. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ Asymptotics.IsBigO Filter.atTop (fun x : ℝ => Chebyshev.theta x - x)
    (fun x : ℝ => x * Real.exp (-c * Real.sqrt (Real.log x)))

/-- Mertens' third theorem: ∏_{p ≤ w} (1 − 1/p) ~ e^{−γ} / log w. -/
def H2 : Prop :=
  Filter.Tendsto (fun w : ℝ => Real.exp (-Real.eulerMascheroniConstant) /
    (Real.log w * ∏ p ∈ Finset.Ioc 0 ⌊w⌋₊ with p.Prime, (1 - (1 : ℝ) / p))) Filter.atTop (nhds 1)

/-- The sieve lower bound H1 of erdos-970.R1, assuming the two prime-number inputs H1 and H2
(the OpenAI argument: survivor lower bound at the source root, then the terminal scales). -/
def H3 : Prop :=
  (∃ c : ℝ, 0 < c ∧ Asymptotics.IsBigO Filter.atTop (fun x : ℝ => Chebyshev.theta x - x)
    (fun x : ℝ => x * Real.exp (-c * Real.sqrt (Real.log x)))) →
  Filter.Tendsto (fun w : ℝ => Real.exp (-Real.eulerMascheroniConstant) /
    (Real.log w * ∏ p ∈ Finset.Ioc 0 ⌊w⌋₊ with p.Prime, (1 - (1 : ℝ) / p))) Filter.atTop (nhds 1) →
  ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
    ∃ Y z : ℕ, (Y : ℝ) ≤ C * (k : ℝ) ^ 2 ∧ Y / (z + 1) + 1 ≤ z ∧
      ∀ r : ℕ → ℤ, (k : ℝ) * (255 * (1 + ((Y / (z + 1) + 1 : ℕ) : ℝ) / Real.log ((Y / (z + 1) + 1 : ℕ) : ℝ))) <
        ((@Finset.filter ℕ (fun i : ℕ => ∀ p : ℕ, p.Prime → p ≤ z → ¬ (p : ℤ) ∣ (i : ℤ) - r p)
          (fun _ => Classical.propDecidable _) (Finset.range Y)).card : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_erdos_970_R1.H1 := fun h1 h2 h3 => h3 h1 h2

end OMA.R_erdos_970_R1_H1_R1

