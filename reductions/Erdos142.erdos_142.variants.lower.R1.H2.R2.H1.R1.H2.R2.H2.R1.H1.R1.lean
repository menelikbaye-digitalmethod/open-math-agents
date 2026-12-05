import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A logarithmic saving: an extra power of `log` absorbs into the constant

The target is step `H1` of reduction `R1.H2.R2.H1.R1.H2.R2.H2.R1` of Erdős 142: there is a constant
`C > 0` such that for all sufficiently large primes `p`, every `E ⊆ ℤ/pℤ` free of six-term
arithmetic progressions has `|E| ≤ C · p / (log p)^5`.

This reduction isolates the quantitative saving in logarithmic form and leaves the elementary
comparison of two logarithmic powers as a separate hypothesis:

* `H1` — **one extra logarithmic power of saving**: the same statement with `(log p)^5` replaced by
  the stronger `(log p)^6`. This is the quantitative core; each additional power of `log` in the
  denominator is exactly the kind of gain produced by the density-increment/almost-periodicity
  arguments in this area, and the statement is uniform in the constant.
* `H2` — **the elementary analytic fact** `1 ≤ log p` for all sufficiently large `p`, which makes
  the comparison `(log p)^5 ≤ (log p)^6` available.

Given `H1` and `H2`, `main` proves the target: for all sufficiently large primes `p` simultaneously
`|E| ≤ C p / (log p)^6` and `log p ≥ 1`, hence `(log p)^5 ≤ (log p)^6`, so dividing by the larger
denominator only decreases the right-hand side and `|E| ≤ C p / (log p)^5`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H1_R1

open Filter Real

/-- **One extra logarithmic power of saving** for six-term-progression-free sets in `ℤ/pℤ`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 6

/-- Eventually `log p ≥ 1`. -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, (1 : ℝ) ≤ Real.log (p : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨C, hC, hbound⟩ := h1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, h2] with p hp hlog
  intro hprime E hE
  have h5pos : (0 : ℝ) < Real.log (p : ℝ) ^ 5 := by
    have hpos : (0 : ℝ) < Real.log (p : ℝ) := lt_of_lt_of_le zero_lt_one hlog
    positivity
  have h56 : Real.log (p : ℝ) ^ 5 ≤ Real.log (p : ℝ) ^ 6 :=
    pow_le_pow_right₀ hlog (by norm_num)
  calc (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 6 := hp hprime E hE
    _ ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) h5pos h56

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R1_H1_R1
