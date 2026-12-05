import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R3.H2
-- Credit: @simondev-yt-bot

/-! Transfer a dyadic stretched-exponential bound to every sufficiently large interval. -/

open Erdos142 Filter

namespace OMA.Erdos142DyadicInterpolation

/- The following two lemmas are from James Halldon's merged Erdős 142 R2, #3320.
   https://github.com/lefttosolve2/open-math-agents/pull/3320 -/

private theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

private theorem maxCard_monotone (k : ℕ) : Monotone (Set.IsAPOfLengthFree.maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

/-- The next dyadic point is at most twice the input, and its exponent
dominates the natural logarithm of the input. -/
private theorem nextDyadic (N : ℕ) (hN : 1 ≤ N) :
    let j := Nat.log 2 N + 1
    N ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * (N : ℝ) ∧ Real.log (N : ℝ) ≤ (j : ℝ) := by
  dsimp only
  let j := Nat.log 2 N + 1
  change N ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * (N : ℝ) ∧ Real.log (N : ℝ) ≤ (j : ℝ)
  have hlt : N < 2 ^ j := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) N
  refine ⟨hlt.le, ?_, ?_⟩
  · have hlo : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    change (2 : ℝ) ^ (Nat.log 2 N + 1) ≤ 2 * (N : ℝ)
    rw [pow_succ, mul_comm ((2 : ℝ) ^ Nat.log 2 N)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (by norm_num)
  · have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hreal : (N : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hlt.le
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) ≠ 1 by norm_num)
      linarith
    calc
      Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ j) := Real.log_le_log hpos hreal
      _ = (j : ℝ) * Real.log 2 := Real.log_pow 2 j
      _ ≤ (j : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)

/-- Interpolate an upper bound on a monotone extremal function. -/
theorem eventually_le_of_dyadic {f : ℕ → ℕ} (hf : Monotone f)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hdy : ∀ᶠ j : ℕ in atTop, (f (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε)) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hdy
  filter_upwards [eventually_ge_atTop (max 1 ((2 : ℕ) ^ J))] with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNJ : (2 : ℕ) ^ J ≤ N := (le_max_right _ _).trans hN
  let j := Nat.log 2 N + 1
  have hj : J ≤ j :=
    (Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hNJ).trans (Nat.le_succ _)
  have hround : N ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * (N : ℝ) ∧ Real.log (N : ℝ) ≤ (j : ℝ) :=
    nextDyadic N hN1
  obtain ⟨hge, hle, hlog⟩ := hround
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hpow := Real.rpow_le_rpow hlog0 hlog hε.le
  have hexp : Real.exp (-c * (j : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hc.le))
  calc
    (f N : ℝ) ≤ (f (2 ^ j) : ℝ) := by exact_mod_cast hf hge
    _ ≤ (2 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε) := hJ j hj
    _ ≤ 2 * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
      mul_le_mul hle hexp (Real.exp_pos _).le (by positivity)

end OMA.Erdos142DyadicInterpolation

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3.H2 := by
  intro k c ε hc hε hdy
  exact OMA.Erdos142DyadicInterpolation.eventually_le_of_dyadic
    (OMA.Erdos142DyadicInterpolation.maxCard_monotone k) hc hε hdy
