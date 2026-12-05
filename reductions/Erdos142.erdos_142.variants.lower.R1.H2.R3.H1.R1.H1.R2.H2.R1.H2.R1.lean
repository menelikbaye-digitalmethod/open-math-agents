import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2
-- Credit: @tsik2011-dev

/-!
# Dyadic reduction and k = 5 vs k >= 6 split for stretched-exponential AP-free density

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2` (`k >= 5`
stretched-exponential density bounds for `r k N` across all `N >= 2`) to dyadic power bounds
`N = 2 ^ m` (`m >= 1`), split cleanly into:

- `H1`: Dyadic stretched-exponential bound for `k = 5` (Green-Tao regime).
- `H2`: Dyadic stretched-exponential bound for `k >= 6` (Leng-Sah-Sawhney regime).

Two lemmas are proved unconditionally before `def H1`:
1. `r_mono`: Monotonicity of `Erdos142.r k M ≤ Erdos142.r k N` for `1 < k` and `M ≤ N`.
2. `stretched_of_dyadic`: Passing from `2 ^ m` (`m >= 1`) to arbitrary `N >= 2` via `m = Nat.log 2 N`
   with explicit constants `C' = 2 * C` and `c' = c * (Real.log 2)⁻¹ ^ (1 / D)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1

open Erdos142 Real

private lemma r_mono {k M N : ℕ} (hk : 1 < k) (hMN : M ≤ N) : r k M ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro T hT ⟨a, d, _, hmem⟩
    have ha : a ∈ T := by rw [hmem]; exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp⟩
    simpa using hT ha
  · rintro c ⟨U, hU, hfree, rfl⟩
    exact ⟨U, hU.trans (Finset.Icc_subset_Icc_right hMN), hfree, rfl⟩

private lemma stretched_of_dyadic {k : ℕ} (hk : 1 < k)
    (hdyadic : ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
      ∀ m : ℕ, 1 ≤ m →
        (r k (2 ^ m) : ℝ) ≤ C * ((2 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ (1 / (D : ℝ)))) :
    ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
      ∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ (1 / (D : ℝ))) := by
  obtain ⟨C, c, D, hC, hc, hD, hbound⟩ := hdyadic
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hinv_nn : 0 ≤ 1 / (D : ℝ) := (one_div_pos.mpr hD_pos).le
  let c' : ℝ := c * (Real.log 2)⁻¹ ^ (1 / (D : ℝ))
  have hc' : 0 < c' := mul_pos hc (Real.rpow_pos_of_pos (inv_pos.mpr hlog2_pos) _)
  refine ⟨2 * C, c', D, by positivity, hc', hD, fun N hN2 => ?_⟩
  let m := Nat.log 2 N
  have hm1 : 1 ≤ m + 1 := by omega
  have h2m_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hr_le : (r k N : ℝ) ≤ (r k (2 ^ (m + 1)) : ℝ) :=
    Nat.cast_le.mpr (r_mono hk hN_lt.le)
  have hdy := hbound (m + 1) hm1
  have hcast_pow : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have hnat : 2 ^ (m + 1) ≤ 2 * N := by
      calc
        2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 h2m_le
    exact_mod_cast hnat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_le : Real.log (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h1 : Real.log (N : ℝ) ≤ Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) :=
      Real.log_le_log hN_pos (by exact_mod_cast hN_lt.le)
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
  have hdiv_le : (Real.log 2)⁻¹ * Real.log (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [inv_mul_le_iff₀ hlog2_pos]
    linarith
  have hrpow_le : (Real.log 2)⁻¹ ^ (1 / (D : ℝ)) * Real.log (N : ℝ) ^ (1 / (D : ℝ)) ≤
      (((m + 1 : ℕ) : ℝ)) ^ (1 / (D : ℝ)) := by
    rw [← Real.mul_rpow (inv_pos.mpr hlog2_pos).le hlogN_nn]
    exact Real.rpow_le_rpow (mul_nonneg (inv_pos.mpr hlog2_pos).le hlogN_nn) hdiv_le hinv_nn
  have hexp_le : Real.exp (-c * (((m + 1 : ℕ) : ℝ)) ^ (1 / (D : ℝ))) ≤
      Real.exp (-c' * Real.log (N : ℝ) ^ (1 / (D : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hrpow_le hc.le
    dsimp [c']
    linarith
  have hpref_le : C * ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (2 * C) * (N : ℝ) := by
    nlinarith [hC.le]
  calc
    (r k N : ℝ) ≤ (r k (2 ^ (m + 1)) : ℝ) := hr_le
    _ ≤ C * ((2 ^ (m + 1) : ℕ) : ℝ) * Real.exp (-c * (((m + 1 : ℕ) : ℝ)) ^ (1 / (D : ℝ))) := by
      simpa using hdy
    _ ≤ (2 * C) * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ (1 / (D : ℝ))) :=
      mul_le_mul hpref_le hexp_le (Real.exp_pos _).le (by positivity)

/-- Dyadic stretched-exponential 5-AP-free extremal density bound. -/
def H1 : Prop :=
  ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ m : ℕ, 1 ≤ m →
      (r 5 (2 ^ m) : ℝ) ≤ C * ((2 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ (1 / (D : ℝ)))

/-- Dyadic stretched-exponential k-AP-free extremal density bound for `k >= 6`. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ m : ℕ, 1 ≤ m →
      (r k (2 ^ m) : ℝ) ≤ C * ((2 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ (1 / (D : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1.H2 := by
  intro h5 h6 k hk
  rcases eq_or_lt_of_le hk with rfl | hk6
  · exact stretched_of_dyadic (by decide) h5
  · exact stretched_of_dyadic (by omega) (h6 k hk6)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1
