import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4
import Mathlib

/-!
# The power saving is a weighted dyadic summability

For a fixed length `k`, a saving of `(log N) ^ (1 + ε)` for `r_k(N)` is equivalent to the
convergence, for some `ε > 0`, of the weighted dyadic density series
`∑ j, j ^ ε * r_k(2 ^ j) / 2 ^ j`. (Without the weight this is the Erdős–Turán type series of
Green–Tao, New bounds for Szemerédi's theorem III, and Tao–Vu, Exercise 10.0.6, which only gives
`r_k(N) = o(N / log N)`; the weight `j ^ ε` is exactly the price of a power saving.)

The reduction proves the direction that matters, summability implies the pointwise bound, from
two elementary lemmas kept as separate hypotheses:

* `H1`: `r_k` is monotone and subadditive in `N`, for every `k` (also `k = 0, 1`, where
  `r_k(N) = N`). Hence the dyadic densities `r_k(2 ^ j) / 2 ^ j` are nonincreasing.
* `H2`: a weighted Olivier theorem. If `a_j ≥ 0` is nonincreasing and `∑ j ^ ε * a_j` converges,
  then `j ^ (1 + ε) * a_j → 0` (`ε = 0` is the classical statement `j * a_j → 0`).
* `H3` (the hard core, open for `k ≥ 4`): the weighted dyadic series converges.

In `main`, `H1` and `H2` turn `H3` into `r_k(2 ^ j) ≤ 2 ^ j / (2 * j ^ (1 + ε))` for large `j`;
with `j = ⌊log₂ N⌋ + 1` one has `N < 2 ^ j ≤ 2 * N` and `log N ≤ j`, so monotonicity gives
`r_k(N) ≤ N / (log N) ^ (1 + ε)` with the same exponent `ε`. Conversely the target with exponent
`ε` gives `H3` with `ε / 2`, since then the `j`-th term is `O(j ^ (-1 - ε / 2))`; so `H3` is not
stronger than the target.

The mechanism (subadditivity, antitone dyadic densities, a condensation tail estimate, dyadic
interpolation) is the one used inline, for the unweighted series and for the weight `j`, in the
reductions lower.R2 and lower.R1.H2.R4 of this problem; here it is stated for a general
weight `j ^ ε`, directly on `r_k`, with the two lemmas isolated.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13

open Erdos142 Filter Real
open scoped Topology

/-- The extremal function is monotone and subadditive in the length of the interval. -/
def H1 : Prop :=
  ∀ k M N : ℕ, r k M ≤ r k (M + N) ∧ r k (M + N) ≤ r k M + r k N

/-- Weighted Olivier theorem: a nonincreasing nonnegative sequence whose series with weight
`j ^ ε` converges decays faster than `j ^ (-(1 + ε))`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℝ) (ε : ℝ), 0 ≤ ε → (∀ j, 0 ≤ a j) → Antitone a →
    Summable (fun j : ℕ => (j : ℝ) ^ ε * a j) →
    Tendsto (fun j : ℕ => (j : ℝ) ^ (1 + ε) * a j) atTop (𝓝 0)

/-- The dyadic density series converges even with a small power weight. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε : ℝ, 0 < ε ∧
    Summable (fun j : ℕ => (j : ℝ) ^ ε * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j))

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R4.H1 := by
  intro hSub hOliv hSum k hk
  obtain ⟨ε, hε, hsum⟩ := hSum k hk
  have hanti : Antitone (fun j : ℕ => (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
    apply antitone_nat_of_succ_le
    intro j
    have hnat : r k (2 ^ (j + 1)) ≤ 2 * r k (2 ^ j) := by
      have h := (hSub k (2 ^ j) (2 ^ j)).2
      have he : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
      rw [he]
      omega
    have h : (r k (2 ^ (j + 1)) : ℝ) ≤ 2 * (r k (2 ^ j) : ℝ) := by exact_mod_cast hnat
    have h2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    rw [div_le_div_iff₀ (by positivity) hp, h2]
    nlinarith only [mul_le_mul_of_nonneg_right h hp.le]
  have hlim := hOliv _ ε hε.le (fun j => by positivity) hanti hsum
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ J), eventually_gt_atTop (1 : ℕ)] with N hlarge hN
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.log 2 N + 1 := ⟨_, rfl⟩
  have hJm : J ≤ m := by
    rw [hm]
    exact (Nat.le_log_of_pow_le (by decide) hlarge).trans (Nat.le_succ _)
  have hscale : (m : ℝ) ^ (1 + ε) * ((r k (2 ^ m) : ℝ) / (2 : ℝ) ^ m) ≤ 1 / 2 := (hJ m hJm).le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hup : N ≤ 2 ^ m := by
    rw [hm]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hupR : (N : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hup
  have hceil : (2 : ℝ) ^ m ≤ 2 * (N : ℝ) := by
    have hfloor : 2 ^ m ≤ 2 * N := by
      have h := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
      rw [hm, pow_succ]
      omega
    exact_mod_cast hfloor
  have hf : (r k N : ℝ) ≤ (r k (2 ^ m) : ℝ) := by
    have h := (hSub k N (2 ^ m - N)).1
    rw [Nat.add_sub_of_le hup] at h
    exact_mod_cast h
  have hlog : log (N : ℝ) ≤ (m : ℝ) := by
    have h1 : log (N : ℝ) ≤ (m : ℝ) * log 2 := by
      simpa only [log_pow] using log_le_log hNpos hupR
    have h2 : log 2 ≤ (1 : ℝ) := by linarith only [Real.log_two_lt_d9]
    have h3 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [h1, mul_le_mul_of_nonneg_left h2 h3]
  have hpow : log (N : ℝ) ^ (1 + ε) ≤ (m : ℝ) ^ (1 + ε) :=
    rpow_le_rpow hNlog.le hlog (by linarith only [hε])
  have hpowpos : 0 < log (N : ℝ) ^ (1 + ε) := rpow_pos_of_pos hNlog _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hprod : (r k (2 ^ m) : ℝ) * (m : ℝ) ^ (1 + ε) ≤ (2 : ℝ) ^ m / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ h2pos] at hscale
    linarith only [hscale]
  rw [le_div_iff₀ hpowpos]
  calc (r k N : ℝ) * log (N : ℝ) ^ (1 + ε)
      ≤ (r k (2 ^ m) : ℝ) * (m : ℝ) ^ (1 + ε) := by gcongr
    _ ≤ (2 : ℝ) ^ m / 2 := hprod
    _ ≤ (N : ℝ) := by linarith only [hceil]

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13
