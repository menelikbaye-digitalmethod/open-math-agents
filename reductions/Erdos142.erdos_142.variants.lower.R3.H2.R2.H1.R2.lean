import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Prime-Cyclic Bertrand Reduction for the 4-AP Super-Polylogarithmic Bound

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2.H1` (`r 4 N ≤ N * exp(-c * (log log N) ^ A)`
with `A > 1`) into two independent finite-field statements:

1. `H1` (wraparound-free Freiman embedding): when `2 * N < p`, any `4`-AP-free subset of `[1, N]`
   embeds into `ZMod p` as a `4`-AP-free subset of equal cardinality.
2. `H2` (prime-cyclic super-polylogarithmic bound): `4`-AP-free subsets `E ⊆ ZMod p` satisfy
   `|E| ≤ p * exp(-c * (log log p) ^ A)` for `A > 1` and sufficiently large primes `p`.

Inside `main`, choosing a Bertrand prime `2 * N < p ≤ 4 * N` and absorbing the factor `4` into
`c / 2` for large `N` establishes the integer bound.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R3 (apFree_iff exists_maximizer)
open scoped Topology

/-- Wraparound-free cyclic Freiman embedding of `4`-AP-free subsets of `[1, N]` into `ZMod p`. -/
def H1 : Prop :=
  ∀ N p : ℕ, 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

/-- Prime-cyclic super-polylogarithmic saving for `4`-AP-free subsets of `ZMod p`. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2.H1 := by
  intro h1 h2
  obtain ⟨A, c, hA, hc, hp_ev⟩ := h2
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp hp_ev
  have hA0 : (0 : ℝ) < A := by linarith
  have hlim : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA0).comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (2 * Real.log 4 / c))
  let c' : ℝ := c / 2
  refine ⟨A, c', hA, by positivity,
    Filter.eventually_atTop.mpr ⟨max (max 16 P₀) N₁, fun N hN => ?_⟩⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left 16 P₀) (le_trans (le_max_left _ _) hN)
  have hNP₀ : P₀ ≤ N := le_trans (le_max_right 16 P₀) (le_trans (le_max_left _ _) hN)
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨p, hp, hp2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by positivity)
  have hpP₀ : P₀ ≤ p := by omega
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_maximizer (by norm_num : 1 < 4) N
  obtain ⟨E, hEcard, hEno⟩ :=
    h1 N p hp2N S hSsub ((apFree_iff (by norm_num : 1 < 4)).mp hSfree)
  have hE := hP₀ p hpP₀ hp E hEno
  have hr_eq : (r 4 N : ℝ) = (E.card : ℝ) := by exact_mod_cast hScard.trans hEcard.symm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
  have hlog4_gt : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hlogN_gt1 : 1 < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlog4_gt (Real.log_le_log (by norm_num) hN_ge4)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hllN_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) := (Real.log_pos hlogN_gt1).le
  have hNp_le : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hN_pos hNp_le
  have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (p : ℝ)) :=
    Real.log_le_log hlogN_pos hlog_le
  have hrpow_le : Real.log (Real.log (N : ℝ)) ^ A ≤ Real.log (Real.log (p : ℝ)) ^ A :=
    Real.rpow_le_rpow hllN_nonneg hll_le hA0.le
  have hbig : 2 * Real.log 4 / c ≤ Real.log (Real.log (N : ℝ)) ^ A := hN₁ N hNN₁
  have hlog4_le : 2 * Real.log 4 ≤ c * Real.log (Real.log (N : ℝ)) ^ A := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp hbig
  have hexp_arg : Real.log 4 + (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤
      -c' * Real.log (Real.log (N : ℝ)) ^ A := by
    have hcmul : c * Real.log (Real.log (N : ℝ)) ^ A ≤ c * Real.log (Real.log (p : ℝ)) ^ A :=
      mul_le_mul_of_nonneg_left hrpow_le hc.le
    dsimp [c']
    linarith
  have h4exp : 4 * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤
      Real.exp (-c' * Real.log (Real.log (N : ℝ)) ^ A) := by
    have h := Real.exp_le_exp.mpr hexp_arg
    rwa [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
  have hp_le_4N : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  calc
    (r 4 N : ℝ) = (E.card : ℝ) := hr_eq
    _ ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := hE
    _ ≤ (4 * (N : ℝ)) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_right hp_le_4N (Real.exp_pos _).le
    _ = (N : ℝ) * (4 * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) := by ring
    _ ≤ (N : ℝ) * Real.exp (-c' * Real.log (Real.log (N : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left h4exp hN_pos.le

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2
