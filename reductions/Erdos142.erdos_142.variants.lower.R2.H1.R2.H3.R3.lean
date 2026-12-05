import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2
import Mathlib

/-!
# Odd-Cyclic Super-Polylogarithmic Density Reduction for 4-Adic Multicolor Progressions

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2.H3` (monochromatic `k`-term
arithmetic progressions in `[1, 4 ^ j]` with `(⌈log (4 ^ j)⌉₊ + 1) ^ 4` colors, for `k ≥ 4`)
directly to odd cyclic groups `ZMod (2 * N + 1)` without Bertrand primes or `Erdos142.r`,
completely independent of `.R1` (integer `r k N` split) and `.R2` (Bertrand prime `ZMod p`
at `(log p) ^ 5`):

1. `H1` (wraparound-free odd-cyclic Freiman embedding): for every `k ≥ 4` and `N ≥ 1`, any
   `k`-AP-free subset `S ⊆ [1, N]` embeds into `ZMod (2 * N + 1)` as a `k`-AP-free subset of
   equal cardinality (using only the separation `2 * N < 2 * N + 1`, with no primality needed).
2. `H2` (super-polylogarithmic odd-cyclic `k`-AP bound): for each `k ≥ 4`, there exist `A > 1`
   and `c > 0` such that eventually every `k`-AP-free subset `E ⊆ ZMod (2 * N + 1)` satisfies
   `|E| ≤ (2 * N + 1) * exp (-c * (log log (2 * N + 1)) ^ A)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3

open Erdos142 Filter Real

/-- Wraparound-free cyclic Freiman embedding of `k`-AP-free subsets of `[1, N]` (`k ≥ 4`) into
the odd cyclic group `ZMod (2 * N + 1)`. -/
def H1 : Prop :=
  ∀ k N : ℕ, 4 ≤ k → 1 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod (2 * N + 1)), E.card = S.card ∧
      ¬ ∃ a d : ZMod (2 * N + 1), d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod (2 * N + 1)) * d ∈ E

/-- Super-polylogarithmic saving for `k`-AP-free subsets (`k ≥ 4`) of odd cyclic groups
`ZMod (2 * N + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ E : Finset (ZMod (2 * N + 1)),
      (¬ ∃ a d : ZMod (2 * N + 1), d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod (2 * N + 1)) * d ∈ E) →
      (E.card : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) *
        Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)

lemma eventually_polylog_lt_exp {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      3 * (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) <
        Real.exp (c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hpow : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ (A - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < A - 1)).comp hll
  filter_upwards [eventually_ge_atTop (16 : ℕ), hlog.eventually_ge_atTop (2 : ℝ),
    hll.eventually_ge_atTop (Real.log 250), hll.eventually_ge_atTop (1 : ℝ),
    hpow.eventually_ge_atTop (6 / c)] with N hN16 hlog2 hll250 hll1 hllpow
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hceil : (⌈Real.log (N : ℝ)⌉₊ : ℝ) + 1 < 2 * Real.log (N : ℝ) + 1 := by
    have hlt : (⌈Real.log (N : ℝ)⌉₊ : ℝ) < Real.log (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  have hbase : (⌈Real.log (N : ℝ)⌉₊ : ℝ) + 1 ≤ 3 * Real.log (N : ℝ) := by linarith
  have hpow4 : (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ≤ 81 * Real.log (N : ℝ) ^ 4 := by
    have hcast : (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) = ((⌈Real.log (N : ℝ)⌉₊ : ℝ) + 1) ^ 4 := by
      push_cast; rfl
    rw [hcast]
    have h1 := pow_le_pow_left₀ (by positivity) hbase 4
    calc
      ((⌈Real.log (N : ℝ)⌉₊ : ℝ) + 1) ^ 4 ≤ (3 * Real.log (N : ℝ)) ^ 4 := h1
      _ = 81 * Real.log (N : ℝ) ^ 4 := by ring
  have hlhs : 3 * (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) <
      250 * Real.log (N : ℝ) ^ 4 := by
    have hpos4 : 0 < Real.log (N : ℝ) ^ 4 := by positivity
    linarith
  have h250_eq : 250 * Real.log (N : ℝ) ^ 4 =
      Real.exp (Real.log 250 + 4 * Real.log (Real.log (N : ℝ))) := by
    rw [Real.exp_add, Real.exp_log (by norm_num),
      show (4 : ℝ) * Real.log (Real.log (N : ℝ)) = ((4 : ℕ) : ℝ) * Real.log (Real.log (N : ℝ)) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  have h5ll : Real.log 250 + 4 * Real.log (Real.log (N : ℝ)) ≤
      5 * Real.log (Real.log (N : ℝ)) := by linarith
  have hsplit : Real.log (Real.log (N : ℝ)) ^ A =
      Real.log (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) ^ (A - 1) := by
    have hpos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    calc
      Real.log (Real.log (N : ℝ)) ^ A = Real.log (Real.log (N : ℝ)) ^ (1 + (A - 1)) := by ring_nf
      _ = Real.log (Real.log (N : ℝ)) ^ (1 : ℝ) * Real.log (Real.log (N : ℝ)) ^ (A - 1) :=
            Real.rpow_add hpos 1 (A - 1)
      _ = Real.log (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) ^ (A - 1) := by rw [Real.rpow_one]
  have hcge : 6 * Real.log (Real.log (N : ℝ)) ≤ c * Real.log (Real.log (N : ℝ)) ^ A := by
    rw [hsplit]
    have h6 : 6 ≤ c * Real.log (Real.log (N : ℝ)) ^ (A - 1) := by
      have hm := mul_le_mul_of_nonneg_left hllpow hc.le
      have hcan : c * (6 / c) = 6 := by field_simp [hc.ne']
      linarith
    have hm := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ Real.log (Real.log (N : ℝ)))
    linarith [show Real.log (Real.log (N : ℝ)) * (c * Real.log (Real.log (N : ℝ)) ^ (A - 1)) =
      c * (Real.log (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) ^ (A - 1)) by ring]
  have hmono : Real.log (Real.log (N : ℝ)) ^ A ≤
      Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A := by
    apply Real.rpow_le_rpow (by linarith) _ (by linarith)
    apply Real.log_le_log (by linarith)
    apply Real.log_le_log hNpos
    exact_mod_cast (show N ≤ 2 * N + 1 by omega)
  have hexp_le : Real.exp (Real.log 250 + 4 * Real.log (Real.log (N : ℝ))) ≤
      Real.exp (c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hmono hc.le
    linarith
  calc
    3 * (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) < 250 * Real.log (N : ℝ) ^ 4 := hlhs
    _ = Real.exp (Real.log 250 + 4 * Real.log (Real.log (N : ℝ))) := h250_eq
    _ ≤ Real.exp (c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) := hexp_le

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2.H3 := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hcyc⟩ := h2 k hk
  have hT : Tendsto (fun j : ℕ => (4 : ℕ) ^ j) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ N ∧
      (∀ E : Finset (ZMod (2 * N + 1)),
        (¬ ∃ a d : ZMod (2 * N + 1), d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod (2 * N + 1)) * d ∈ E) →
        (E.card : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) *
          Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)) ∧
      3 * (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) <
        Real.exp (c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hcyc, eventually_polylog_lt_exp hA hc] with N hN1 hE hlt
    exact ⟨hN1, hE, hlt⟩
  filter_upwards [hT.eventually hev] with j ⟨hN1, hcycN, hltN⟩
  intro f
  let N : ℕ := 4 ^ j
  let q : ℕ := (⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4
  by_contra hno
  let F : Fin q → Finset ℕ := fun t => (Finset.Icc 1 N).filter (fun x => f x = t)
  have hF_bound : ∀ t : Fin q,
      ((F t).card : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) *
        Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) := by
    intro t
    have hFfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ F t := by
      rintro ⟨a, d, hd, hmem⟩
      have ha0 := Finset.mem_filter.mp (hmem 0 (by omega))
      simp only [zero_mul, add_zero] at ha0
      refine hno ⟨a, d, hd, fun i hi => ?_⟩
      have hiF := Finset.mem_filter.mp (hmem i hi)
      exact ⟨hiF.1, hiF.2.trans ha0.2.symm⟩
    obtain ⟨E, hEcard, hEfree⟩ := h1 k N hk hN1 (F t) (Finset.filter_subset _ _) hFfree
    have hE := hcycN E hEfree
    rw [← hEcard]
    exact hE
  have hpart : (Finset.Icc 1 N).card = ∑ t : Fin q, (F t).card := by
    simpa [F] using
      (Finset.card_eq_sum_card_fiberwise
        (f := f) (s := Finset.Icc 1 N) (t := Finset.univ)
        (fun x _ => Finset.mem_univ (f x)))
  have hNR_eq : (N : ℝ) = ∑ t : Fin q, ((F t).card : ℝ) := by
    have hNat : N = ∑ t : Fin q, (F t).card := by
      have hcardIcc : (Finset.Icc 1 N).card = N := by simp [Nat.card_Icc]
      omega
    exact_mod_cast hNat
  have hsum_le : (N : ℝ) ≤ (q : ℝ) * (((2 * N + 1 : ℕ) : ℝ) *
      Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)) := by
    calc
      (N : ℝ) = ∑ t : Fin q, ((F t).card : ℝ) := hNR_eq
      _ ≤ ∑ _t : Fin q, (((2 * N + 1 : ℕ) : ℝ) *
            Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)) :=
            Finset.sum_le_sum fun t _ => hF_bound t
      _ = (q : ℝ) * (((2 * N + 1 : ℕ) : ℝ) *
            Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)) := by simp
  have h2N1_le : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (show 2 * N + 1 ≤ 3 * N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hexp_pos : 0 < Real.exp (c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) :=
    Real.exp_pos _
  have hlt_N : (q : ℝ) * (((2 * N + 1 : ℕ) : ℝ) *
      Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)) < (N : ℝ) := by
    have h1' : (q : ℝ) * (((2 * N + 1 : ℕ) : ℝ) *
        Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)) ≤
        (N : ℝ) * ((3 * (q : ℝ)) *
        Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)) := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2N1_le
          (Real.exp_pos (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)).le)
        (Nat.cast_nonneg q)
      linarith
    have hfrac : (3 * (q : ℝ)) *
        Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) < 1 := by
      rw [show -c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A =
            -(c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A) by ring,
          Real.exp_neg, ← div_eq_mul_inv, div_lt_one hexp_pos]
      exact hltN
    have h2' : (N : ℝ) * ((3 * (q : ℝ)) *
        Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)) < (N : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hfrac hNpos
    linarith
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3
