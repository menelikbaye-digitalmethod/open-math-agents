import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R4
-- Credit: @perturbedmuffin
-- Dyadic sandwich with log N <= j, so log log N <= log j; the factor 2 is absorbed by half of the exponent
-- once (c/2) (log log N)^A is at least 1.

namespace DyadicCore

open Filter

/-- The empty set contains no nontrivial progression. -/
theorem empty_free (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  have ht' : t = ∅ := by simpa using ht
  subst ht'
  by_contra hk
  exact Set.not_isAPOfLength_empty (zero_lt_one.trans (not_le.mp hk)) hap

/-- Every admissible cardinality for the interval from 1 to N is at most N. -/
theorem bdd (k N : ℕ) : BddAbove {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

theorem card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  exact le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩

theorem r_le_of_forall {k N B : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ B) :
    Erdos142.r k N ≤ B := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, empty_free k, rfl⟩ ?_
  rintro n ⟨S, hS, hf, rfl⟩
  exact h S hS hf

theorem r_mono (k : ℕ) {N M : ℕ} (h : N ≤ M) : Erdos142.r k N ≤ Erdos142.r k M :=
  r_le_of_forall fun _ hS hf => card_le_r (hS.trans (Finset.Icc_subset_Icc_right h)) hf

/-- The dyadic sandwich: for N at least 2^j0 and 3 there is j at least j0 with N < 2^j, 2^j at most 2N
and log N at most j. -/
theorem sandwich (k j0 N : ℕ) (hN1 : 2 ^ j0 ≤ N) (hN3 : 3 ≤ N) :
    ∃ j : ℕ, j0 ≤ j ∧ (Erdos142.r k N : ℝ) ≤ (Erdos142.r k (2 ^ j) : ℝ) ∧
      (2 : ℝ) ^ j ≤ 2 * (N : ℝ) ∧ Real.log (N : ℝ) ≤ (j : ℝ) ∧ 0 < Real.log (N : ℝ) := by
  have hNpos : 0 < N := by omega
  obtain ⟨j, hjge, hlt, hle⟩ : ∃ j : ℕ, j0 ≤ j ∧ N < 2 ^ j ∧ 2 ^ j ≤ 2 * N := by
    refine ⟨Nat.log 2 N + 1, ?_, Nat.lt_pow_succ_log_self (by norm_num) N, ?_⟩
    · have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN1
      omega
    · have h := Nat.pow_log_le_self 2 hNpos.ne'
      rw [pow_succ]
      linarith
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hxpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := by positivity
  refine ⟨j, hjge, by exact_mod_cast r_mono k hlt.le, by exact_mod_cast hle, ?_, hxpos⟩
  have h2 : (N : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast hlt
  have h3 := Real.log_lt_log (by linarith) h2
  rw [Real.log_pow] at h3
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog2 hjnn]

end DyadicCore

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4.H1 := by
  intro k A c hA hc hev
  refine ⟨c / 2, by positivity, ?_⟩
  obtain ⟨j0, hj0⟩ := Filter.eventually_atTop.mp hev
  have hloglog : Filter.Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbig : ∀ᶠ N : ℕ in Filter.atTop, 2 / c ≤ Real.log (Real.log (N : ℝ)) ^ A :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < A)).comp hloglog).eventually_ge_atTop (2 / c)
  have hnn : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    hloglog.eventually_ge_atTop 0
  filter_upwards [Filter.eventually_ge_atTop (2 ^ j0), Filter.eventually_ge_atTop 3, hbig, hnn]
    with N hN1 hN3 hX2 hLL
  obtain ⟨j, hjge, hmono, h2j, hxj, hxpos⟩ := DyadicCore.sandwich k j0 N hN1 hN3
  have h1 := hj0 j hjge
  have hlogle : Real.log (Real.log (N : ℝ)) ≤ Real.log (j : ℝ) := Real.log_le_log hxpos hxj
  have hpow : Real.log (Real.log (N : ℝ)) ^ A ≤ Real.log (j : ℝ) ^ A :=
    Real.rpow_le_rpow hLL hlogle (by linarith)
  have hXnn : (0 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ^ A := Real.rpow_nonneg hLL A
  have hexp1 : Real.exp (-c * Real.log (j : ℝ) ^ A)
      ≤ Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
  have hy : 1 ≤ c / 2 * Real.log (Real.log (N : ℝ)) ^ A := by
    have h := mul_le_mul_of_nonneg_left hX2 (by positivity : (0 : ℝ) ≤ c / 2)
    have e : c / 2 * (2 / c) = 1 := by field_simp
    linarith
  have hE2 : (2 : ℝ) ≤ Real.exp (c / 2 * Real.log (Real.log (N : ℝ)) ^ A) := by
    have h := Real.add_one_le_exp (c / 2 * Real.log (Real.log (N : ℝ)) ^ A)
    linarith
  have hEhalf : Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) ≤ 1 / 2 := by
    have e : -(c / 2) * Real.log (Real.log (N : ℝ)) ^ A
        = -(c / 2 * Real.log (Real.log (N : ℝ)) ^ A) := by ring
    rw [e, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hE2
  have hsplit : Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)
      = Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A)
        * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hEpos : 0 < Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) := Real.exp_pos _
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h2jnn : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
  calc (Erdos142.r k N : ℝ) ≤ (Erdos142.r k (2 ^ j) : ℝ) := hmono
    _ ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A) := h1
    _ ≤ (2 * (N : ℝ)) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) :=
        mul_le_mul h2j hexp1 (Real.exp_pos _).le (by positivity)
    _ = (2 * (N : ℝ)) * (Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A)
          * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A)) := by rw [hsplit]
    _ ≤ (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) := by
        nlinarith [mul_nonneg hNnn hEpos.le,
          mul_nonneg (mul_nonneg hNnn hEpos.le) (sub_nonneg.mpr hEhalf)]
