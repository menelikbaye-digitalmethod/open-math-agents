import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3
import Mathlib

/-!
# Bertrand Prime-Cyclic Freiman Reduction for Subexponential-Log `k`-AP van der Waerden (`k ≥ 5`)
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3

open Filter Real
open scoped Topology

/-- Wraparound-free Freiman embedding of `[1, N]` into `ZMod p` when `2 * N < p` (`k ≥ 5`). -/
def H1 : Prop :=
  ∀ k N p : ℕ, 5 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Prime-cyclic super-polylogarithmic saving in `ZMod p` for `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

lemma exists_large_color_fiber {N q : ℕ} (h1N : 1 ≤ N) (hq : 0 < q) (col : ℕ → Fin q) :
    ∃ c₀ : Fin q, N ≤ q * ((Finset.Icc 1 N).filter (fun x => col x = c₀)).card := by
  classical
  by_contra! hlt
  have hmaps : (Finset.Icc 1 N : Set ℕ).MapsTo col (Finset.univ : Finset (Fin q)) :=
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  rw [hIcc] at hpart
  have hsum : q * ∑ c ∈ (Finset.univ : Finset (Fin q)),
      ((Finset.Icc 1 N).filter (fun x => col x = c)).card < q * N := by
    rw [Finset.mul_sum]
    have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
      ⟨⟨0, hq⟩, Finset.mem_univ _⟩
    calc
      ∑ c ∈ (Finset.univ : Finset (Fin q)),
          q * ((Finset.Icc 1 N).filter (fun x => col x = c)).card
        < ∑ _c ∈ (Finset.univ : Finset (Fin q)), N :=
          Finset.sum_lt_sum_of_nonempty hne (fun c _ => hlt c)
      _ = q * N := by simp
  rw [← hpart] at hsum
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hp_ev⟩ := h2 k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hp_ev
  have hA0 : 0 < A := by linarith
  let β : ℝ := 1 / A
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := (div_lt_one hA0).mpr hA
  let B : ℝ := (2 / c) ^ β
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) β
  refine ⟨B, β, hB, hβ0, hβ1, ?_⟩
  have htend_q : Tendsto (fun q : ℕ => Real.exp (Real.exp (B * Real.log (q : ℝ) ^ β)))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp
      (((tendsto_rpow_atTop hβ0).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hB))
  filter_upwards [eventually_ge_atTop 5,
    htend_q.eventually_ge_atTop (max (P₀ : ℝ) 8)] with q hq5 hq_big col
  by_contra hno_mono
  let X : ℝ := Real.exp (Real.exp (B * Real.log (q : ℝ) ^ β))
  let N : ℕ := ⌈X⌉₊
  have hX_le_N : X ≤ (N : ℝ) := Nat.le_ceil X
  have hP0_N : P₀ ≤ N := by
    have : (P₀ : ℝ) ≤ (N : ℝ) := (le_max_left (P₀ : ℝ) 8).trans (hq_big.trans hX_le_N)
    exact_mod_cast this
  have h8_N : 8 ≤ N := by
    have : (8 : ℝ) ≤ (N : ℝ) := (le_max_right (P₀ : ℝ) 8).trans (hq_big.trans hX_le_N)
    exact_mod_cast this
  obtain ⟨c₀, hc₀⟩ := exists_large_color_fiber (by omega : 1 ≤ N) (by omega : 0 < q) col
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun x => col x = c₀)
  have hno_S : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hmem⟩
    have ha0_mem : a ∈ S := by
      have h := hmem 0 (by omega)
      simp only [zero_mul, add_zero] at h
      exact h
    have ha0 := Finset.mem_filter.mp ha0_mem
    refine hno_mono ⟨a, d, hd, fun i hi => ?_⟩
    have hmi := Finset.mem_filter.mp (hmem i hi)
    exact ⟨hmi.1, hmi.2.trans ha0.2.symm⟩
  obtain ⟨p, hp, hp2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  obtain ⟨E, hEcard, hEno⟩ := h1 k N p hk hp2N S (Finset.filter_subset _ _) hno_S
  have hpP0 : P₀ ≤ p := by omega
  have hE_bound := hP₀ p hpP0 hp E hEno
  have hXp : X ≤ (p : ℝ) := hX_le_N.trans (by exact_mod_cast (show N ≤ p by omega))
  have hq_r5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hllp_ge : B * Real.log (q : ℝ) ^ β ≤ Real.log (Real.log (p : ℝ)) := by
    have hl1 : Real.exp (B * Real.log (q : ℝ) ^ β) ≤ Real.log (p : ℝ) := by
      simpa [X, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXp
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hl1
  have hrpow_ge : (B * Real.log (q : ℝ) ^ β) ^ A ≤ Real.log (Real.log (p : ℝ)) ^ A :=
    Real.rpow_le_rpow (by positivity) hllp_ge hA0.le
  have hBA : (B * Real.log (q : ℝ) ^ β) ^ A = (2 / c) * Real.log (q : ℝ) := by
    rw [Real.mul_rpow hB.le (by positivity)]
    have h1A : β * A = 1 := one_div_mul_cancel hA0.ne'
    have hB_pow : B ^ A = 2 / c := by
      dsimp [B]; rw [← Real.rpow_mul (by positivity), h1A, Real.rpow_one]
    have hL_pow : (Real.log (q : ℝ) ^ β) ^ A = Real.log (q : ℝ) := by
      rw [← Real.rpow_mul hlogq_pos.le, h1A, Real.rpow_one]
    rw [hB_pow, hL_pow]
  have h2logq : 2 * Real.log (q : ℝ) ≤ c * Real.log (Real.log (p : ℝ)) ^ A := by
    have hm := mul_le_mul_of_nonneg_left hrpow_ge hc.le
    rw [hBA] at hm
    have hcan : c * (2 / c * Real.log (q : ℝ)) = 2 * Real.log (q : ℝ) := by field_simp [hc.ne']
    linarith
  have hexp_le : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤ ((q : ℝ) ^ 2)⁻¹ := by
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    rw [← Real.exp_log hq2_pos, Real.log_pow, Nat.cast_ofNat, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp_le_4N : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hS_le : (S.card : ℝ) ≤ 4 * (N : ℝ) * ((q : ℝ) ^ 2)⁻¹ := by
    have hES : (S.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hEcard.symm
    rw [hES]
    calc
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := hE_bound
      _ ≤ (4 * (N : ℝ)) * ((q : ℝ) ^ 2)⁻¹ :=
          mul_le_mul hp_le_4N hexp_le (Real.exp_nonneg _) (by positivity)
      _ = 4 * (N : ℝ) * ((q : ℝ) ^ 2)⁻¹ := by ring
  have hN_le_qS : (N : ℝ) ≤ (q : ℝ) * (S.card : ℝ) := by exact_mod_cast hc₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlt_N : (q : ℝ) * (S.card : ℝ) < (N : ℝ) := by
    calc
      (q : ℝ) * (S.card : ℝ) ≤ (q : ℝ) * (4 * (N : ℝ) * ((q : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hS_le hq_pos.le
      _ = (4 / (q : ℝ)) * (N : ℝ) := by field_simp [hq_pos.ne']
      _ < 1 * (N : ℝ) := by
          refine mul_lt_mul_of_pos_right ?_ hN_pos
          rw [div_lt_one hq_pos]
          linarith
      _ = (N : ℝ) := one_mul _
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3
