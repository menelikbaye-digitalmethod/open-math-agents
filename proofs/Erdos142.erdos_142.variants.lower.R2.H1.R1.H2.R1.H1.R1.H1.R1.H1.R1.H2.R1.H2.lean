import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.PBlock
open Finset
open scoped BigOperators

theorem expect_fin (N : ℕ) (f : ℕ → ℝ) :
    (𝔼 i : Fin N, f i.val) = (∑ i ∈ range N, f i) / N := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => f i) N]

theorem block_sum (f : ℕ → ℝ) (P : ℕ) : ∀ q : ℕ,
    ∑ i ∈ range (q * P), f i = ∑ m ∈ range q, ∑ i ∈ range P, f (m * P + i)
  | 0 => by simp
  | q + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, block_sum f P q, Finset.sum_range_succ]

end OMA.PBlock

open Real Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x a N f hx ha hN hf hmean
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (exp_pos _) hN
  have hNnat : 0 < N := by exact_mod_cast hNpos
  -- e^{(2+x)^2} ≥ 2 e^{2x} + stuff
  have hkey : 2 * exp (2 * x) ≤ exp ((2 + x) ^ 2) := by
    have h1 : (2 : ℝ) ≤ exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    calc 2 * exp (2 * x) ≤ exp 1 * exp (2 * x) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (1 + 2 * x) := by rw [exp_add]
      _ ≤ exp ((2 + x) ^ 2) := exp_le_exp.mpr (by nlinarith)
  set U := exp (-x) * N with hU
  have hUpos : 0 < U := by rw [hU]; positivity
  have hU2 : 2 * exp x ≤ U := by
    have h1 : 2 * exp (2 * x) ≤ N := hkey.trans hN
    have h2 : exp (2 * x) = exp x * exp x := by rw [← exp_add]; ring_nf
    have h3 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    rw [hU]
    calc 2 * exp x = exp (-x) * (2 * (exp x * exp x)) := by
          rw [show exp (-x) * (2 * (exp x * exp x)) = 2 * exp x * (exp (-x) * exp x) by ring, h3,
            mul_one]
      _ ≤ exp (-x) * N := mul_le_mul_of_nonneg_left (by rw [← h2]; exact h1) (exp_pos _).le
  have hex1 : (1 : ℝ) ≤ exp x := Real.one_le_exp (by linarith)
  set n := ⌊U / 2⌋₊ with hn
  have hn1 : 1 ≤ n := by
    rw [hn, Nat.one_le_floor_iff]
    linarith
  obtain ⟨P, hPprime, hPlo, hPhi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hnle : (n : ℝ) ≤ U / 2 := Nat.floor_le (by positivity)
  have hnlt : U / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hPU : (P : ℝ) ≤ U := by
    have : (P : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hPhi
    linarith
  have hPgt : U / 2 < (P : ℝ) := by
    have : (n : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hPlo
    linarith
  have hPpos : (0 : ℝ) < P := by linarith
  have hexN : exp (-x) ≤ 1 := by rw [exp_neg]; exact inv_le_one_of_one_le₀ hex1
  have hUN : U ≤ N := by rw [hU]; nlinarith
  have hPN : P ≤ N := by
    have : (P : ℝ) ≤ N := hPU.trans hUN
    exact_mod_cast this
  set q := N / P with hq
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff hPprime.pos).mpr hPN
  have hqP : q * P ≤ N := Nat.div_mul_le_self N P
  have htail : N - q * P < P := by
    have h := Nat.lt_mul_div_succ N hPprime.pos
    have e : P * (N / P + 1) = q * P + P := by rw [hq]; ring
    rw [e] at h
    omega
  -- sums
  rw [OMA.PBlock.expect_fin, le_div_iff₀ hNpos] at hmean
  have hsplit : ∑ i ∈ range N, f i = ∑ i ∈ range (q * P), f i +
      ∑ i ∈ range (N - q * P), f (q * P + i) := by
    rw [← Finset.sum_range_add]
    congr 2
    omega
  have htailsum : ∑ i ∈ range (N - q * P), f (q * P + i) ≤ (P : ℝ) := by
    calc ∑ i ∈ range (N - q * P), f (q * P + i) ≤ ∑ _i ∈ range (N - q * P), (1 : ℝ) :=
          sum_le_sum fun i hi => hf _ (by have := mem_range.mp hi; omega)
      _ = ((N - q * P : ℕ) : ℝ) := by simp
      _ ≤ P := by exact_mod_cast htail.le
  rw [OMA.PBlock.block_sum] at hsplit
  have hblocks : a * N ≤ ∑ m ∈ range q, ∑ i ∈ range P, f (m * P + i) := by
    have h1 : (a + exp (-x)) * N = a * N + U := by rw [hU]; ring
    linarith
  -- some block is good
  obtain ⟨m, hm, hmgood⟩ : ∃ m ∈ range q, a * P ≤ ∑ i ∈ range P, f (m * P + i) := by
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ m ∈ range q, ∑ i ∈ range P, f (m * P + i) < ∑ _m ∈ range q, a * P :=
      sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hq1⟩ hcon
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    have h2 : (q : ℝ) * P ≤ N := by exact_mod_cast hqP
    nlinarith
  have hmq := mem_range.mp hm
  refine ⟨P, m, hPprime, ?_, ?_, ?_, ?_⟩
  · linarith
  · calc (m + 1) * P ≤ q * P := Nat.mul_le_mul_right P hmq
      _ ≤ N := hqP
  · -- exp(-(2+x)^2) N ≤ exp(-x) P
    have h1 : exp (-(2 + x) ^ 2) * exp ((2 + x) ^ 2) = 1 := by rw [← exp_add]; simp
    have h2 : exp (-(2 + x) ^ 2) * (2 * exp (2 * x)) ≤ 1 := by
      calc exp (-(2 + x) ^ 2) * (2 * exp (2 * x)) ≤ exp (-(2 + x) ^ 2) * exp ((2 + x) ^ 2) :=
            mul_le_mul_of_nonneg_left hkey (exp_pos _).le
        _ = 1 := h1
    have h3 : exp (-x) * exp (-x) * exp (2 * x) = 1 := by
      rw [← exp_add, ← exp_add]; ring_nf; simp
    -- exp(-(2+x)^2) ≤ exp(-x)^2 / 2
    have h4 : exp (-(2 + x) ^ 2) ≤ exp (-x) * exp (-x) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have e : exp (-(2 + x) ^ 2) * 2 = exp (-(2 + x) ^ 2) * (2 * exp (2 * x)) *
          (exp (-x) * exp (-x)) := by
        calc exp (-(2 + x) ^ 2) * 2 = exp (-(2 + x) ^ 2) * 2 * (exp (-x) * exp (-x) * exp (2 * x)) := by
              rw [h3, mul_one]
          _ = _ := by ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) h2
    calc exp (-(2 + x) ^ 2) * N ≤ exp (-x) * exp (-x) / 2 * N :=
          mul_le_mul_of_nonneg_right h4 hNpos.le
      _ = exp (-x) * (U / 2) := by rw [hU]; ring
      _ ≤ exp (-x) * P := mul_le_mul_of_nonneg_left hPgt.le (exp_pos _).le
  · rw [OMA.PBlock.expect_fin P (fun i => f (m * P + i)), le_div_iff₀ hPpos]
    exact hmgood
