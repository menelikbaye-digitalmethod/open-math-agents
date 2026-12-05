import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1
import Mathlib

-- Step Erdos1072.erdos_1072.variants.littleo.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1072.erdos_1072.variants.littleo.R1.H2.R1

/-!
Bridge to little-o. Given `c > 0`, take `m = ⌈1 / c⌉ + 1`, so `1 / m < c`. The set of
exceptional primes up to `x` is contained in the filtered `Finset.range (x + 1)`, so its size
`A(x)` is at most that count, and for `x ≥ N ≥ 2` the hypothesis `m A(x) log x ≤ x` with
`log x > 0` gives `A(x) ≤ x / (m log x) ≤ c x / log x`.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1.H1
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set m : ℕ := ⌈1 / c⌉₊ + 1 with hmdef
  have hmpos : (0 : ℝ) < m := by rw [hmdef]; positivity
  have hm : 1 / c < (m : ℝ) := by
    rw [hmdef]; push_cast; linarith [Nat.le_ceil (1 / c)]
  have hinv : 1 / (m : ℝ) ≤ c := by
    rw [div_le_iff₀ hmpos]
    rw [div_lt_iff₀ hc] at hm
    linarith
  obtain ⟨N, hN2, hN⟩ := h m (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun x hx => ?_⟩
  have h1 := hN x hx
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast (le_trans hN2 hx)
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hsub : ({p : ℕ | p.Prime ∧ p % 4 = 3 ∧
        (∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (Nat.factorial k : ZMod p) ≠ -1 ∧
          (Nat.factorial k : ZMod p) ≠ (-1) ^ k)} ∩ Set.Icc 0 x) ⊆
      ↑((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
        ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (Nat.factorial k : ZMod p) ≠ -1 ∧
          (Nat.factorial k : ZMod p) ≠ (-1) ^ k)) := by
    intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_Icc] at hp ⊢
    exact ⟨by omega, hp.1⟩
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hcard
  have hcardR : ((({p : ℕ | p.Prime ∧ p % 4 = 3 ∧
        (∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (Nat.factorial k : ZMod p) ≠ -1 ∧
          (Nat.factorial k : ZMod p) ≠ (-1) ^ k)} ∩ Set.Icc 0 x).ncard : ℕ) : ℝ) ≤
      (((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
        ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (Nat.factorial k : ZMod p) ≠ -1 ∧
          (Nat.factorial k : ZMod p) ≠ (-1) ^ k)).card : ℝ) := by
    exact_mod_cast hcard
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hb : (((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
        ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (Nat.factorial k : ZMod p) ≠ -1 ∧
          (Nat.factorial k : ZMod p) ≠ (-1) ^ k)).card : ℝ) ≤ c * ((x : ℝ) / Real.log x) := by
    rw [mul_div_assoc', le_div_iff₀ hlog]
    have hcm : 1 ≤ c * m := by rw [div_le_iff₀ hmpos] at hinv; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧
      p % 4 = 3 ∧ ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (Nat.factorial k : ZMod p) ≠ -1 ∧
        (Nat.factorial k : ZMod p) ≠ (-1) ^ k)).card)]
  linarith
