import OMAReductions.R_Erdos864_erdos_864_R1
import Mathlib

open Filter Finset

namespace OMAE864

lemma repeat_cond (A : Finset ℕ) (hA : Erdos864.HasAtMostOneRepeatedSum A) :
    ∃ s : ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s := by
  classical
  have key : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) →
      1 < (Erdos864.sumRepresentations A (a + b)).card := by
    intro a ha b hb c hc d hd hab hcd hs hne
    have h1 : (a, b) ∈ Erdos864.sumRepresentations A (a + b) := by
      simp [Erdos864.sumRepresentations, ha, hb, hab]
    have h2 : (c, d) ∈ Erdos864.sumRepresentations A (a + b) := by
      simp [Erdos864.sumRepresentations, hc, hd, hcd, hs]
    exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, hne⟩
  by_cases hex : ∃ n, 1 < (Erdos864.sumRepresentations A n).card
  · obtain ⟨n, hn⟩ := hex
    refine ⟨n, ?_⟩
    intro a ha b hb c hc d hd hab hcd hs hne
    exact hA _ _ (key a ha b hb c hc d hd hab hcd hs hne) hn
  · push_neg at hex
    refine ⟨0, ?_⟩
    intro a ha b hb c hc d hd hab hcd hs hne
    exact absurd (key a ha b hb c hc d hd hab hcd hs hne) (not_lt.mpr (hex _))

end OMAE864

theorem OMA.solution : OMA.R_Erdos864_erdos_864_R1.H1 := by
  intro h ε hε
  set m : ℕ := ⌈1 / ε⌉₊ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨N₀, hN⟩ := h m hm1
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN0 A hA hrep => ?_⟩
  have hineq := hN N hN0 A hA (OMAE864.repeat_cond A hrep)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < m := by linarith
  have hinv : 1 / (m : ℝ) ≤ ε := by
    have hc : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have : 1 / ε ≤ (m : ℝ) := by rw [hm]; push_cast; linarith
    rw [div_le_iff₀ hmpos]
    rw [div_le_iff₀ hε] at this
    linarith
  have hr : (3 : ℝ) * m ^ 2 * (#A : ℝ) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 * N := by
    exact_mod_cast hineq
  -- (m+1)/m ≤ 1 + ε, so (m+1)^2 ≤ (1+ε)^2 m^2
  have hq : ((m : ℝ) + 1) ≤ (1 + ε) * m := by
    have : 1 ≤ ε * m := by
      rw [div_le_iff₀ hmpos] at hinv; linarith
    nlinarith
  have hq2 : ((m : ℝ) + 1) ^ 2 ≤ ((1 + ε) * m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hq 2
  have hN0' : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hsq : (#A : ℝ) ^ 2 * 3 ≤ 4 * (1 + ε) ^ 2 * N := by
    have h1 : (3 : ℝ) * m ^ 2 * (#A : ℝ) ^ 2 ≤ 4 * ((1 + ε) * m) ^ 2 * N := by
      have := mul_le_mul_of_nonneg_right hq2 hN0'
      nlinarith
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have : (m : ℝ) ^ 2 * ((#A : ℝ) ^ 2 * 3) ≤ (m : ℝ) ^ 2 * (4 * (1 + ε) ^ 2 * N) := by
      nlinarith
    exact le_of_mul_le_mul_left this hm2
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hN2 : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hN0'
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrhs : 0 ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ two_ne_zero hrhs
  rw [show ((1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)) ^ 2
      = 4 * (1 + ε) ^ 2 * N / 3 by
        rw [mul_pow, mul_pow, div_pow, h3, hN2]; ring]
  rw [le_div_iff₀ (by norm_num)]
  linarith
