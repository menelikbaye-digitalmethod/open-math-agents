import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1

/-! Iterating an eightfold density improvement doubles the logarithm at each step. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1

open Erdos142 Filter Real

/-- Qualitative density decay supplies a starting interval beyond any cutoff. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∀ j L : ℕ,
    ∃ N : ℕ, L ≤ N ∧ 2 ^ (3 * j) * r k N ≤ N

/-- Improve an already attained density by a factor of eight at a cost
of at most squaring the interval length. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∃ L : ℕ, ∀ᶠ j : ℕ in atTop,
    ∀ N : ℕ, L ≤ N → 2 ^ (3 * j) * r k N ≤ N →
      ∃ M : ℕ, N ≤ M ∧ M ≤ N ^ 2 ∧ 2 ^ (3 * (j + 1)) * r k M ≤ M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1.H2 := by
  intro seed step
  refine ⟨2, by norm_num, ?_⟩
  intro k hk h5
  obtain ⟨L, hL⟩ := step k hk h5
  obtain ⟨s, hs⟩ := eventually_atTop.mp hL
  obtain ⟨B, hB, hseed⟩ := seed k hk h5 s (max L 1)
  have iter (t : ℕ) : ∃ N : ℕ, B ≤ N ∧
      log (N : ℝ) ≤ (2 : ℝ) ^ t * log (B : ℝ) ∧
      2 ^ (3 * (s + t)) * r k N ≤ N := by
    induction t with
    | zero => exact ⟨B, le_rfl, by simp, by simpa using hseed⟩
    | succ t ih =>
      obtain ⟨N, hN, hlog, hd⟩ := ih
      obtain ⟨M, hM, hsq, hd'⟩ := hs (s + t) (by omega) N (by omega) hd
      refine ⟨M, hN.trans hM, ?_, hd'⟩
      have hpos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have he := Real.log_le_log hpos (by exact_mod_cast hsq : (M : ℝ) ≤ (N : ℝ) ^ 2)
      rw [Real.log_pow] at he
      rw [pow_succ]
      push_cast at he
      linarith
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (log (B : ℝ) ^ 2) (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop (3 * (a + 2))] with i hi
  let t := i / 3 + 1
  obtain ⟨N, hN, hlog, hd⟩ := iter t
  refine ⟨N, by omega, ?_, ?_⟩
  · rw [Real.rpow_two]
    calc
      log (N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ t * log (B : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_natCast_nonneg N) hlog 2
      _ = (2 : ℝ) ^ (t * 2) * log (B : ℝ) ^ 2 := by rw [mul_pow, pow_mul]
      _ ≤ (2 : ℝ) ^ (t * 2) * 2 ^ a := by gcongr
      _ = (2 : ℝ) ^ (t * 2 + a) := (pow_add ..).symm
      _ ≤ (2 : ℝ) ^ i := by apply pow_le_pow_right₀ (by norm_num); dsimp [t]; omega
  · apply le_trans _ hd
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    dsimp [t]
    omega

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1
