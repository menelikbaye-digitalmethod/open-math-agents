import OMAReductions.R_Erdos967_erdos_967_variants_two_three_five_R1

/-!
# Step H2 of Erdos967.erdos_967.variants.two_three_five.R1

`log 2, log 3, log 5` are linearly independent over `ℚ` (unique factorisation). Let
`g₀ log 2 + g₁ log 3 + g₂ log 5 = 0` with `gᵢ ∈ ℚ`. Multiplying by the product `D` of the
denominators gives integers `nᵢ = gᵢ D` with `n₀ log 2 + n₁ log 3 + n₂ log 5 = 0`, hence
`2^n₀ 3^n₁ 5^n₂ = 1` in `ℚ`. Taking the `2`-, `3`- and `5`-adic valuations gives
`n₀ = n₁ = n₂ = 0`, so every `gᵢ = 0`.
-/

namespace OMA.P16Erdos967

theorem vq (p n : ℕ) [Fact p.Prime] (h : ¬ p ∣ n) : padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero]

theorem vs (p : ℕ) [hp : Fact p.Prime] : padicValRat p (p : ℚ) = 1 :=
  padicValRat.self hp.out.one_lt

theorem val (p : ℕ) [Fact p.Prime] (a b c : ℤ) :
    padicValRat p (((2 : ℕ) : ℚ) ^ a * ((3 : ℕ) : ℚ) ^ b * ((5 : ℕ) : ℚ) ^ c) =
      a * padicValRat p ((2 : ℕ) : ℚ) + b * padicValRat p ((3 : ℕ) : ℚ) +
        c * padicValRat p ((5 : ℕ) : ℚ) := by
  have h2 : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h3 : ((3 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h5 : ((5 : ℕ) : ℚ) ≠ 0 := by norm_num
  rw [padicValRat.mul (mul_ne_zero (zpow_ne_zero a h2) (zpow_ne_zero b h3)) (zpow_ne_zero c h5),
    padicValRat.mul (zpow_ne_zero a h2) (zpow_ne_zero b h3),
    padicValRat.zpow, padicValRat.zpow, padicValRat.zpow]

end OMA.P16Erdos967

open OMA.P16Erdos967 in
theorem OMA.solution : OMA.R_Erdos967_erdos_967_variants_two_three_five_R1.H2 := by
  unfold OMA.R_Erdos967_erdos_967_variants_two_three_five_R1.H2
  rw [Fintype.linearIndependent_iff]
  intro g hg0
  have e0 : (![Real.log 2, Real.log 3, Real.log 5] : Fin 3 → ℝ) 0 = Real.log 2 := rfl
  have e1 : (![Real.log 2, Real.log 3, Real.log 5] : Fin 3 → ℝ) 1 = Real.log 3 := rfl
  have e2 : (![Real.log 2, Real.log 3, Real.log 5] : Fin 3 → ℝ) 2 = Real.log 5 := rfl
  have hg : (g 0 : ℝ) * Real.log 2 + (g 1 : ℝ) * Real.log 3 + (g 2 : ℝ) * Real.log 5 = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, e0, e1, e2] using hg0
  -- clear denominators
  have hd : ∀ i, ((g i).den : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (g i).den_ne_zero
  have hD : ((g 0).den * (g 1).den * (g 2).den : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hd 0) (hd 1)) (hd 2)
  obtain ⟨n0, hn0⟩ : ∃ n : ℤ, (n : ℚ) = g 0 * ((g 0).den * (g 1).den * (g 2).den) :=
    ⟨(g 0).num * (g 1).den * (g 2).den, by push_cast; rw [← Rat.mul_den_eq_num (g 0)]; ring⟩
  obtain ⟨n1, hn1⟩ : ∃ n : ℤ, (n : ℚ) = g 1 * ((g 0).den * (g 1).den * (g 2).den) :=
    ⟨(g 1).num * (g 0).den * (g 2).den, by push_cast; rw [← Rat.mul_den_eq_num (g 1)]; ring⟩
  obtain ⟨n2, hn2⟩ : ∃ n : ℤ, (n : ℚ) = g 2 * ((g 0).den * (g 1).den * (g 2).den) :=
    ⟨(g 2).num * (g 0).den * (g 1).den, by push_cast; rw [← Rat.mul_den_eq_num (g 2)]; ring⟩
  have c0 : (n0 : ℝ) = (g 0 : ℝ) * ((g 0).den * (g 1).den * (g 2).den : ℝ) := by
    exact_mod_cast hn0
  have c1 : (n1 : ℝ) = (g 1 : ℝ) * ((g 0).den * (g 1).den * (g 2).den : ℝ) := by
    exact_mod_cast hn1
  have c2 : (n2 : ℝ) = (g 2 : ℝ) * ((g 0).den * (g 1).den * (g 2).den : ℝ) := by
    exact_mod_cast hn2
  have hreal : (n0 : ℝ) * Real.log 2 + (n1 : ℝ) * Real.log 3 + (n2 : ℝ) * Real.log 5 = 0 := by
    rw [c0, c1, c2]
    linear_combination ((g 0).den * (g 1).den * (g 2).den : ℝ) * hg
  -- exponentiate
  have p2 : (0 : ℝ) < (2 : ℝ) ^ n0 := zpow_pos (by norm_num) n0
  have p3 : (0 : ℝ) < (3 : ℝ) ^ n1 := zpow_pos (by norm_num) n1
  have p5 : (0 : ℝ) < (5 : ℝ) ^ n2 := zpow_pos (by norm_num) n2
  have hlog : Real.log ((2 : ℝ) ^ n0 * (3 : ℝ) ^ n1 * (5 : ℝ) ^ n2) = 0 := by
    rw [Real.log_mul (mul_pos p2 p3).ne' p5.ne', Real.log_mul p2.ne' p3.ne',
      Real.log_zpow, Real.log_zpow, Real.log_zpow]
    exact hreal
  have h1 : (2 : ℝ) ^ n0 * (3 : ℝ) ^ n1 * (5 : ℝ) ^ n2 = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (mul_pos (mul_pos p2 p3) p5) hlog
  have hq : ((2 : ℕ) : ℚ) ^ n0 * ((3 : ℕ) : ℚ) ^ n1 * ((5 : ℕ) : ℚ) ^ n2 = 1 := by
    have h1' : ((((2 : ℕ) : ℚ) ^ n0 * ((3 : ℕ) : ℚ) ^ n1 * ((5 : ℕ) : ℚ) ^ n2 : ℚ) : ℝ) =
        ((1 : ℚ) : ℝ) := by
      push_cast
      exact h1
    exact Rat.cast_injective h1'
  -- valuations
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have v2 := val 2 n0 n1 n2
  have v3 := val 3 n0 n1 n2
  have v5 := val 5 n0 n1 n2
  rw [hq, padicValRat.one, vs 2, vq 2 3 (by decide), vq 2 5 (by decide)] at v2
  rw [hq, padicValRat.one, vs 3, vq 3 2 (by decide), vq 3 5 (by decide)] at v3
  rw [hq, padicValRat.one, vs 5, vq 5 2 (by decide), vq 5 3 (by decide)] at v5
  have z0 : n0 = 0 := by omega
  have z1 : n1 = 0 := by omega
  have z2 : n2 = 0 := by omega
  rw [z0, Int.cast_zero, eq_comm, mul_eq_zero] at hn0
  rw [z1, Int.cast_zero, eq_comm, mul_eq_zero] at hn1
  rw [z2, Int.cast_zero, eq_comm, mul_eq_zero] at hn2
  have g0 : g 0 = 0 := hn0.resolve_right hD
  have g1 : g 1 = 0 := hn1.resolve_right hD
  have g2 : g 2 = 0 := hn2.resolve_right hD
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact g2
