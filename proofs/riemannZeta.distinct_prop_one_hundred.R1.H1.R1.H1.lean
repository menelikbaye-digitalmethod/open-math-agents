import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `riemannZeta.distinct_prop_one_hundred.R1.H1.R1.H1`

We prove both halves of `H1`:
1. **1-Lipschitz bound for the Montgomery pair-correlation integral**: the integrand
   `f v := 1 - Real.sinc (Real.pi * v) ^ 2` is continuous and satisfies `f v ≤ 1` everywhere
   (since `0 ≤ Real.sinc (Real.pi * v) ^ 2`). By `intervalIntegral.integral_add_adjacent_intervals`
   and `intervalIntegral.integral_mono_on`, for all `a ≤ b` we have
   `(∫ v in 0..b, f v) - (∫ v in 0..a, f v) = ∫ v in a..b, f v ≤ ∫ _ in a..b, 1 = b - a`.
2. **Finite lower `ε`-net on `[1 / 2, B]`**: choose `K : ℕ` with `(B - 1 / 2) / ε < K`, set
   `δ := (B - 1 / 2) / K ≤ ε`, and form `G := (Finset.range K).image (fun k => 1 / 2 + k * δ)`.
   For every `x ∈ [1 / 2, B]`, `k := min (K - 1) ⌊(x - 1 / 2) / δ⌋₊` lies in `Finset.range K`
   and satisfies `1 / 2 + k * δ ≤ x` and `x - (1 / 2 + k * δ) ≤ δ ≤ ε`.
-/

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R1_H1_R1.H1 := by
  classical
  constructor
  · intro a b hab
    let f : ℝ → ℝ := fun v => 1 - Real.sinc (Real.pi * v) ^ 2
    have hf_cont : Continuous f :=
      continuous_const.sub ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)
    have hadj : (∫ v in (0 : ℝ)..a, f v) + (∫ v in a..b, f v) = ∫ v in (0 : ℝ)..b, f v :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 a) (hf_cont.intervalIntegrable a b)
    have hmono : (∫ v in a..b, f v) ≤ ∫ _ in a..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab (hf_cont.intervalIntegrable a b)
        intervalIntegrable_const fun v _ => by
          dsimp only [f]
          nlinarith [sq_nonneg (Real.sinc (Real.pi * v))]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
    linarith
  · intro B ε hB hε
    obtain ⟨K, hKgt⟩ := exists_nat_gt ((B - 1 / 2) / ε)
    have hKpos_real : (0 : ℝ) < (K : ℝ) :=
      lt_of_le_of_lt (div_nonneg (by linarith) hε.le) hKgt
    have hKpos : 0 < K := Nat.cast_pos.mp hKpos_real
    let δ : ℝ := (B - 1 / 2) / (K : ℝ)
    have hδ_pos : 0 < δ := div_pos (by linarith) hKpos_real
    have hδ_le : δ ≤ ε := by
      have hmul : B - 1 / 2 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hKgt
      exact ((div_lt_iff₀ hKpos_real).mpr (by linarith)).le
    let G : Finset ℝ := (Finset.range K).image (fun k : ℕ => (1 / 2 : ℝ) + (k : ℝ) * δ)
    refine ⟨G, ?_, ?_⟩
    · intro u hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      have hnn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
      linarith
    · intro x hx
      let k : ℕ := min (K - 1) ⌊(x - 1 / 2) / δ⌋₊
      have hk_lt : k < K := lt_of_le_of_lt (min_le_left _ _) (by omega)
      have hu_mem : (1 / 2 : ℝ) + (k : ℝ) * δ ∈ G :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩
      have hle_x : (1 / 2 : ℝ) + (k : ℝ) * δ ≤ x := by
        have hk_fl : (k : ℝ) ≤ (⌊(x - 1 / 2) / δ⌋₊ : ℝ) :=
          Nat.cast_le.mpr (min_le_right _ _)
        have hfl_le : (⌊(x - 1 / 2) / δ⌋₊ : ℝ) ≤ (x - 1 / 2) / δ :=
          Nat.floor_le (div_nonneg (by linarith [hx.1]) hδ_pos.le)
        have hmul : (k : ℝ) * δ ≤ x - 1 / 2 := (le_div_iff₀ hδ_pos).mp (hk_fl.trans hfl_le)
        linarith
      have hgap : x - ((1 / 2 : ℝ) + (k : ℝ) * δ) ≤ ε := by
        by_cases hcase : ⌊(x - 1 / 2) / δ⌋₊ ≤ K - 1
        · have hk_eq : k = ⌊(x - 1 / 2) / δ⌋₊ := min_eq_right hcase
          have hlt : (x - 1 / 2) / δ < (k : ℝ) + 1 := by
            rw [hk_eq]
            exact Nat.lt_floor_add_one ((x - 1 / 2) / δ)
          have hmul : x - 1 / 2 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hlt
          linarith
        · have hk_eq : k = K - 1 := min_eq_left (le_of_not_ge hcase)
          have hk_cast : (k : ℝ) = (K : ℝ) - 1 := by
            rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
          have hKδ : (K : ℝ) * δ = B - 1 / 2 := mul_div_cancel₀ (B - 1 / 2) hKpos_real.ne'
          have hu_eq : (1 / 2 : ℝ) + (k : ℝ) * δ = B - δ := by
            rw [hk_cast]
            linarith
          linarith [hx.2]
      exact ⟨(1 / 2 : ℝ) + (k : ℝ) * δ, hu_mem, hle_x, hgap⟩
