import OMAStatements.S_mo_108713
import Mathlib

namespace OMA.P_mo_108713

noncomputable section

open OMA.S_mo_108713 MeasureTheory UnitAddTorus

private lemma norm_mFourier_apply {n : ℕ} (ξ : Fin n → ℤ) (t : UnitAddTorus (Fin n)) :
    ‖mFourier ξ t‖ = 1 := by
  simp [mFourier, fourier_apply, norm_prod, Circle.norm_coe]

private lemma norm_mFourierCoeff_le {n : ℕ}
    (f : Lp ℂ 2 (torusMeasure n)) (ξ : Fin n → ℤ) :
    ‖mFourierCoeff f ξ‖ ≤ ∫ t, ‖f t‖ ∂(torusMeasure n) := by
  calc ‖mFourierCoeff f ξ‖
      = ‖∫ t, mFourier (-ξ) t • f t ∂(torusMeasure n)‖ := rfl
    _ ≤ ∫ t, ‖mFourier (-ξ) t • f t‖ ∂(torusMeasure n) :=
        norm_integral_le_integral_norm _
    _ = ∫ t, ‖f t‖ ∂(torusMeasure n) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_smul, norm_mFourier_apply, one_mul]

private lemma card_box (n K : ℕ) :
    (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(K : ℤ)) K)).card = (2 * K + 1) ^ n := by
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

private lemma cutoff_bound {n : ℕ}
    (f : Lp ℂ 2 (torusMeasure n))
    (g : Fin n → Lp ℂ 2 (torusMeasure n))
    (hg : ∀ (j : Fin n) (ξ : Fin n → ℤ),
      mFourierCoeff (g j) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * mFourierCoeff f ξ)
    (K : ℕ) :
    ∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n) ≤
      (2 : ℝ) ^ n * ((K : ℝ) + 1) ^ n * (∫ t, ‖f t‖ ∂(torusMeasure n)) ^ 2 +
        (∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)) / ((K : ℝ) + 1) ^ 2 := by
  set B := ∫ t, ‖f t‖ ∂(torusMeasure n)
  set G := ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)
  set M : ℝ := (K : ℝ) + 1
  have hMpos : 0 < M := by positivity
  have hBnn : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hf_sum : HasSum (fun ξ => ‖mFourierCoeff f ξ‖ ^ 2) (∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n)) :=
    hasSum_sq_mFourierCoeff f
  have hg_sum : ∀ j : Fin n,
      HasSum (fun ξ => ‖mFourierCoeff (g j) ξ‖ ^ 2) (∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)) :=
    fun j => hasSum_sq_mFourierCoeff (g j)
  let S : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(K : ℤ)) K)
  have hsplit : ∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n) =
      (∑ ξ ∈ S, ‖mFourierCoeff f ξ‖ ^ 2) +
        ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ S}, ‖mFourierCoeff f ξ.1‖ ^ 2 := by
    rw [← hf_sum.tsum_eq, ← hf_sum.summable.sum_add_tsum_compl (s := S)]
    rfl
  have hlow : ∑ ξ ∈ S, ‖mFourierCoeff f ξ‖ ^ 2 ≤ (2 : ℝ) ^ n * M ^ n * B ^ 2 := by
    have h1 : ∑ ξ ∈ S, ‖mFourierCoeff f ξ‖ ^ 2 ≤ ∑ _ξ ∈ S, B ^ 2 := by
      refine Finset.sum_le_sum fun ξ _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_mFourierCoeff_le f ξ) 2
    rw [Finset.sum_const, nsmul_eq_mul, card_box] at h1
    have h2 : ((2 * K + 1 : ℕ) : ℝ) ^ n ≤ (2 * M) ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      push_cast
      linarith
    have h3 : (2 * M) ^ n = (2 : ℝ) ^ n * M ^ n := mul_pow 2 M n
    have h4 : (((2 * K + 1) ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * M ^ n := by
      rw [Nat.cast_pow, ← h3]; exact h2
    calc ∑ ξ ∈ S, ‖mFourierCoeff f ξ‖ ^ 2
        ≤ (((2 * K + 1) ^ n : ℕ) : ℝ) * B ^ 2 := h1
      _ ≤ (2 : ℝ) ^ n * M ^ n * B ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg B)
  have hG_sum : HasSum (fun ξ => ∑ j : Fin n, ‖mFourierCoeff (g j) ξ‖ ^ 2) G := by
    simpa only [G] using hasSum_sum (fun j _ => hg_sum j)
  have hhigh : ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ S}, ‖mFourierCoeff f ξ.1‖ ^ 2 ≤ G / M ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hMpos), mul_comm, ← tsum_mul_left]
    have hpt : ∀ ξ : {ξ : Fin n → ℤ // ξ ∉ S},
        M ^ 2 * ‖mFourierCoeff f ξ.1‖ ^ 2 ≤ ∑ j : Fin n, ‖mFourierCoeff (g j) ξ.1‖ ^ 2 := by
      rintro ⟨ξ, hξ⟩
      have hnot : ¬ ∀ j : Fin n, ξ j ∈ Finset.Icc (-(K : ℤ)) K := by
        simpa [S, Fintype.mem_piFinset] using hξ
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      rw [Finset.mem_Icc] at hj₀
      have hMle : M ^ 2 ≤ (ξ j₀ : ℝ) ^ 2 := by
        have hcase : (K : ℤ) + 1 ≤ ξ j₀ ∨ ξ j₀ ≤ -((K : ℤ) + 1) := by omega
        rcases hcase with hge | hle
        · have : (K : ℝ) + 1 ≤ (ξ j₀ : ℝ) := by exact_mod_cast hge
          nlinarith
        · have : (ξ j₀ : ℝ) ≤ -((K : ℝ) + 1) := by exact_mod_cast hle
          nlinarith
      have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
        have := Real.pi_gt_three
        nlinarith
      have hterm : M ^ 2 * ‖mFourierCoeff f ξ‖ ^ 2 ≤ ‖mFourierCoeff (g j₀) ξ‖ ^ 2 := by
        rw [hg j₀ ξ, norm_mul, mul_pow]
        have hnorm : ‖(2 * Real.pi * Complex.I * (ξ j₀ : ℂ))‖ ^ 2 =
            (2 * Real.pi) ^ 2 * (ξ j₀ : ℝ) ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Complex.norm_ofNat, Complex.norm_intCast,
            Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
          rw [mul_pow, sq_abs]
        rw [hnorm]
        have h1 : M ^ 2 ≤ (2 * Real.pi) ^ 2 * (ξ j₀ : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      exact hterm.trans
        (Finset.single_le_sum (f := fun j => ‖mFourierCoeff (g j) ξ‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ j₀))
    have hsumm_lhs : Summable (fun ξ : {ξ : Fin n → ℤ // ξ ∉ S} =>
        M ^ 2 * ‖mFourierCoeff f ξ.1‖ ^ 2) :=
      (hf_sum.summable.subtype _).mul_left (M ^ 2)
    have hsumm_rhs : Summable (fun ξ : {ξ : Fin n → ℤ // ξ ∉ S} =>
        ∑ j : Fin n, ‖mFourierCoeff (g j) ξ.1‖ ^ 2) :=
      hG_sum.summable.subtype _
    calc ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ S}, M ^ 2 * ‖mFourierCoeff f ξ.1‖ ^ 2
        ≤ ∑' ξ : {ξ : Fin n → ℤ // ξ ∉ S}, ∑ j : Fin n, ‖mFourierCoeff (g j) ξ.1‖ ^ 2 :=
          hsumm_lhs.tsum_le_tsum hpt hsumm_rhs
      _ ≤ ∑' ξ : Fin n → ℤ, ∑ j : Fin n, ‖mFourierCoeff (g j) ξ‖ ^ 2 := by
          have hadd := hG_sum.summable.sum_add_tsum_compl (s := S)
          have hnn : 0 ≤ ∑ ξ ∈ S, ∑ j : Fin n, ‖mFourierCoeff (g j) ξ‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [← hadd]
          exact le_add_of_nonneg_left hnn
      _ = G := hG_sum.tsum_eq
  linarith

end

end OMA.P_mo_108713

theorem OMA.solution : type_of% @OMA.S_mo_108713.main := by
  open OMA.S_mo_108713 OMA.P_mo_108713 MeasureTheory UnitAddTorus in
  intro n hn
  let C₁ : ℝ := ((2 : ℝ) ^ n + 1) ^ 2
  let C₂ : ℝ := ((2 : ℝ) ^ n + 4) ^ 3
  have hC₁pos : 0 < C₁ := by positivity
  have hC₂pos : 0 < C₂ := by positivity
  refine ⟨C₁, C₂, hC₁pos, hC₂pos, fun f g hg => ?_⟩
  set A2 := ∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n)
  set A := Real.sqrt A2
  set B := ∫ t, ‖f t‖ ∂(torusMeasure n)
  set G := ∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)
  have hA2nn : 0 ≤ A2 := integral_nonneg fun _ => sq_nonneg _
  have hAnn : 0 ≤ A := Real.sqrt_nonneg _
  have hBnn : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hGnn : 0 ≤ G := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hAsq : A ^ 2 = A2 := Real.sq_sqrt hA2nn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hA0 : A = 0
  · rw [hA0, Real.zero_rpow (by linarith)]
    positivity
  have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
  have hBpos : 0 < B := by
    by_contra hB0
    have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) hBnn
    have hf0 : ∀ ξ, ‖mFourierCoeff f ξ‖ ^ 2 = 0 := fun ξ => by
      have hle : ‖mFourierCoeff f ξ‖ ≤ B := norm_mFourierCoeff_le f ξ
      rw [hBeq] at hle
      have h0 : ‖mFourierCoeff f ξ‖ = 0 := le_antisymm hle (norm_nonneg _)
      simp [h0]
    have hA20 : A2 = 0 := by
      have hsum : HasSum (fun ξ => ‖mFourierCoeff f ξ‖ ^ 2) A2 := hasSum_sq_mFourierCoeff f
      rw [← hsum.tsum_eq]
      simp [hf0]
    exact hA0 (by simp [A, hA20])
  by_cases hGB : G ≤ B ^ 2
  · have hcut := cutoff_bound f g hg 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one, div_one] at hcut
    have hA2le : A2 ≤ ((2 : ℝ) ^ n + 1) * B ^ 2 := by linarith
    have hAle : A ≤ Real.sqrt ((2 : ℝ) ^ n + 1) * B := by
      rw [← Real.sqrt_sq hBnn, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hA2le
    have hpow : A ^ (1 + (n : ℝ) / 2) = A * A2 ^ ((n : ℝ) / 4) := by
      rw [Real.rpow_add hApos, Real.rpow_one]
      congr 1
      rw [← hAsq, ← Real.rpow_natCast A 2, ← Real.rpow_mul hAnn]
      congr 1; ring
    have hC1bound : Real.sqrt ((2 : ℝ) ^ n + 1) ≤ C₁ ^ ((n : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      have hC1eq : C₁ ^ ((n : ℝ) / 4) = ((2 : ℝ) ^ n + 1) ^ ((n : ℝ) / 2) := by
        show (((2 : ℝ) ^ n + 1) ^ 2) ^ ((n : ℝ) / 4) = _
        rw [← Real.rpow_natCast ((2 : ℝ) ^ n + 1) 2, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hC1eq]
      exact Real.rpow_le_rpow_of_exponent_le (by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        linarith) (by linarith)
    calc A ^ (1 + (n : ℝ) / 2)
        = A * A2 ^ ((n : ℝ) / 4) := hpow
      _ ≤ (Real.sqrt ((2 : ℝ) ^ n + 1) * B) * A2 ^ ((n : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hAle (by positivity)
      _ = B * (Real.sqrt ((2 : ℝ) ^ n + 1) * A2 ^ ((n : ℝ) / 4)) := by ring
      _ ≤ B * (C₁ ^ ((n : ℝ) / 4) * A2 ^ ((n : ℝ) / 4)) := by
          gcongr
      _ = B * (C₁ * A2) ^ ((n : ℝ) / 4) := by
          rw [Real.mul_rpow (le_of_lt hC₁pos) hA2nn]
      _ ≤ B * (C₁ * A2 + C₂ * G) ^ ((n : ℝ) / 4) := by
          gcongr
          linarith [mul_nonneg (le_of_lt hC₂pos) hGnn]
  · push Not at hGB
    have hGpos : 0 < G := lt_trans (sq_pos_of_pos hBpos) hGB
    have hratio : 1 < G / B ^ 2 := (one_lt_div (sq_pos_of_pos hBpos)).mpr hGB
    set t : ℝ := (G / B ^ 2) ^ (1 / ((n : ℝ) + 2))
    have ht_gt1 : 1 < t := Real.one_lt_rpow hratio (by positivity)
    have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt1
    have hfl_ge1 : 1 ≤ Nat.floor t := Nat.le_floor (by exact_mod_cast le_of_lt ht_gt1)
    let K : ℕ := Nat.floor t - 1
    have hM_eq : (K : ℝ) + 1 = (Nat.floor t : ℝ) := by
      have : K + 1 = Nat.floor t := Nat.sub_add_cancel hfl_ge1
      exact_mod_cast this
    have hM_le : (Nat.floor t : ℝ) ≤ t := Nat.floor_le (le_of_lt ht_pos)
    have hM_gt : t / 2 < (Nat.floor t : ℝ) := by
      have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      have h2 : (1 : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast hfl_ge1
      linarith
    have hM_pos : 0 < (Nat.floor t : ℝ) := by linarith
    have hcut := cutoff_bound f g hg K
    rw [hM_eq] at hcut
    have hterm1 : (2 : ℝ) ^ n * (Nat.floor t : ℝ) ^ n * B ^ 2 ≤ (2 : ℝ) ^ n * t ^ n * B ^ 2 := by
      gcongr
    have hterm2 : G / (Nat.floor t : ℝ) ^ 2 ≤ 4 * G / t ^ 2 := by
      have hsq : t ^ 2 / 4 < (Nat.floor t : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) (sq_pos_of_pos ht_pos)]
      nlinarith
    have ht_pow : t ^ ((n : ℝ) + 2) = G / B ^ 2 := by
      dsimp only [t]
      rw [← Real.rpow_mul (by positivity)]
      have hne : (n : ℝ) + 2 ≠ 0 := by linarith
      rw [one_div_mul_cancel hne, Real.rpow_one]
    have hG_div : G / t ^ 2 = t ^ n * B ^ 2 := by
      have ht_split : t ^ ((n : ℝ) + 2) = t ^ n * t ^ 2 := by
        rw [Real.rpow_add ht_pos, Real.rpow_natCast, Real.rpow_two]
      have h1 : t ^ n * t ^ 2 * B ^ 2 = G := by
        rw [← ht_split, ht_pow, div_mul_cancel₀ G (ne_of_gt (sq_pos_of_pos hBpos))]
      rw [div_eq_iff (ne_of_gt (sq_pos_of_pos ht_pos))]
      linarith
    have hA2le : A2 ≤ ((2 : ℝ) ^ n + 4) * (t ^ n * B ^ 2) := by
      have : 4 * G / t ^ 2 = 4 * (G / t ^ 2) := by ring
      rw [this, hG_div] at hterm2
      linarith
    have hA_rpow : A ^ (1 + (n : ℝ) / 2) = A2 ^ (((n : ℝ) + 2) / 4) := by
      rw [← hAsq, ← Real.rpow_natCast A 2, ← Real.rpow_mul hAnn]
      congr 1; ring
    have htB_rpow : (t ^ n * B ^ 2) ^ (((n : ℝ) + 2) / 4) = B * G ^ ((n : ℝ) / 4) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have h1 : (t ^ n) ^ (((n : ℝ) + 2) / 4) = (G / B ^ 2) ^ ((n : ℝ) / 4) := by
        rw [← Real.rpow_natCast t n, ← Real.rpow_mul (le_of_lt ht_pos)]
        have hexp : (n : ℝ) * (((n : ℝ) + 2) / 4) = ((n : ℝ) + 2) * ((n : ℝ) / 4) := by ring
        rw [hexp, Real.rpow_mul (le_of_lt ht_pos), ht_pow]
      have h2 : (B ^ 2) ^ (((n : ℝ) + 2) / 4) = B * (B ^ 2) ^ ((n : ℝ) / 4) := by
        rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hBnn, ← Real.rpow_mul hBnn]
        push_cast
        have hexp : (2 : ℝ) * (((n : ℝ) + 2) / 4) = 1 + (2 : ℝ) * ((n : ℝ) / 4) := by ring
        rw [hexp, Real.rpow_add hBpos, Real.rpow_one]
      rw [h1, h2, Real.div_rpow hGnn (by positivity)]
      have hB2ne : (B ^ 2) ^ ((n : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (sq_pos_of_pos hBpos) _)
      field_simp [hB2ne]
    have hC2bound : ((2 : ℝ) ^ n + 4) ^ (((n : ℝ) + 2) / 4) ≤ C₂ ^ ((n : ℝ) / 4) := by
      have hC2eq : C₂ ^ ((n : ℝ) / 4) = ((2 : ℝ) ^ n + 4) ^ (3 * (n : ℝ) / 4) := by
        show (((2 : ℝ) ^ n + 4) ^ 3) ^ ((n : ℝ) / 4) = _
        rw [← Real.rpow_natCast ((2 : ℝ) ^ n + 4) 3, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hC2eq]
      exact Real.rpow_le_rpow_of_exponent_le (by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        linarith) (by linarith)
    calc A ^ (1 + (n : ℝ) / 2)
        = A2 ^ (((n : ℝ) + 2) / 4) := hA_rpow
      _ ≤ (((2 : ℝ) ^ n + 4) * (t ^ n * B ^ 2)) ^ (((n : ℝ) + 2) / 4) :=
          Real.rpow_le_rpow hA2nn hA2le (by positivity)
      _ = ((2 : ℝ) ^ n + 4) ^ (((n : ℝ) + 2) / 4) * (t ^ n * B ^ 2) ^ (((n : ℝ) + 2) / 4) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ n + 4) ^ (((n : ℝ) + 2) / 4) * (B * G ^ ((n : ℝ) / 4)) := by
          rw [htB_rpow]
      _ = B * (((2 : ℝ) ^ n + 4) ^ (((n : ℝ) + 2) / 4) * G ^ ((n : ℝ) / 4)) := by ring
      _ ≤ B * (C₂ ^ ((n : ℝ) / 4) * G ^ ((n : ℝ) / 4)) := by gcongr
      _ = B * (C₂ * G) ^ ((n : ℝ) / 4) := by
          rw [Real.mul_rpow (le_of_lt hC₂pos) hGnn]
      _ ≤ B * (C₁ * A2 + C₂ * G) ^ ((n : ℝ) / 4) := by
          gcongr
          linarith [mul_nonneg (le_of_lt hC₁pos) hA2nn]
