import OMAStatements.S_arxiv_2004_06937
import Mathlib

namespace OMA_arxiv_2004_06937

open Set MeasureTheory Complex Filter
open scoped Topology

/-! ### Part 1: `¬ ClassicalComplete` via finite-time blowup at `t = 0` -/

private lemma one_sub_cos_eq_two_sin_sq (t : ℝ) :
    1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
  have h := Real.cos_two_mul (t / 2)
  have h2 : 2 * (t / 2) = t := by ring
  rw [h2] at h
  have hsc := Real.sin_sq_add_cos_sq (t / 2)
  linarith

private lemma one_sub_cos_pos_of_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - Real.cos t := by
  rw [one_sub_cos_eq_two_sin_sq]
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_gt_three])
  positivity

private lemma not_classicalComplete : ¬ OMA.S_arxiv_2004_06937.ClassicalComplete := by
  intro hCC
  let p : OMA.S_arxiv_2004_06937.Path := {
    x := fun t => -t
    y := fun _ => 0
    z := fun t => Real.cos (t / 2) / Real.sin (t / 2)
    ξ := fun t => -1 / (1 - Real.cos t)
    η := fun _ => 0
    ζ := fun _ => 1
  }
  have hp : OMA.S_arxiv_2004_06937.Integrates p (Ioo 0 1) := by
    intro t ht
    have hpos : 0 < 1 - Real.cos t := one_sub_cos_pos_of_Ioo ht
    have hne : 1 - Real.cos t ≠ 0 := ne_of_gt hpos
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_gt_three])
    have hsin_ne : Real.sin (t / 2) ≠ 0 := ne_of_gt hsin_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hdx : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      refine hdx.congr_deriv ?_
      dsimp only [p, OMA.S_arxiv_2004_06937.coefficient]
      rw [Real.cos_neg, Real.cos_zero]
      have h1 : 2 - Real.cos t - 1 = 1 - Real.cos t := by ring
      rw [h1]
      field_simp [hne]
      ring
    · exact hasDerivAt_const t (0 : ℝ)
    · have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) t :=
        (hasDerivAt_id t).div_const 2
      have hnum : HasDerivAt (fun s : ℝ => Real.cos (s / 2))
          (-Real.sin (t / 2) * (1 / 2)) t := hhalf.cos
      have hden : HasDerivAt (fun s : ℝ => Real.sin (s / 2))
          (Real.cos (t / 2) * (1 / 2)) t := hhalf.sin
      refine (hnum.div hden hsin_ne).congr_deriv ?_
      dsimp only [p]
      rw [one_sub_cos_eq_two_sin_sq]
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      field_simp [hsin_ne]
      nlinarith
    · have hden : HasDerivAt (fun s : ℝ => 1 - Real.cos s) (Real.sin t) t := by
        have hc := (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)
        exact hc.congr_deriv (by ring)
      have hdiv := (hasDerivAt_const t (-1 : ℝ)).div hden hne
      refine hdiv.congr_deriv ?_
      dsimp only [p]
      rw [Real.sin_neg]
      field_simp [hne]
      ring
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      dsimp only [p]
      rw [Real.sin_zero]
      ring
    · exact hasDerivAt_const t (1 : ℝ)
  obtain ⟨q, hq, _, _, _, hEqξ, _, _⟩ := hCC 0 1 p zero_lt_one hp
  have hcont : ContinuousAt q.ξ 0 := (hq 0 (mem_univ 0)).2.2.2.1.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont 1 zero_lt_one
  let B : ℝ := |q.ξ 0| + 2
  have hB_pos : 0 < B := by positivity
  let t : ℝ := min (min (δ / 2) (1 / 2)) (1 / B)
  have ht_pos : 0 < t := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  have ht_lt_δ : t < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have ht_lt_one : t < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have ht_le_invB : t ≤ 1 / B := min_le_right _ _
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt_one⟩
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_δ
  have hq_near := hδ hdist
  rw [Real.dist_eq] at hq_near
  have hq_upper : |q.ξ t| < |q.ξ 0| + 1 := by
    have htri : |q.ξ t| - |q.ξ 0| ≤ |q.ξ t - q.ξ 0| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hq_eq : q.ξ t = -1 / (1 - Real.cos t) := (hEqξ ht_mem).symm
  have hcos_le : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    rw [one_sub_cos_eq_two_sin_sq]
    have hsin_le : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    nlinarith
  have hpos_den : 0 < 1 - Real.cos t := one_sub_cos_pos_of_Ioo ht_mem
  have hq_lower : 2 / t ^ 2 ≤ |q.ξ t| := by
    rw [hq_eq, abs_div, abs_neg, abs_one, abs_of_pos hpos_den]
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    have hinv : (t ^ 2 / 2)⁻¹ ≤ (1 - Real.cos t)⁻¹ := inv_anti₀ hpos_den hcos_le
    calc 2 / t ^ 2 = (t ^ 2 / 2)⁻¹ := by field_simp
      _ ≤ (1 - Real.cos t)⁻¹ := hinv
      _ = 1 / (1 - Real.cos t) := by rw [one_div]
  have hB_le : B ≤ 2 / t ^ 2 := by
    have hBt : B * t ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht_le_invB (le_of_lt hB_pos)
      rwa [mul_one_div_cancel (ne_of_gt hB_pos)] at this
    have ht2_le : t ^ 2 ≤ t := by nlinarith
    have hBt2 : B * t ^ 2 ≤ 2 := by nlinarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < t ^ 2)]
    exact hBt2
  linarith

/-! ### Part 2: `QuantumComplete` via convexity of `n ‖u_n‖` and Green's boundary identity -/

private lemma fourier_zero_eq_zero {ε y : ℝ} (hε : ε = 1 ∨ ε = -1) {u : ℤ → ℂ} {m : ℤ}
    (h0 : OMA.S_arxiv_2004_06937.FourierEquation ε y u m 0) : u 0 = 0 := by
  unfold OMA.S_arxiv_2004_06937.FourierEquation at h0
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, add_zero, zero_sub, zero_div] at h0
  have hne : -((ε : ℂ) * I) ≠ 0 := by
    rcases hε with rfl | rfl <;> simp [I_ne_zero]
  exact (mul_eq_zero.mp h0).resolve_left hne

private lemma fourier_pos_zero {ε y : ℝ} (hε : ε = 1 ∨ ε = -1) (hy : 1 < 2 - Real.cos y)
    {u : ℤ → ℂ} {m : ℤ}
    (hsum : Summable (fun n : ℕ => ‖u (n : ℤ)‖ ^ 2))
    (hFE : ∀ n : ℤ, OMA.S_arxiv_2004_06937.FourierEquation ε y u m n) :
    ∀ k : ℕ, u ((k + 1 : ℕ) : ℤ) = 0 := by
  let α : ℝ := 2 - Real.cos y
  have hα : 1 < α := hy
  let δ : ℝ := (α - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let r : ℕ → ℝ := fun n => (n : ℝ) * ‖u (n : ℤ)‖
  have hr_nonneg : ∀ n, 0 ≤ r n := fun n => mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)
  -- Step A: Convexity of `r n` for `n ≥ N₀`
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|(m : ℝ)| / δ)
  have hconv : ∀ k : ℕ, N₀ ≤ k →
      2 * (1 + δ) * r (k + 1) ≤ r k + r (k + 2) := by
    intro k hk
    have hfe := hFE ((k + 1 : ℕ) : ℤ)
    unfold OMA.S_arxiv_2004_06937.FourierEquation at hfe
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk1C_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hk1_pos
    let aR : ℝ := α + (m : ℝ) / ((k + 1 : ℕ) : ℝ)
    let bR : ℝ := ε / ((k + 1 : ℕ) : ℝ) ^ 2
    have hstep : ((k : ℂ) * u (k : ℤ)) + (((k + 2 : ℕ) : ℂ) * u ((k + 2 : ℕ) : ℤ)) =
        2 * ((aR : ℂ) - (bR : ℂ) * I) * (((k + 1 : ℕ) : ℂ) * u ((k + 1 : ℕ) : ℤ)) := by
      have hsub1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
      have hadd1 : (((k + 1 : ℕ) : ℤ) + 1) = ((k + 2 : ℕ) : ℤ) := by omega
      rw [hsub1, hadd1] at hfe
      have hc1 : (((k + 1 : ℕ) : ℤ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [hc1] at hfe
      have hcast_k : ((k + 1 : ℕ) : ℂ) - 1 = (k : ℂ) := by push_cast; ring
      have hcast_k2 : ((k + 1 : ℕ) : ℂ) + 1 = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast_k, hcast_k2] at hfe
      apply mul_left_cancel₀ hk1C_ne
      calc ((k + 1 : ℕ) : ℂ) * ((k : ℂ) * u (k : ℤ) + ((k + 2 : ℕ) : ℂ) * u ((k + 2 : ℕ) : ℤ))
          = 2 * (((k + 1 : ℕ) : ℂ) * (k : ℂ) / 2 * u (k : ℤ) +
              ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) / 2 * u ((k + 2 : ℕ) : ℤ)) := by ring
        _ = 2 * (((α : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ) * (m : ℂ) -
              (ε : ℂ) * I) * u ((k + 1 : ℕ) : ℤ)) := by rw [← hfe]
        _ = ((k + 1 : ℕ) : ℂ) *
              (2 * ((aR : ℂ) - (bR : ℂ) * I) * (((k + 1 : ℕ) : ℂ) * u ((k + 1 : ℕ) : ℤ))) := by
            dsimp only [aR, bR]
            push_cast
            field_simp [hk1C_ne]
    have hcoeff_ge : 1 + δ ≤ aR := by
      have hk_gt : |(m : ℝ)| / δ < ((k + 1 : ℕ) : ℝ) := by
        have hkN : (N₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have : (N₀ : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact hN₀.trans this
      have hm_le : |(m : ℝ)| / ((k + 1 : ℕ) : ℝ) < δ := by
        rw [div_lt_iff₀ hk1_pos]
        rw [div_lt_iff₀ hδ] at hk_gt
        linarith
      have hneg : -|(m : ℝ)| ≤ (m : ℝ) := neg_abs_le _
      have hdiv : -(|(m : ℝ)| / ((k + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hneg (le_of_lt hk1_pos)
      dsimp only [aR, δ] at hm_le ⊢
      linarith
    have hnorm_coeff : 1 + δ ≤ ‖(aR : ℂ) - (bR : ℂ) * I‖ := by
      have hre : ((aR : ℂ) - (bR : ℂ) * I).re = aR := by simp
      calc 1 + δ ≤ aR := hcoeff_ge
        _ ≤ |((aR : ℂ) - (bR : ℂ) * I).re| := by rw [hre]; exact le_abs_self _
        _ ≤ _ := Complex.abs_re_le_norm _
    have htri := norm_add_le ((k : ℂ) * u (k : ℤ)) (((k + 2 : ℕ) : ℂ) * u ((k + 2 : ℕ) : ℤ))
    rw [hstep, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast] at htri
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm2] at htri
    have hmul : 2 * (1 + δ) * r (k + 1) ≤
        2 * ‖(aR : ℂ) - (bR : ℂ) * I‖ * (((k + 1 : ℕ) : ℝ) * ‖u ((k + 1 : ℕ) : ℤ)‖) := by
      have h1 : 2 * (1 + δ) ≤ 2 * ‖(aR : ℂ) - (bR : ℂ) * I‖ := by linarith
      exact mul_le_mul_of_nonneg_right h1 (hr_nonneg (k + 1))
    exact hmul.trans htri
  -- Step B: `r` must be nonincreasing on `[N₀, ∞)` (otherwise linear growth contradicts `ℓ²`)
  have hdec : ∀ k : ℕ, N₀ ≤ k → r (k + 1) ≤ r k := by
    intro k₀ hk₀
    by_contra hlt
    push Not at hlt
    let c : ℝ := r (k₀ + 1) - r k₀
    have hc : 0 < c := sub_pos.mpr hlt
    have hstep_ge : ∀ t : ℕ, c ≤ r (k₀ + t + 1) - r (k₀ + t) := by
      intro t
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        have hcv := hconv (k₀ + t) (by omega)
        have hpos : 0 ≤ 2 * δ * r (k₀ + t + 1) := by
          have := hr_nonneg (k₀ + t + 1)
          positivity
        have h1 : r (k₀ + t + 1) - r (k₀ + t) ≤ r (k₀ + t + 2) - r (k₀ + t + 1) := by linarith
        exact ih.trans h1
    have hlin : ∀ t : ℕ, (t : ℝ) * c ≤ r (k₀ + t) := by
      intro t
      induction t with
      | zero => simpa using hr_nonneg k₀
      | succ t ih =>
        have hs := hstep_ge t
        rw [show k₀ + (t + 1) = k₀ + t + 1 by omega]
        push_cast
        linarith
    have htend : Tendsto (fun n : ℕ => ‖u (n : ℤ)‖ ^ 2) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M, hM⟩ := htend ((c / 2) ^ 2) (by positivity)
    let t : ℕ := max (max k₀ M) 1
    have ht_ge_k0 : k₀ ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have ht_ge_M : M ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hsmall := hM (k₀ + t) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hsmall
    have hlb := hlin t
    have hden_le : ((k₀ + t : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
      push_cast
      have : (k₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht_ge_k0
      linarith
    have hbig : c / 2 ≤ ‖u ((k₀ + t : ℕ) : ℤ)‖ := by
      have hkt_pos : (0 : ℝ) < ((k₀ + t : ℕ) : ℝ) := by positivity
      have h1 : (t : ℝ) * c ≤ (2 * (t : ℝ)) * ‖u ((k₀ + t : ℕ) : ℤ)‖ := by
        calc (t : ℝ) * c ≤ ((k₀ + t : ℕ) : ℝ) * ‖u ((k₀ + t : ℕ) : ℤ)‖ := hlb
          _ ≤ (2 * (t : ℝ)) * ‖u ((k₀ + t : ℕ) : ℤ)‖ :=
            mul_le_mul_of_nonneg_right hden_le (norm_nonneg _)
      have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      nlinarith
    have hbig_sq : (c / 2) ^ 2 ≤ ‖u ((k₀ + t : ℕ) : ℤ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbig 2
    linarith
  -- Step C: `r n → 0` via telescoping sum of `2 δ r (k + 1)`
  have hr_anti : ∀ j₁ j₂ : ℕ, N₀ ≤ j₁ → j₁ ≤ j₂ → r j₂ ≤ r j₁ := by
    intro j₁ j₂ h1 h12
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le h12
    induction m' with
    | zero => simp
    | succ m' ih =>
      exact (hdec (j₁ + m') (by omega)).trans (ih (by omega))
  have hr_bound : ∀ M : ℕ, 0 < M → r (N₀ + M) ≤ (r N₀ - r (N₀ + 1)) / (2 * δ * (M : ℝ)) := by
    intro M hM
    have hsum_le : ∑ j ∈ Finset.range M, 2 * δ * r (N₀ + j + 1) ≤
        (r (N₀ + M + 1) - r (N₀ + M)) - (r (N₀ + 1) - r N₀) := by
      have hterm : ∀ j ∈ Finset.range M,
          2 * δ * r (N₀ + j + 1) ≤
            (r (N₀ + (j + 1) + 1) - r (N₀ + (j + 1))) - (r (N₀ + j + 1) - r (N₀ + j)) := by
        intro j _
        have hcv := hconv (N₀ + j) (by omega)
        have hidx1 : N₀ + (j + 1) = N₀ + j + 1 := by omega
        have hidx2 : N₀ + j + 1 + 1 = N₀ + j + 2 := by omega
        rw [hidx1, hidx2]
        linarith
      calc ∑ j ∈ Finset.range M, 2 * δ * r (N₀ + j + 1)
          ≤ ∑ j ∈ Finset.range M,
              ((r (N₀ + (j + 1) + 1) - r (N₀ + (j + 1))) - (r (N₀ + j + 1) - r (N₀ + j))) :=
            Finset.sum_le_sum hterm
        _ = (r (N₀ + M + 1) - r (N₀ + M)) - (r (N₀ + 1) - r N₀) := by
            simpa using Finset.sum_range_sub (fun j => r (N₀ + j + 1) - r (N₀ + j)) M
    have htail : r (N₀ + M + 1) - r (N₀ + M) ≤ 0 :=
      sub_nonpos.mpr (hdec (N₀ + M) (by omega))
    have hlow : (M : ℝ) * (2 * δ * r (N₀ + M)) ≤ ∑ j ∈ Finset.range M, 2 * δ * r (N₀ + j + 1) := by
      calc (M : ℝ) * (2 * δ * r (N₀ + M))
          = ∑ _j ∈ Finset.range M, (2 * δ * r (N₀ + M)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range M, 2 * δ * r (N₀ + j + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjlt : j < M := Finset.mem_range.mp hj
            exact mul_le_mul_of_nonneg_left (hr_anti (N₀ + j + 1) (N₀ + M) (by omega) (by omega))
              (by positivity)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ * (M : ℝ))]
    linarith
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let C : ℝ := max (r N₀ - r (N₀ + 1)) 0
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (C / (2 * δ * η))
    refine ⟨N₀ + M₀ + 1, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nonneg n)]
    let M : ℕ := n - N₀
    have hM_pos : 0 < M := by omega
    have hM_gt : C / (2 * δ * η) < (M : ℝ) := by
      have : (M₀ : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (by omega)
      exact hM₀.trans this
    have hn_eq : N₀ + M = n := by omega
    have hb := hr_bound M hM_pos
    rw [hn_eq] at hb
    have hden_pos : 0 < 2 * δ * (M : ℝ) := by positivity
    have hlt : C / (2 * δ * (M : ℝ)) < η := by
      rw [div_lt_iff₀ hden_pos]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ * η)] at hM_gt
      nlinarith
    exact lt_of_le_of_lt (hb.trans (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hden_pos))) hlt
  -- Step D: Imaginary part telescoping Green identity for `k = 1, ..., N`
  let B : ℕ → ℝ := fun k =>
    ((k : ℝ) * ((k : ℝ) + 1) / 2) * (star (u (k : ℤ)) * u ((k + 1 : ℕ) : ℤ)).im
  have hB0 : B 0 = 0 := by simp [B]
  have him_step : ∀ k : ℕ, -ε * ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 = B (k + 1) - B k := by
    intro k
    have hfe := hFE ((k + 1 : ℕ) : ℤ)
    unfold OMA.S_arxiv_2004_06937.FourierEquation at hfe
    have hmul := congrArg (fun z : ℂ => star (u ((k + 1 : ℕ) : ℤ)) * z) hfe
    have him := congrArg Complex.im hmul
    have hsub1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
    have hadd1 : (((k + 1 : ℕ) : ℤ) + 1) = ((k + 2 : ℕ) : ℤ) := by omega
    rw [hsub1, hadd1] at him
    have hLHS : (star (u ((k + 1 : ℕ) : ℤ)) *
        ((((2 - Real.cos y : ℝ) : ℂ) * (((k + 1 : ℕ) : ℤ) : ℂ) ^ 2 +
          (((k + 1 : ℕ) : ℤ) : ℂ) * (m : ℂ) - (ε : ℂ) * I) * u ((k + 1 : ℕ) : ℤ))).im =
        -ε * ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 := by
      let A : ℝ := (2 - Real.cos y) * ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) * (m : ℝ)
      let R : ℝ := ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2
      have hre_part : (((2 - Real.cos y : ℝ) : ℂ) * (((k + 1 : ℕ) : ℤ) : ℂ) ^ 2 +
          (((k + 1 : ℕ) : ℤ) : ℂ) * (m : ℂ) - (ε : ℂ) * I) = (A : ℂ) - (ε : ℂ) * I := by
        dsimp only [A]
        push_cast
        ring
      have hns : star (u ((k + 1 : ℕ) : ℤ)) * u ((k + 1 : ℕ) : ℤ) = (R : ℂ) := by
        dsimp only [R]
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have hprod : star (u ((k + 1 : ℕ) : ℤ)) *
          ((((2 - Real.cos y : ℝ) : ℂ) * (((k + 1 : ℕ) : ℤ) : ℂ) ^ 2 +
            (((k + 1 : ℕ) : ℤ) : ℂ) * (m : ℂ) - (ε : ℂ) * I) * u ((k + 1 : ℕ) : ℤ)) =
          ((A : ℂ) - (ε : ℂ) * I) * (R : ℂ) := by
        rw [hre_part]
        calc star (u ((k + 1 : ℕ) : ℤ)) * (((A : ℂ) - (ε : ℂ) * I) * u ((k + 1 : ℕ) : ℤ))
            = ((A : ℂ) - (ε : ℂ) * I) * (star (u ((k + 1 : ℕ) : ℤ)) * u ((k + 1 : ℕ) : ℤ)) := by ring
          _ = ((A : ℂ) - (ε : ℂ) * I) * (R : ℂ) := by rw [hns]
      rw [hprod]
      simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_sub]
      dsimp only [R]
      ring
    have hRHS : (star (u ((k + 1 : ℕ) : ℤ)) *
        ((((k + 1 : ℕ) : ℤ) : ℂ) * ((((k + 1 : ℕ) : ℤ) : ℂ) - 1) / 2 * u (k : ℤ) +
         (((k + 1 : ℕ) : ℤ) : ℂ) * ((((k + 1 : ℕ) : ℤ) : ℂ) + 1) / 2 * u ((k + 2 : ℕ) : ℤ))).im =
        B (k + 1) - B k := by
      have hc1 : (((k + 1 : ℕ) : ℤ) : ℂ) * ((((k + 1 : ℕ) : ℤ) : ℂ) - 1) / 2 =
          ((((k : ℝ) * ((k : ℝ) + 1) / 2) : ℝ) : ℂ) := by push_cast; ring
      have hc2 : (((k + 1 : ℕ) : ℤ) : ℂ) * ((((k + 1 : ℕ) : ℤ) : ℂ) + 1) / 2 =
          (((((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hc1, hc2, mul_add]
      have hcomm1 : star (u ((k + 1 : ℕ) : ℤ)) *
          (((((k : ℝ) * ((k : ℝ) + 1) / 2) : ℝ) : ℂ) * u (k : ℤ)) =
          ((((k : ℝ) * ((k : ℝ) + 1) / 2) : ℝ) : ℂ) *
            (star (u ((k + 1 : ℕ) : ℤ)) * u (k : ℤ)) := by ring
      have hcomm2 : star (u ((k + 1 : ℕ) : ℤ)) *
          ((((((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) *
            u ((k + 2 : ℕ) : ℤ)) =
          (((((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) *
            (star (u ((k + 1 : ℕ) : ℤ)) * u ((k + 2 : ℕ) : ℤ)) := by ring
      rw [hcomm1, hcomm2, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      have him_flip : (star (u ((k + 1 : ℕ) : ℤ)) * u (k : ℤ)).im =
          -(star (u (k : ℤ)) * u ((k + 1 : ℕ) : ℤ)).im := by
        have hconj : star (star (u (k : ℤ)) * u ((k + 1 : ℕ) : ℤ)) =
            star (u ((k + 1 : ℕ) : ℤ)) * u (k : ℤ) := by
          simp [mul_comm]
        rw [← hconj, Complex.star_def, Complex.conj_im]
      rw [him_flip]
      dsimp only [B]
      ring
    rw [hLHS, hRHS] at him
    exact him
  have hgreen : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 ≤
      (1 / 2 : ℝ) * r N * r (N + 1) := by
    intro N
    have hsum_eq : -ε * ∑ k ∈ Finset.range N, ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 = B N := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range N, -ε * ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2
          = ∑ k ∈ Finset.range N, (B (k + 1) - B k) := Finset.sum_congr rfl fun k _ => him_step k
        _ = B N - B 0 := Finset.sum_range_sub B N
        _ = B N := by rw [hB0, sub_zero]
    have habs_eps : |-ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm_B : |B N| ≤ (1 / 2 : ℝ) * r N * r (N + 1) := by
      dsimp only [B, r]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) / 2)]
      have him_le : |(star (u (N : ℤ)) * u ((N + 1 : ℕ) : ℤ)).im| ≤
          ‖u (N : ℤ)‖ * ‖u ((N + 1 : ℕ) : ℤ)‖ := by
        calc |(star (u (N : ℤ)) * u ((N + 1 : ℕ) : ℤ)).im|
            ≤ ‖star (u (N : ℤ)) * u ((N + 1 : ℕ) : ℤ)‖ := Complex.abs_im_le_norm _
          _ = ‖u (N : ℤ)‖ * ‖u ((N + 1 : ℕ) : ℤ)‖ := by rw [norm_mul, norm_star]
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      nlinarith [mul_le_mul_of_nonneg_left him_le (by positivity : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) / 2)]
    calc ∑ k ∈ Finset.range N, ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2
        = |-ε * ∑ k ∈ Finset.range N, ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2| := by
          rw [abs_mul, habs_eps, one_mul, abs_of_nonneg hsum_nonneg]
      _ = |B N| := by rw [hsum_eq]
      _ ≤ (1 / 2 : ℝ) * r N * r (N + 1) := hnorm_B
  -- Conclude `u (k + 1) = 0` for every `k : ℕ`
  intro k
  have hprod_tendsto : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * r N * r (N + 1)) atTop (𝓝 0) := by
    have hr1 : Tendsto (fun N : ℕ => r (N + 1)) atTop (𝓝 0) :=
      hr_tendsto.comp (tendsto_add_atTop_nat 1)
    have h0 := (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul hr_tendsto).mul hr1
    simpa using h0
  have hle_zero : ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hprod_tendsto ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with N hN
    have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hsingle : ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 ≤
        ∑ j ∈ Finset.range N, ‖u ((j + 1 : ℕ) : ℤ)‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : ℕ => ‖u ((j + 1 : ℕ) : ℤ)‖ ^ 2)
        (fun j _ => sq_nonneg _) hmem
    exact hsingle.trans (hgreen N)
  have hsq0 : ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 = 0 := le_antisymm hle_zero (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma fourier_all_zero {ε y : ℝ} (hε : ε = 1 ∨ ε = -1) (hy : 1 < 2 - Real.cos y)
    {u : ℤ → ℂ} {m : ℤ}
    (hsum : Summable (fun n : ℤ => ‖u n‖ ^ 2))
    (hFE : ∀ n : ℤ, OMA.S_arxiv_2004_06937.FourierEquation ε y u m n) :
    ∀ n : ℤ, u n = 0 := by
  have hpos : ∀ k : ℕ, u ((k + 1 : ℕ) : ℤ) = 0 := by
    refine fourier_pos_zero hε hy ?_ hFE
    exact hsum.comp_injective Nat.cast_injective
  have hneg : ∀ k : ℕ, u (-((k + 1 : ℕ) : ℤ)) = 0 := by
    let u' : ℤ → ℂ := fun n => u (-n)
    have hsum' : Summable (fun n : ℕ => ‖u' (n : ℤ)‖ ^ 2) :=
      hsum.comp_injective (fun a b h => by omega)
    have hFE' : ∀ n : ℤ, OMA.S_arxiv_2004_06937.FourierEquation ε y u' (-m) n := by
      intro n
      have h := hFE (-n)
      unfold OMA.S_arxiv_2004_06937.FourierEquation at h ⊢
      have h1 : -n - 1 = -(n + 1) := by ring
      have h2 : -n + 1 = -(n - 1) := by ring
      rw [h1, h2] at h
      dsimp only [u']
      push_cast at h ⊢
      linear_combination h
    exact fourier_pos_zero hε hy hsum' hFE'
  intro n
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact fourier_zero_eq_zero hε (hFE 0)
    | succ k => exact hpos k
  | negSucc k =>
    exact hneg k

private lemma quantumComplete : OMA.S_arxiv_2004_06937.QuantumComplete := by
  intro ε u hε hSq hFE
  have hy_mem : ∀ᵐ y ∂OMA.S_arxiv_2004_06937.transverseMeasure, y ∈ Ioo 0 (2 * Real.pi) :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hy_mem, hSq.2.1, hFE] with y hy hsum hfe
  have hcos_lt : Real.cos y < 1 := by
    have hsin : Real.sin (y / 2) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2]))
    have hpos : 0 < 1 - Real.cos y := by
      rw [one_sub_cos_eq_two_sin_sq]
      positivity
    linarith
  have hy_gt : 1 < 2 - Real.cos y := by linarith
  funext m
  funext n
  have hsum_m : Summable (fun k : ℤ => ‖u y m k‖ ^ 2) :=
    hsum.comp_injective (i := fun k : ℤ => (m, k)) (fun a b h => (Prod.mk.inj h).2)
  exact fourier_all_zero hε hy_gt hsum_m (hfe m) n

end OMA_arxiv_2004_06937

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_06937.main) := fun h =>
  OMA_arxiv_2004_06937.not_classicalComplete (h.mp OMA_arxiv_2004_06937.quantumComplete)
