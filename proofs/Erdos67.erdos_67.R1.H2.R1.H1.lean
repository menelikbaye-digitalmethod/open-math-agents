import OMAReductions.R_Erdos67_erdos_67_R1_H2_R1
-- Adapted from proofs/Erdos67.erdos_67.R1.H2.lean (Vinogradov-Korobov Dirichlet L-function upper bound and pretentious lower bound).

/-! Proof of `OMA.R_Erdos67_erdos_67_R1.H2` (Tao 2016, Section 4). -/

namespace E67H2
open Finset (Icc Ico Ioc mem_Icc mem_Ico mem_Ioc mem_range mem_filter sum_le_sum sum_congr sum_nonneg sum_add_distrib sum_sub_distrib sum_const mul_sum sum_mul sum_filter sum_union card_le_card sum_eq_zero sum_comm sum_insert mem_insert mem_union sum_map sum_div prod_congr prod_le_prod disjoint_left sum_le_sum_of_subset_of_nonneg sum_mul_sq_le_sq_mul_sq single_le_sum Icc_eq_empty sum_empty sum_image sum_nbij sum_attach mem_attach card_le_univ mem_univ add_sum_erase ne_of_mem_erase filter_subset sum_eq_single prod_eq_one sum_filter_add_sum_filter_not card_le_one image_subset_iff)

section
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
noncomputable def eUnit (u : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
lemma norm_eUnit (u : ℝ) : ‖eUnit u‖ = 1 := by
  unfold eUnit
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]
lemma eUnit_add (u v : ℝ) : eUnit (u + v) = eUnit u * eUnit v := by
  unfold eUnit
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma eUnit_sub (u v : ℝ) : eUnit (u - v) = eUnit u * star (eUnit v) := by
  unfold eUnit
  have hstar : star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat, mul_comm, mul_left_comm]
  rw [hstar, ← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma eUnit_int_mul (m : ℤ) : eUnit (m : ℝ) = 1 := by
  unfold eUnit
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m
lemma eUnit_neg (u : ℝ) : eUnit (-u) = star (eUnit u) := by
  have h := eUnit_sub 0 u
  simp only [zero_sub] at h
  have h0 : eUnit 0 = 1 := by unfold eUnit; simp
  rw [h0, one_mul] at h
  exact h
lemma sin_pi_ge_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have hpi : 0 ≤ Real.pi * u := by positivity
  have hpi2 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hpi hpi2
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have heq : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [hpi_ne]
  linarith
lemma sin_pi_ge_two_min {u θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hu1 : θ ≤ u) (hu2 : u ≤ 1 - θ) :
    2 * θ ≤ Real.sin (Real.pi * u) := by
  by_cases hhalf : u ≤ 1 / 2
  · have h1 : Real.sin (Real.pi * θ) ≤ Real.sin (Real.pi * u) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    exact (sin_pi_ge_two_mul hθ0.le hθ1).trans h1
  · push Not at hhalf
    have h1u : 1 - u ≤ 1 / 2 := by linarith
    have h1u_ge : θ ≤ 1 - u := by linarith
    have hsym : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
      have : Real.pi * u = Real.pi - Real.pi * (1 - u) := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsym]
    have h1 : Real.sin (Real.pi * θ) ≤ Real.sin (Real.pi * (1 - u)) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    exact (sin_pi_ge_two_mul hθ0.le hθ1).trans h1
lemma eUnit_sub_one_ne_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : eUnit u - 1 ≠ 0 := by
  intro h
  have h1 : eUnit u = 1 := sub_eq_zero.mp h
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  unfold eUnit at h1
  rw [hexp, Complex.exp_mul_I] at h1
  have hre : Real.cos (2 * Real.pi * u) = 1 := by
    have h1' : Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [Complex.exp_mul_I] using h1
    have hre1 := congrArg Complex.re h1'
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre1
    exact hre1
  have hsin_half : Real.sin (Real.pi * u) = 0 := by
    have hcos := Real.cos_two_mul (Real.pi * u)
    have h2 : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
    rw [h2, hcos] at hre
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * u)
    nlinarith
  have hpos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith
lemma inv_eUnit_sub_one_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (eUnit u - 1)⁻¹ = -(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ) := by
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  refine inv_eq_of_mul_eq_one_right ?_
  have heu : eUnit u = (Real.cos (2 * Real.pi * u) : ℂ) + (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I := by
    unfold eUnit
    have h : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I]
    simp
  rw [heu]
  have h2u : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
  rw [h2u, Real.cos_two_mul, Real.sin_two_mul]
  set c : ℝ := Real.cos (Real.pi * u)
  set s : ℝ := Real.sin (Real.pi * u)
  have hsq : c ^ 2 + s ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
  have hsqC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  have hsne : (s : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
  have h1 : (((2 * c ^ 2 - 1 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I - 1) =
      2 * (s : ℂ) * (-(s : ℂ) + (c : ℂ) * Complex.I) := by
    push_cast; linear_combination 2 * hsqC
  have h2 : (-(1 / 2 : ℂ) - Complex.I * ((c / (2 * s) : ℝ) : ℂ)) =
      (-(s : ℂ) - (c : ℂ) * Complex.I) / (2 * (s : ℂ)) := by
    push_cast; field_simp [hsne]
  have hcancel : 2 * (s : ℂ) * (-(s : ℂ) + (c : ℂ) * Complex.I) *
      ((-(s : ℂ) - (c : ℂ) * Complex.I) / (2 * (s : ℂ))) =
      (-(s : ℂ) + (c : ℂ) * Complex.I) * (-(s : ℂ) - (c : ℂ) * Complex.I) := by
    field_simp [hsne]
  rw [h1, h2, hcancel]
  linear_combination -(c : ℂ) ^ 2 * Complex.I_sq + hsqC
lemma norm_inv_eUnit_sub_one_le {u θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hu1 : θ ≤ u) (hu2 : u ≤ 1 - θ) :
    ‖(eUnit u - 1)⁻¹‖ ≤ 1 / (4 * θ) := by
  have hu0 : 0 < u := lt_of_lt_of_le hθ0 hu1
  have hu1' : u < 1 := lt_of_le_of_lt hu2 (by linarith)
  have hsin_ge : 2 * θ ≤ Real.sin (Real.pi * u) := sin_pi_ge_two_min hθ0 hθ1 hu1 hu2
  have hsin_pos : 0 < Real.sin (Real.pi * u) := lt_of_lt_of_le (by linarith) hsin_ge
  rw [inv_eUnit_sub_one_eq hu0 hu1']
  have hnorm_sq :
      ‖-(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ)‖ ^ 2 =
      (1 / (2 * Real.sin (Real.pi * u))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, sub_self, Complex.sub_im, Complex.neg_im,
      Complex.div_ofNat_im, Complex.one_im, Complex.mul_im, one_mul, zero_add]
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * u)
    field_simp [hsin_pos.ne']
    nlinarith [hsq]
  have hnorm :
      ‖-(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ)‖ =
      1 / (2 * Real.sin (Real.pi * u)) := by
    have hnn1 : 0 ≤ ‖-(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ 1 / (2 * Real.sin (Real.pi * u)) := by positivity
    nlinarith [hnorm_sq]
  rw [hnorm]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma cot_anti_on_Ioo {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) :
    Real.cos (Real.pi * v) / Real.sin (Real.pi * v) ≤
      Real.cos (Real.pi * u) / Real.sin (Real.pi * u) := by
  have hsu : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsv : 0 < Real.sin (Real.pi * v) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsv hsu]
  have hsub : Real.sin (Real.pi * v - Real.pi * u) =
      Real.sin (Real.pi * v) * Real.cos (Real.pi * u) -
      Real.cos (Real.pi * v) * Real.sin (Real.pi * u) := Real.sin_sub _ _
  have hnn : 0 ≤ Real.sin (Real.pi * v - Real.pi * u) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  linarith
lemma kusmin_landau_seq {N : ℕ} {f : ℕ → ℝ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hmono : ∀ n, 1 ≤ n → n + 2 ≤ N → f (n + 1) - f n ≤ f (n + 2) - f (n + 1))
    (hbd : ∀ n, 1 ≤ n → n + 1 ≤ N → θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - θ) :
    ‖∑ n ∈ Icc 1 N, eUnit (f n)‖ ≤ 2 / θ := by
  by_cases hN : N ≤ 1
  · have hle : ‖∑ n ∈ Icc 1 N, eUnit (f n)‖ ≤ 1 := by
      calc ‖∑ n ∈ Icc 1 N, eUnit (f n)‖
          ≤ ∑ n ∈ Icc 1 N, ‖eUnit (f n)‖ := norm_sum_le _ _
        _ = (Icc 1 N).card := by simp [norm_eUnit]
        _ ≤ 1 := by
            have : (Icc 1 N).card ≤ 1 := by simp; omega
            exact_mod_cast this
    have h2 : (1 : ℝ) ≤ 2 / θ := by
      rw [le_div_iff₀ hθ0]; linarith
    linarith
  push Not at hN
  let u : ℕ → ℝ := fun n => f (n + 1) - f n
  let c : ℕ → ℂ := fun n => (eUnit (u n) - 1)⁻¹
  have hterm : ∀ n ∈ Icc 1 (N - 1),
      eUnit (f n) = c n * (eUnit (f (n + 1)) - eUnit (f n)) := by
    intro n hn
    rw [mem_Icc] at hn
    have hbu := hbd n hn.1 (by omega)
    have hne := eUnit_sub_one_ne_zero (lt_of_lt_of_le hθ0 hbu.1) (lt_of_le_of_lt hbu.2 (by linarith))
    have hdiff : eUnit (f (n + 1)) - eUnit (f n) = eUnit (f n) * (eUnit (u n) - 1) := by
      have hf : f (n + 1) = f n + u n := by dsimp [u]; ring
      rw [hf, eUnit_add]; ring
    rw [hdiff]
    dsimp [c]
    rw [mul_comm (eUnit (u n) - 1)⁻¹, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hsum_split : ∑ n ∈ Icc 1 N, eUnit (f n) =
      (∑ n ∈ Icc 1 (N - 1), eUnit (f n)) + eUnit (f N) := by
    have hN1 : 1 ≤ N := by omega
    have hIcc : Icc 1 N = insert N (Icc 1 (N - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp; omega), add_comm]
  have habel : ∑ n ∈ Icc 1 (N - 1), c n * (eUnit (f (n + 1)) - eUnit (f n)) =
      c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
        ∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1)) := by
    have hN2 : 2 ≤ N := hN
    clear hterm hsum_split hmono hbd hN
    induction N, hN2 using Nat.le_induction with
    | base =>
      simp; ring
    | succ m hm ih =>
      have h1 : Icc 1 m = insert m (Icc 1 (m - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc 1 (m - 1) = insert (m - 1) (Icc 1 (m - 2)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      simp only [Nat.add_sub_cancel]
      rw [h1, sum_insert (by simp; omega), ih]
      have hsub : m + 1 - 2 = m - 1 := by omega
      rw [hsub, h2, sum_insert (by simp; omega)]
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1]
      ring
  have hsum_eq : ∑ n ∈ Icc 1 (N - 1), eUnit (f n) =
      c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
        ∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1)) := by
    rw [sum_congr rfl hterm, habel]
  let cotF : ℕ → ℝ := fun n => Real.cos (Real.pi * u n) / (2 * Real.sin (Real.pi * u n))
  have hdiff_norm : ∀ n ∈ Icc 1 (N - 2),
      ‖(c n - c (n + 1)) * eUnit (f (n + 1))‖ = cotF n - cotF (n + 1) := by
    intro n hn
    rw [mem_Icc] at hn
    have h1 := hbd n hn.1 (by omega)
    have h2 := hbd (n + 1) (by omega) (by omega)
    have hm := hmono n hn.1 (by omega)
    have hc1 := inv_eUnit_sub_one_eq (lt_of_lt_of_le hθ0 h1.1) (lt_of_le_of_lt h1.2 (by linarith))
    have hc2 := inv_eUnit_sub_one_eq (lt_of_lt_of_le hθ0 h2.1) (lt_of_le_of_lt h2.2 (by linarith))
    rw [norm_mul, norm_eUnit, mul_one]
    dsimp [c]
    rw [hc1, hc2]
    have hsubc :
        (-(1 / 2 : ℂ) - Complex.I * (cotF n : ℂ)) -
        (-(1 / 2 : ℂ) - Complex.I * (cotF (n + 1) : ℂ)) =
        Complex.I * (((cotF (n + 1) - cotF n : ℝ) : ℂ)) := by
      push_cast; ring
    dsimp [cotF] at hsubc ⊢
    rw [hsubc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcot : cotF (n + 1) ≤ cotF n := by
      dsimp [cotF]
      have hle := cot_anti_on_Ioo (lt_of_lt_of_le hθ0 h1.1) hm (lt_of_le_of_lt h2.2 (by linarith))
      have he1 : Real.cos (Real.pi * u (n + 1)) / (2 * Real.sin (Real.pi * u (n + 1))) =
          (Real.cos (Real.pi * u (n + 1)) / Real.sin (Real.pi * u (n + 1))) / 2 := by ring
      have he2 : Real.cos (Real.pi * u n) / (2 * Real.sin (Real.pi * u n)) =
          (Real.cos (Real.pi * u n) / Real.sin (Real.pi * u n)) / 2 := by ring
      rw [he1, he2]; linarith
    rw [abs_of_nonpos (by linarith)]
    ring
  have htele : ∑ n ∈ Icc 1 (N - 2), (cotF n - cotF (n + 1)) = cotF 1 - cotF (N - 1) := by
    by_cases hN2 : N = 2
    · subst hN2; simp
    · have hN3 : 3 ≤ N := by omega
      clear hterm hsum_split habel hsum_eq hdiff_norm hmono hbd hN hN2
      induction N, hN3 using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have h1 : Icc 1 (m + 1 - 2) = insert (m - 1) (Icc 1 (m - 2)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [h1, sum_insert (by simp; omega), ih]
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : m + 1 - 1 = m := by omega
        rw [hm1, hm2]
        ring
  have hcot_bd : ∀ n, 1 ≤ n → n + 1 ≤ N → |cotF n| ≤ 1 / (4 * θ) := by
    intro n hn1 hn2
    have hbu := hbd n hn1 hn2
    have hsin_ge := sin_pi_ge_two_min hθ0 hθ1 hbu.1 hbu.2
    have hsin_pos : 0 < Real.sin (Real.pi * u n) := lt_of_lt_of_le (by linarith) hsin_ge
    dsimp [cotF]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sin (Real.pi * u n))]
    calc |Real.cos (Real.pi * u n)| / (2 * Real.sin (Real.pi * u n))
        ≤ 1 / (2 * Real.sin (Real.pi * u n)) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
      _ ≤ 1 / (4 * θ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc_bd : ∀ n, 1 ≤ n → n + 1 ≤ N → ‖c n‖ ≤ 1 / (4 * θ) := by
    intro n hn1 hn2
    have hbu := hbd n hn1 hn2
    exact norm_inv_eUnit_sub_one_le hθ0 hθ1 hbu.1 hbu.2
  have htri : ‖∑ n ∈ Icc 1 N, eUnit (f n)‖ ≤
      ‖c (N - 1)‖ + ‖c 1‖ + (cotF 1 - cotF (N - 1)) + 1 := by
    rw [hsum_split, hsum_eq]
    calc ‖c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
            (∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1))) + eUnit (f N)‖
        ≤ ‖c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
            ∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1))‖ + ‖eUnit (f N)‖ :=
          norm_add_le _ _
      _ ≤ (‖c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1)‖ +
            ‖∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1))‖) + 1 := by
          rw [norm_eUnit]; gcongr; exact norm_add_le _ _
      _ ≤ (‖c (N - 1) * eUnit (f N)‖ + ‖c 1 * eUnit (f 1)‖) +
            (∑ n ∈ Icc 1 (N - 2), ‖(c n - c (n + 1)) * eUnit (f (n + 1))‖) + 1 := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = ‖c (N - 1)‖ + ‖c 1‖ + (cotF 1 - cotF (N - 1)) + 1 := by
          rw [norm_mul, norm_eUnit, mul_one, norm_mul, norm_eUnit, mul_one,
            sum_congr rfl hdiff_norm, htele]
  have h1 := hc_bd (N - 1) (by omega) (by omega)
  have h2 := hc_bd 1 (by omega) (by omega)
  have h3 := abs_le.mp (hcot_bd 1 (by omega) (by omega))
  have h4 := abs_le.mp (hcot_bd (N - 1) (by omega) (by omega))
  have hone : (1 : ℝ) ≤ 1 / (2 * θ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsum4 : 1 / (4 * θ) + 1 / (4 * θ) + (1 / (4 * θ) + 1 / (4 * θ)) + 1 / (2 * θ) ≤ 2 / θ := by
    have hθne : θ ≠ 0 := hθ0.ne'
    have heq : 1 / (4 * θ) + 1 / (4 * θ) + (1 / (4 * θ) + 1 / (4 * θ)) + 1 / (2 * θ) = 3 / (2 * θ) := by
      field_simp [hθne]; ring
    rw [heq]
    have : 3 / (2 * θ) ≤ 4 / (2 * θ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have heq2 : 4 / (2 * θ) = 2 / θ := by field_simp [hθne]; ring
    linarith
  linarith
lemma iteratedDeriv_two_eq {f : ℝ → ℝ} (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  simp [iteratedDeriv_succ]
lemma contDiffAt_iteratedDeriv {k m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) x := by
  induction k generalizing m with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : ContDiffAt ℝ (((m + 1 : ℕ) : WithTop ℕ∞)) (iteratedDeriv k f) x :=
      ih (hf.of_le (by norm_cast; omega))
    have h2 : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := iteratedDeriv_succ
    rw [h2]
    exact h1.derivWithin (by norm_cast)
lemma deriv_strictMono_of_deriv2_pos {f : ℝ → ℝ} {a b lam : ℝ} (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 f x)
    (h2 : ∀ x ∈ Set.Icc a b, lam ≤ iteratedDeriv 2 f x) :
    ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      lam * (y - x) ≤ deriv f y - deriv f x := by
  intro x y hx hy hxy
  by_cases heq : x = y
  · subst heq; simp
  have hlt : x < y := lt_of_le_of_ne hxy heq
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hdiff_d : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) z := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (deriv f) z := (hf z hz).derivWithin (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hcont1 : ContinuousOn (deriv f) (Set.Icc x y) :=
    fun z hz => (hdiff_d z (hsub hz)).continuousAt.continuousWithinAt
  have hd1 : DifferentiableOn ℝ (deriv f) (Set.Ioo x y) :=
    fun z hz => (hdiff_d z (hsub (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope (deriv f) hlt hcont1 hd1
  have hc_mem : c ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hc)
  have hge := h2 c hc_mem
  rw [iteratedDeriv_two_eq] at hge
  rw [hderiv_c, le_div_iff₀ (sub_pos.mpr hlt)] at hge
  exact hge
lemma deriv_sub_le_of_deriv2_le {f : ℝ → ℝ} {a b U : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 f x)
    (h2 : ∀ x ∈ Set.Icc a b, iteratedDeriv 2 f x ≤ U) :
    ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      deriv f y - deriv f x ≤ U * (y - x) := by
  intro x y hx hy hxy
  by_cases heq : x = y
  · subst heq; simp
  have hlt : x < y := lt_of_le_of_ne hxy heq
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hdiff_d : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) z := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (deriv f) z := (hf z hz).derivWithin (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hcont1 : ContinuousOn (deriv f) (Set.Icc x y) :=
    fun z hz => (hdiff_d z (hsub hz)).continuousAt.continuousWithinAt
  have hd1 : DifferentiableOn ℝ (deriv f) (Set.Ioo x y) :=
    fun z hz => (hdiff_d z (hsub (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope (deriv f) hlt hcont1 hd1
  have hc_mem : c ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hc)
  have hle := h2 c hc_mem
  rw [iteratedDeriv_two_eq] at hle
  rw [hderiv_c, div_le_iff₀ (sub_pos.mpr hlt)] at hle
  exact hle
lemma vdc_second_deriv {N : ℕ} (hN : 1 ≤ N) {a lam α : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hα : 1 ≤ α)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), ContDiffAt ℝ 2 f x)
    (h2 : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), lam ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ α * lam) :
    ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ≤
      45 * α * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
  let b : ℝ := a + (N : ℝ) + 1
  have hab : a < b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hinc := deriv_strictMono_of_deriv2_pos hlam0 hf (fun x hx => (h2 x hx).1)
  have hlip := deriv_sub_le_of_deriv2_le hf (fun x hx => (h2 x hx).2)
  have hmono_f' : ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → deriv f x ≤ deriv f y := by
    intro x y hx hy hxy
    have := hinc x y hx hy hxy
    have : 0 ≤ lam * (y - x) := mul_nonneg hlam0.le (sub_nonneg.mpr hxy)
    linarith
  have hcont_f : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdiff_f : DifferentiableOn ℝ f (Set.Ioo a b) :=
    fun x hx => ((hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt (by norm_num)).differentiableWithinAt
  have hmvt_diff : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      deriv f (a + (n : ℝ)) ≤ f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) ∧
      f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) ≤ deriv f (a + (n : ℝ) + 1) := by
    intro n hn1 hn2
    have hx : a + (n : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [b]; linarith [show (n : ℝ) ≤ N by exact_mod_cast hn2]⟩
    have hy : a + (n : ℝ) + 1 ∈ Set.Icc a b :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [b]; linarith [show (n : ℝ) ≤ N by exact_mod_cast hn2]⟩
    have hlt : a + (n : ℝ) < a + (n : ℝ) + 1 := by linarith
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f hlt
      (hcont_f.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (hdiff_f.mono (Set.Ioo_subset_Ioo hx.1 hy.2))
    have hc_mem : c ∈ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2 (Set.Ioo_subset_Icc_self hc)
    have hslope : (f (a + (n : ℝ) + 1) - f (a + (n : ℝ))) / ((a + (n : ℝ) + 1) - (a + (n : ℝ))) =
        f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) := by ring
    rw [hslope] at hce
    rw [← hce]
    exact ⟨hmono_f' _ _ hx hc_mem hc.1.le, hmono_f' _ _ hc_mem hy hc.2.le⟩
  have hdiff_mono : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ N →
      f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) ≤ f (a + ((n + 1 : ℕ) : ℝ) + 1) - f (a + ((n + 1 : ℕ) : ℝ)) := by
    intro n hn1 hn2
    have h1 := (hmvt_diff n hn1 (by omega)).2
    have h2' := (hmvt_diff (n + 1) (by omega) hn2).1
    have hcast : a + ((n + 1 : ℕ) : ℝ) = a + (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h2' ⊢
    linarith
  let θ : ℝ := min (1 / 4) (Real.sqrt lam)
  have hθ0 : 0 < θ := lt_min (by norm_num) (Real.sqrt_pos.mpr hlam0)
  have hθ1 : θ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hθ_le_sqrt : θ ≤ Real.sqrt lam := min_le_right _ _
  have hinv_θ : 1 / θ ≤ 4 + 1 / Real.sqrt lam := by
    dsimp [θ]
    by_cases h : Real.sqrt lam ≤ 1 / 4
    · rw [min_eq_right h]; linarith
    · push Not at h
      rw [min_eq_left h.le]
      have : 0 ≤ 1 / Real.sqrt lam := by positivity
      linarith
  let mmin : ℤ := ⌊deriv f a⌋
  let mmax : ℤ := ⌊deriv f b⌋
  have hmem_m : ∀ n ∈ Icc 1 N, ⌊deriv f (a + (n : ℝ))⌋ ∈ Icc mmin mmax := by
    intro n hn
    rw [mem_Icc] at hn ⊢
    have hx : a + (n : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [b]; linarith [show (n : ℝ) ≤ N by exact_mod_cast hn.2]⟩
    exact ⟨Int.floor_mono (hmono_f' _ _ ⟨le_rfl, hab.le⟩ hx hx.1),
           Int.floor_mono (hmono_f' _ _ hx ⟨hab.le, le_rfl⟩ hx.2)⟩
  have hpartition : ∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ))) =
      ∑ m ∈ Icc mmin mmax,
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
          eUnit (f (a + (n : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmem_m]
  have hfiber_bd : ∀ m ∈ Icc mmin mmax,
      ‖∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
          eUnit (f (a + (n : ℝ)))‖ ≤ 15 / Real.sqrt lam := by
    intro m _
    let Sm := (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m)
    let Am := Sm.filter (fun n : ℕ => deriv f (a + (n : ℝ)) < (m : ℝ) + θ)
    let Cm := Sm.filter (fun n : ℕ => (m : ℝ) + θ ≤ deriv f (a + (n : ℝ)) ∧
        (m : ℝ) + 1 - θ < deriv f (a + (n : ℝ) + 1))
    let Bm := Sm.filter (fun n : ℕ => (m : ℝ) + θ ≤ deriv f (a + (n : ℝ)) ∧
        deriv f (a + (n : ℝ) + 1) ≤ (m : ℝ) + 1 - θ)
    have hsplit : ∑ n ∈ Sm, eUnit (f (a + (n : ℝ))) =
        (∑ n ∈ Am, eUnit (f (a + (n : ℝ)))) +
        (∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))) +
        (∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))) := by
      have h1 : Sm = Am ∪ (Bm ∪ Cm) := by
        ext n
        simp only [Am, Bm, Cm, mem_union, mem_filter]
        constructor
        · intro hn
          by_cases hlt : deriv f (a + (n : ℝ)) < (m : ℝ) + θ
          · exact Or.inl ⟨hn, hlt⟩
          · push Not at hlt
            by_cases hle : deriv f (a + (n : ℝ) + 1) ≤ (m : ℝ) + 1 - θ
            · exact Or.inr (Or.inl ⟨hn, hlt, hle⟩)
            · push Not at hle
              exact Or.inr (Or.inr ⟨hn, hlt, hle⟩)
        · rintro (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
      have hd1 : Disjoint Am (Bm ∪ Cm) := by
        rw [disjoint_left]
        intro n hA hBC
        simp only [Am, Bm, Cm, mem_union, mem_filter] at hA hBC
        rcases hBC with ⟨_, hge, _⟩ | ⟨_, hge, _⟩ <;> linarith
      have hd2 : Disjoint Bm Cm := by
        rw [disjoint_left]
        intro n hB hC
        simp only [Bm, Cm, mem_filter] at hB hC
        linarith
      rw [h1, sum_union hd1, sum_union hd2, add_assoc]
    have hAm_card : (Am.card : ℝ) ≤ θ / lam + 1 := by
      by_cases hne : Am.Nonempty
      · let n1 := Am.min' hne
        let n2 := Am.max' hne
        have hn1 : n1 ∈ Am := Finset.min'_mem Am hne
        have hn2 : n2 ∈ Am := Finset.max'_mem Am hne
        have hn1S : n1 ∈ Sm := (mem_filter.mp hn1).1
        have hn2S : n2 ∈ Sm := (mem_filter.mp hn2).1
        have hn1_le : n1 ≤ n2 := Finset.min'_le Am n2 hn2
        have hn1_Icc : n1 ∈ Icc 1 N := (mem_filter.mp hn1S).1
        have hn2_Icc : n2 ∈ Icc 1 N := (mem_filter.mp hn2S).1
        have hx1 : a + (n1 : ℝ) ∈ Set.Icc a b :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) n1], by dsimp [b]; linarith [show (n1 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn1_Icc).2]⟩
        have hx2 : a + (n2 : ℝ) ∈ Set.Icc a b :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) n2], by dsimp [b]; linarith [show (n2 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn2_Icc).2]⟩
        have hgap := hinc _ _ hx1 hx2 (by linarith [show (n1 : ℝ) ≤ n2 by exact_mod_cast hn1_le])
        have hge_m : (m : ℝ) ≤ deriv f (a + (n1 : ℝ)) := by
          have := (mem_filter.mp hn1S).2
          rw [← this]; exact Int.floor_le _
        have hlt_m : deriv f (a + (n2 : ℝ)) < (m : ℝ) + θ := (mem_filter.mp hn2).2
        have hdiff_le : (n2 : ℝ) - (n1 : ℝ) ≤ θ / lam := by
          rw [le_div_iff₀ hlam0]
          have : a + (n2 : ℝ) - (a + (n1 : ℝ)) = (n2 : ℝ) - (n1 : ℝ) := by ring
          rw [this] at hgap
          linarith
        have hsub_Icc : Am ⊆ Icc n1 n2 := fun k hk =>
          mem_Icc.mpr ⟨Finset.min'_le Am k hk, Finset.le_max' Am k hk⟩
        have hcard_le : Am.card ≤ n2 - n1 + 1 := by
          calc Am.card ≤ (Icc n1 n2).card := card_le_card hsub_Icc
            _ = n2 + 1 - n1 := Nat.card_Icc n1 n2
            _ = n2 - n1 + 1 := by omega
        have hcard_R : (Am.card : ℝ) ≤ (n2 : ℝ) - (n1 : ℝ) + 1 := by
          have hcast : ((n2 - n1 + 1 : ℕ) : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hn1_le, Nat.cast_one]
          exact_mod_cast hcard_le |> fun h => (Nat.cast_le.mpr h).trans_eq hcast
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have hCm_card : (Cm.card : ℝ) ≤ θ / lam + 2 := by
      by_cases hne : Cm.Nonempty
      · let n1 := Cm.min' hne
        let n2 := Cm.max' hne
        by_cases hle1 : n2 ≤ n1 + 1
        · have hsub_Icc : Cm ⊆ Icc n1 n2 := fun k hk =>
            mem_Icc.mpr ⟨Finset.min'_le Cm k hk, Finset.le_max' Cm k hk⟩
          have hcard_le : Cm.card ≤ 2 := by
            calc Cm.card ≤ (Icc n1 n2).card := card_le_card hsub_Icc
              _ = n2 + 1 - n1 := Nat.card_Icc n1 n2
              _ ≤ 2 := by omega
          have : (Cm.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
          have : 0 ≤ θ / lam := by positivity
          linarith
        · push Not at hle1
          have hn1 : n1 ∈ Cm := Finset.min'_mem Cm hne
          have hn2 : n2 ∈ Cm := Finset.max'_mem Cm hne
          have hn1S : n1 ∈ Sm := (mem_filter.mp hn1).1
          have hn2S : n2 ∈ Sm := (mem_filter.mp hn2).1
          have hn1_Icc : n1 ∈ Icc 1 N := (mem_filter.mp hn1S).1
          have hn2_Icc : n2 ∈ Icc 1 N := (mem_filter.mp hn2S).1
          have hx1 : a + (n1 : ℝ) + 1 ∈ Set.Icc a b :=
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) n1], by dsimp [b]; linarith [show (n1 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn1_Icc).2]⟩
          have hx2 : a + (n2 : ℝ) ∈ Set.Icc a b :=
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) n2], by dsimp [b]; linarith [show (n2 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn2_Icc).2]⟩
          have hgap := hinc _ _ hx1 hx2 (by
            have : (n1 : ℝ) + 1 ≤ (n2 : ℝ) := by exact_mod_cast (by omega : n1 + 1 ≤ n2)
            linarith)
          have hgt : (m : ℝ) + 1 - θ < deriv f (a + (n1 : ℝ) + 1) := (mem_filter.mp hn1).2.2
          have hlt : deriv f (a + (n2 : ℝ)) < (m : ℝ) + 1 := by
            have := (mem_filter.mp hn2S).2
            have hfl := Int.lt_floor_add_one (deriv f (a + (n2 : ℝ)))
            rw [this] at hfl
            exact_mod_cast hfl
          have hdiff_le : (n2 : ℝ) - (n1 : ℝ) - 1 ≤ θ / lam := by
            rw [le_div_iff₀ hlam0]
            have : a + (n2 : ℝ) - (a + (n1 : ℝ) + 1) = (n2 : ℝ) - (n1 : ℝ) - 1 := by ring
            rw [this] at hgap
            linarith
          have hsub_Icc : Cm ⊆ Icc n1 n2 := fun k hk =>
            mem_Icc.mpr ⟨Finset.min'_le Cm k hk, Finset.le_max' Cm k hk⟩
          have hcard_le : Cm.card ≤ n2 - n1 + 1 := by
            calc Cm.card ≤ (Icc n1 n2).card := card_le_card hsub_Icc
              _ = n2 + 1 - n1 := Nat.card_Icc n1 n2
              _ = n2 - n1 + 1 := by omega
          have hcard_R : (Cm.card : ℝ) ≤ (n2 : ℝ) - (n1 : ℝ) + 1 := by
            have hcast : ((n2 - n1 + 1 : ℕ) : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_sub (by omega : n1 ≤ n2), Nat.cast_one]
            exact_mod_cast hcard_le |> fun h => (Nat.cast_le.mpr h).trans_eq hcast
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have hBm_bd : ‖∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))‖ ≤ 2 / θ := by
      by_cases hne : Bm.Nonempty
      · let n1 := Bm.min' hne
        let n2 := Bm.max' hne
        have hn1 : n1 ∈ Bm := Finset.min'_mem Bm hne
        have hn2 : n2 ∈ Bm := Finset.max'_mem Bm hne
        have hn1_le : n1 ≤ n2 := Finset.min'_le Bm n2 hn2
        have hBm_eq : Bm = Icc n1 n2 := by
          ext k
          constructor
          · intro hk
            exact mem_Icc.mpr ⟨Finset.min'_le Bm k hk, Finset.le_max' Bm k hk⟩
          · intro hk
            rw [mem_Icc] at hk
            have hn1S := (mem_filter.mp hn1).1
            have hn2S := (mem_filter.mp hn2).1
            have hn1_Icc := mem_Icc.mp (mem_filter.mp hn1S).1
            have hn2_Icc := mem_Icc.mp (mem_filter.mp hn2S).1
            have hk_Icc : k ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
            have hx1 : a + (n1 : ℝ) ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) n1], by dsimp [b]; linarith [show (n1 : ℝ) ≤ N by exact_mod_cast hn1_Icc.2]⟩
            have hxk : a + (k : ℝ) ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [b]; linarith [show (k : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hk_Icc).2]⟩
            have hxk1 : a + (k : ℝ) + 1 ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [b]; linarith [show (k : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hk_Icc).2]⟩
            have hx2 : a + (n2 : ℝ) + 1 ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) n2], by dsimp [b]; linarith [show (n2 : ℝ) ≤ N by exact_mod_cast hn2_Icc.2]⟩
            have hlo : (m : ℝ) + θ ≤ deriv f (a + (k : ℝ)) :=
              (mem_filter.mp hn1).2.1.trans (hmono_f' _ _ hx1 hxk (by linarith [show (n1 : ℝ) ≤ k by exact_mod_cast hk.1]))
            have hhi : deriv f (a + (k : ℝ) + 1) ≤ (m : ℝ) + 1 - θ :=
              (hmono_f' _ _ hxk1 hx2 (by linarith [show (k : ℝ) ≤ n2 by exact_mod_cast hk.2])).trans (mem_filter.mp hn2).2.2
            have hfk_le : deriv f (a + (k : ℝ)) ≤ deriv f (a + (k : ℝ) + 1) :=
              hmono_f' _ _ hxk hxk1 (by linarith)
            have hfl : ⌊deriv f (a + (k : ℝ))⌋ = m := by
              rw [Int.floor_eq_iff]
              exact ⟨by linarith, by linarith⟩
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk_Icc, hfl⟩, hlo, hhi⟩
        let M : ℕ := n2 - n1 + 1
        let g : ℕ → ℝ := fun j => f (a + ((n1 + j - 1 : ℕ) : ℝ)) - (m : ℝ) * (j : ℝ)
        have hshift : ‖∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))‖ = ‖∑ j ∈ Icc 1 M, eUnit (g j)‖ := by
          rw [hBm_eq]
          have hbij : ∑ n ∈ Icc n1 n2, eUnit (f (a + (n : ℝ))) =
              ∑ j ∈ Icc 1 M, eUnit (g j) := by
            refine Finset.sum_bij (fun n _ => n - n1 + 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [mem_Icc] at hn ⊢; omega
            · intro a1 ha1 a2 ha2 heq; rw [mem_Icc] at ha1 ha2; omega
            · intro j hj; rw [mem_Icc] at hj
              refine ⟨n1 + j - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn
              rw [mem_Icc] at hn
              have hidx : n1 + (n - n1) = n := by omega
              dsimp [g]
              rw [hidx, eUnit_sub]
              have hint : eUnit ((m : ℝ) * ((n - n1 + 1 : ℕ) : ℝ)) = 1 := by
                have : (m : ℝ) * ((n - n1 + 1 : ℕ) : ℝ) = ((m * ((n - n1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
                  push_cast; ring
                rw [this]
                exact eUnit_int_mul _
              rw [hint, star_one, mul_one]
          rw [hbij]
        rw [hshift]
        refine kusmin_landau_seq hθ0 hθ1 ?_ ?_
        · intro j hj1 hj2
          have hn_le : n1 + j - 1 + 1 ≤ N := by
            have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn2).1).1).2
            omega
          have hdm := hdiff_mono (n1 + j - 1) (by
            have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn1).1).1).1
            omega) hn_le
          dsimp [g]
          have hc1 : ((n1 + j : ℕ) : ℝ) = ((n1 + j - 1 : ℕ) : ℝ) + 1 := by
            have : n1 + j = (n1 + j - 1) + 1 := by omega
            rw [this]; push_cast; ring
          have hc2 : ((n1 + (j + 1) : ℕ) : ℝ) = ((n1 + j - 1 + 1 : ℕ) : ℝ) + 1 := by
            have : n1 + (j + 1) = (n1 + j - 1 + 1) + 1 := by omega
            rw [this]; push_cast; ring
          have hc3 : ((n1 + j - 1 + 1 : ℕ) : ℝ) = ((n1 + j : ℕ) : ℝ) := by
            congr 1; omega
          have hsub1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          have hsub2 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
          rw [hc2, hc3, hsub1, hsub2]
          rw [hc3] at hdm
          have hc1' : a + ((n1 + j : ℕ) : ℝ) = a + ((n1 + j - 1 : ℕ) : ℝ) + 1 := by linarith
          have ha1 : a + (((n1 + j : ℕ) : ℝ) + 1) = a + ((n1 + j : ℕ) : ℝ) + 1 := by ring
          rw [ha1]
          rw [← hc1'] at hdm
          linarith
        · intro j hj1 hj2
          have hk_mem : n1 + j - 1 ∈ Bm := by
            rw [hBm_eq, mem_Icc]; omega
          have hk_Icc := mem_Icc.mp (mem_filter.mp (mem_filter.mp hk_mem).1).1
          have hmvt := hmvt_diff (n1 + j - 1) hk_Icc.1 hk_Icc.2
          have hlo := (mem_filter.mp hk_mem).2.1
          have hhi := (mem_filter.mp hk_mem).2.2
          dsimp [g]
          have hc : ((n1 + j : ℕ) : ℝ) = ((n1 + j - 1 : ℕ) : ℝ) + 1 := by
            have : n1 + j = (n1 + j - 1) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hc]
          have hjc : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [hjc]
          have harg : a + (((n1 + j - 1 : ℕ) : ℝ) + 1) = a + ((n1 + j - 1 : ℕ) : ℝ) + 1 := by ring
          rw [harg]
          constructor <;> linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have hAm_norm : ‖∑ n ∈ Am, eUnit (f (a + (n : ℝ)))‖ ≤ θ / lam + 1 := by
      calc ‖∑ n ∈ Am, eUnit (f (a + (n : ℝ)))‖
          ≤ ∑ n ∈ Am, ‖eUnit (f (a + (n : ℝ)))‖ := norm_sum_le _ _
        _ = (Am.card : ℝ) := by simp [norm_eUnit]
        _ ≤ θ / lam + 1 := hAm_card
    have hCm_norm : ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖ ≤ θ / lam + 2 := by
      calc ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖
          ≤ ∑ n ∈ Cm, ‖eUnit (f (a + (n : ℝ)))‖ := norm_sum_le _ _
        _ = (Cm.card : ℝ) := by simp [norm_eUnit]
        _ ≤ θ / lam + 2 := hCm_card
    have hsqrt_le : Real.sqrt lam ≤ 1 := by
      calc Real.sqrt lam ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hlam1
        _ = 1 := Real.sqrt_one
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
    have h1_le : (1 : ℝ) ≤ 1 / Real.sqrt lam := by
      rw [le_div_iff₀ hsqrt_pos]; linarith
    have hθ_div : θ / lam ≤ 1 / Real.sqrt lam := by
      calc θ / lam ≤ Real.sqrt lam / lam := div_le_div_of_nonneg_right hθ_le_sqrt hlam0.le
        _ = 1 / Real.sqrt lam := by
            rw [div_eq_div_iff hlam0.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hlam0.le]
    rw [hsplit]
    calc ‖(∑ n ∈ Am, eUnit (f (a + (n : ℝ)))) + (∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))) +
            (∑ n ∈ Cm, eUnit (f (a + (n : ℝ))))‖
        ≤ ‖(∑ n ∈ Am, eUnit (f (a + (n : ℝ)))) + (∑ n ∈ Bm, eUnit (f (a + (n : ℝ))))‖ +
            ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖ := norm_add_le _ _
      _ ≤ ‖∑ n ∈ Am, eUnit (f (a + (n : ℝ)))‖ + ‖∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))‖ +
            ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (θ / lam + 1) + (2 / θ) + (θ / lam + 2) := by linarith
      _ ≤ (1 / Real.sqrt lam + 1) + (2 * (4 + 1 / Real.sqrt lam)) + (1 / Real.sqrt lam + 2) := by
          have : 2 / θ = 2 * (1 / θ) := by ring
          linarith
      _ = 4 / Real.sqrt lam + 11 := by ring
      _ ≤ 15 / Real.sqrt lam := by
          have h11 : (11 : ℝ) ≤ 11 / Real.sqrt lam := by
            have := mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 11)
            linarith [show 11 * (1 / Real.sqrt lam) = 11 / Real.sqrt lam by ring]
          have hsum15 : 4 / Real.sqrt lam + 11 / Real.sqrt lam = 15 / Real.sqrt lam := by ring
          linarith
  have hm_card : ((Icc mmin mmax).card : ℝ) ≤ α * lam * ((N : ℝ) + 1) + 2 := by
    have hle_m : mmin ≤ mmax := Int.floor_mono (hmono_f' _ _ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)
    have hcard_eq : ((Icc mmin mmax).card : ℝ) = (mmax : ℝ) - (mmin : ℝ) + 1 := by
      have h1 : (Icc mmin mmax).card = (mmax + 1 - mmin).toNat := Int.card_Icc mmin mmax
      rw [h1]
      have hnn : 0 ≤ mmax + 1 - mmin := by omega
      have h2 : (((mmax + 1 - mmin).toNat : ℕ) : ℝ) = ((mmax + 1 - mmin : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [h2]; push_cast; ring
    rw [hcard_eq]
    have h1 : (mmax : ℝ) ≤ deriv f b := Int.floor_le _
    have h2' : deriv f a - 1 < (mmin : ℝ) := by linarith [Int.lt_floor_add_one (deriv f a)]
    have h3 : deriv f b - deriv f a ≤ α * lam * (b - a) := hlip a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
    have hba : b - a = (N : ℝ) + 1 := by dsimp [b]; ring
    rw [hba] at h3
    linarith
  rw [hpartition]
  have hsqrt_eq : lam ^ (1 / 2 : ℝ) = Real.sqrt lam := (Real.sqrt_eq_rpow lam).symm
  have hsqrt_inv : lam ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt lam := by
    rw [Real.rpow_neg hlam0.le, hsqrt_eq, one_div]
  rw [hsqrt_eq, hsqrt_inv]
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hlam_div : lam / Real.sqrt lam = Real.sqrt lam := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hlam0.le]
  have hsqrt_le : Real.sqrt lam ≤ 1 / Real.sqrt lam := by
    have : Real.sqrt lam ≤ 1 := (Real.sqrt_le_sqrt hlam1).trans_eq Real.sqrt_one
    rw [le_div_iff₀ hsqrt_pos]; nlinarith
  calc ‖∑ m ∈ Icc mmin mmax,
          ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
            eUnit (f (a + (n : ℝ)))‖
      ≤ ∑ m ∈ Icc mmin mmax,
          ‖∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
            eUnit (f (a + (n : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc mmin mmax, (15 / Real.sqrt lam) := sum_le_sum hfiber_bd
    _ = ((Icc mmin mmax).card : ℝ) * (15 / Real.sqrt lam) := by simp
    _ ≤ (α * lam * ((N : ℝ) + 1) + 2) * (15 / Real.sqrt lam) := by
        exact mul_le_mul_of_nonneg_right hm_card (by positivity)
    _ = 15 * α * (N : ℝ) * (lam / Real.sqrt lam) + 15 * α * (lam / Real.sqrt lam) +
          30 * (1 / Real.sqrt lam) := by ring
    _ = 15 * α * (N : ℝ) * Real.sqrt lam + 15 * α * Real.sqrt lam + 30 * (1 / Real.sqrt lam) := by
        rw [hlam_div]
    _ ≤ 45 * α * ((N : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
        have h1 : 15 * α * Real.sqrt lam ≤ 15 * α * (1 / Real.sqrt lam) := by
          exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        have h2 : 30 * (1 / Real.sqrt lam) ≤ 30 * α * (1 / Real.sqrt lam) := by
          have : (30 : ℝ) ≤ 30 * α := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h3 : 0 ≤ 30 * α * (N : ℝ) * Real.sqrt lam := by positivity
        linarith
lemma weyl_vdc_A {N H : ℕ} (hH1 : 1 ≤ H) (hHN : H ≤ N) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 N, z n‖ ^ 2 ≤
      2 * (N : ℝ) ^ 2 / (H : ℝ) +
      4 * (N : ℝ) / (H : ℝ) *
        ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let Z : ℕ → ℂ := fun n => if 1 ≤ n ∧ n ≤ N then z n else 0
  have hsum_eq : (H : ℂ) * ∑ n ∈ Icc 1 N, z n =
      ∑ m ∈ Icc 1 (N + H), ∑ j ∈ Icc 1 H, Z (m - j) := by
    have hswap : ∑ m ∈ Icc 1 (N + H), ∑ j ∈ Icc 1 H, Z (m - j) =
        ∑ j ∈ Icc 1 H, ∑ m ∈ Icc 1 (N + H), Z (m - j) := sum_comm
    rw [hswap]
    have hinner : ∀ j ∈ Icc 1 H,
        ∑ m ∈ Icc 1 (N + H), Z (m - j) = ∑ n ∈ Icc 1 N, z n := by
      intro j hj
      rw [mem_Icc] at hj
      have hfilter : ∑ m ∈ Icc 1 (N + H), Z (m - j) =
          ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j ≤ m ∧ m ≤ N + j), z (m - j) := by
        rw [sum_filter]
        refine sum_congr rfl fun m hm => ?_
        rw [mem_Icc] at hm
        dsimp [Z]
        by_cases h : 1 + j ≤ m ∧ m ≤ N + j
        · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
        · rw [if_neg (by omega), if_neg h]
      rw [hfilter]
      refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_filter] at hm; rw [mem_Icc]; omega
      · intro m1 hm1 m2 hm2 heq; rw [mem_filter] at hm1 hm2; omega
      · intro n hn; rw [mem_Icc] at hn
        exact ⟨n + j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      · intro m _; rfl
    rw [sum_congr rfl hinner, sum_const, Nat.card_Icc]
    simp [show H + 1 - 1 = H by omega]
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ Icc 1 N, z n‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 := by
    have h1 : (H : ℝ) * ‖∑ n ∈ Icc 1 N, z n‖ =
        ‖∑ m ∈ Icc 1 (N + H), ∑ j ∈ Icc 1 H, Z (m - j)‖ := by
      rw [← hsum_eq, norm_mul, Complex.norm_natCast]
    have h2 : ‖∑ m ∈ Icc 1 (N + H), ∑ j ∈ Icc 1 H, Z (m - j)‖ ≤
        ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ := norm_sum_le _ _
    have h3 : (∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖) ^ 2 ≤
        ((Icc 1 (N + H)).card : ℝ) *
          ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard : (Icc 1 (N + H)).card = N + H := by rw [Nat.card_Icc]; omega
    rw [hcard] at h3
    have hsq1 : ((H : ℝ) * ‖∑ n ∈ Icc 1 N, z n‖) ^ 2 ≤
        (∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖) ^ 2 := by
      rw [h1]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [hsq1, h3]
  have hexpand : ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 ≤
      (H : ℝ) * (N : ℝ) +
      2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
    have hsq_re : ∀ m, (‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 : ℝ) =
        (∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H, Z (m - j1) * star (Z (m - j2))).re := by
      intro m
      have hC : ((‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 : ℝ) : ℂ) =
          ∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H, Z (m - j1) * star (Z (m - j2)) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', sum_mul]
        have hcon : (starRingEnd ℂ) (∑ j ∈ Icc 1 H, Z (m - j)) =
            ∑ j ∈ Icc 1 H, star (Z (m - j)) := map_sum (starRingEnd ℂ) _ _
        rw [hcon]
        simp_rw [mul_sum]
      rw [← Complex.ofReal_re (‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2), hC]
    have hsum_re : ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 =
        (∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H,
          ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2))).re := by
      simp_rw [hsq_re, ← Complex.re_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j1 _ => ?_
      rw [sum_comm]
    rw [hsum_re]
    have hpair : ∀ j1 ∈ Icc 1 H, ∀ j2 ∈ Icc 1 H,
        (∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2))).re ≤
          if j1 = j2 then (N : ℝ)
          else ‖∑ n ∈ Icc 1 (N - (if j1 < j2 then j2 - j1 else j1 - j2)),
                z (n + (if j1 < j2 then j2 - j1 else j1 - j2)) * star (z n)‖ := by
      intro j1 hj1 j2 hj2
      rw [mem_Icc] at hj1 hj2
      split_ifs with heq hlt
      · subst heq
        have h1 : ∀ m ∈ Icc 1 (N + H), (Z (m - j1) * star (Z (m - j1))).re = ‖Z (m - j1)‖ ^ 2 := by
          intro m _
          rw [Complex.star_def, Complex.mul_conj']
          have : (((‖Z (m - j1)‖ : ℂ) ^ 2)).re = ‖Z (m - j1)‖ ^ 2 := by
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          exact this
        rw [Complex.re_sum, sum_congr rfl h1]
        have hflt : ∑ m ∈ Icc 1 (N + H), ‖Z (m - j1)‖ ^ 2 =
            ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1), ‖z (m - j1)‖ ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl fun m _ => ?_
          dsimp [Z]
          by_cases h : 1 + j1 ≤ m ∧ m ≤ N + j1
          · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
          · rw [if_neg (by omega), if_neg h]; simp
        rw [hflt]
        calc ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1), ‖z (m - j1)‖ ^ 2
            ≤ ∑ _m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1), (1 : ℝ) := by
              refine sum_le_sum fun m _ => ?_
              have := hz (m - j1)
              nlinarith [norm_nonneg (z (m - j1))]
          _ = (((Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1)).card : ℝ) := by simp
          _ = (N : ℝ) := by
              have heq_f : (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1) =
                  Icc (1 + j1) (N + j1) := by
                ext m; simp only [mem_filter, mem_Icc]; omega
              rw [heq_f, Nat.card_Icc]; exact_mod_cast (by omega : N + j1 + 1 - (1 + j1) = N)
      ·
        let h := j2 - j1
        have hsum_eq' : ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2)) =
            ∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n) := by
          have hflt : ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2)) =
              ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j2 ≤ m ∧ m ≤ N + j1),
                z (m - j1) * star (z (m - j2)) := by
            rw [sum_filter]
            refine sum_congr rfl fun m _ => ?_
            dsimp [Z]
            by_cases hc : 1 + j2 ≤ m ∧ m ≤ N + j1
            · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_pos hc]
            · rw [if_neg hc]
              by_cases h1 : 1 ≤ m - j1 ∧ m - j1 ≤ N
              · have h2 : ¬ (1 ≤ m - j2 ∧ m - j2 ≤ N) := by omega
                rw [if_pos h1, if_neg h2, map_zero, mul_zero]
              · rw [if_neg h1, zero_mul]
          rw [hflt]
          refine Finset.sum_bij (fun m _ => m - j2) ?_ ?_ ?_ ?_
          · intro m hm; rw [mem_filter] at hm; rw [mem_Icc]; omega
          · intro m1 hm1 m2 hm2 heq'; rw [mem_filter] at hm1 hm2; omega
          · intro n hn; rw [mem_Icc] at hn
            exact ⟨n + j2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
          · intro m hm; rw [mem_filter] at hm
            have : m - j1 = m - j2 + h := by omega
            rw [this]
        rw [hsum_eq']
        exact Complex.re_le_norm _
      ·
        have hgt : j2 < j1 := by omega
        let h := j1 - j2
        have hsum_eq' : ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2)) =
            star (∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)) := by
          have hflt : ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2)) =
              ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j2),
                z (m - j1) * star (z (m - j2)) := by
            rw [sum_filter]
            refine sum_congr rfl fun m _ => ?_
            dsimp [Z]
            by_cases hc : 1 + j1 ≤ m ∧ m ≤ N + j2
            · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_pos hc]
            · rw [if_neg hc]
              by_cases h1 : 1 ≤ m - j1 ∧ m - j1 ≤ N
              · have h2 : ¬ (1 ≤ m - j2 ∧ m - j2 ≤ N) := by omega
                rw [if_pos h1, if_neg h2, map_zero, mul_zero]
              · rw [if_neg h1, zero_mul]
          rw [hflt, Complex.star_def, map_sum (starRingEnd ℂ)]
          refine Finset.sum_bij (fun m _ => m - j1) ?_ ?_ ?_ ?_
          · intro m hm; rw [mem_filter] at hm; rw [mem_Icc]; omega
          · intro m1 hm1 m2 hm2 heq'; rw [mem_filter] at hm1 hm2; omega
          · intro n hn; rw [mem_Icc] at hn
            exact ⟨n + j1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
          · intro m hm; rw [mem_filter] at hm
            have : m - j2 = m - j1 + h := by omega
            rw [this, ← Complex.star_def, star_mul, star_star, mul_comm]
        rw [hsum_eq']
        exact (Complex.re_le_norm _).trans_eq (norm_star _)
    rw [Complex.re_sum]
    calc ∑ j1 ∈ Icc 1 H, (∑ j2 ∈ Icc 1 H,
            ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2))).re
        = ∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H,
            (∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2))).re := by
          refine sum_congr rfl fun j1 _ => Complex.re_sum _ _
      _ ≤ ∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H,
            (if j1 = j2 then (N : ℝ)
             else ‖∑ n ∈ Icc 1 (N - (if j1 < j2 then j2 - j1 else j1 - j2)),
                   z (n + (if j1 < j2 then j2 - j1 else j1 - j2)) * star (z n)‖) := by
          refine sum_le_sum fun j1 hj1 => sum_le_sum fun j2 hj2 => hpair j1 hj1 j2 hj2
      _ ≤ (H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1),
            ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
          let g : ℕ → ℝ := fun h => ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖
          have hnn : ∀ h, 0 ≤ g h := fun _ => norm_nonneg _
          have hsplit_j : ∀ j1 ∈ Icc 1 H,
              ∑ j2 ∈ Icc 1 H,
                (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) ≤
              (N : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1), g h := by
            intro j1 hj1
            rw [mem_Icc] at hj1
            have hdecomp : Icc 1 H = insert j1 ((Icc 1 (j1 - 1)) ∪ (Icc (j1 + 1) H)) := by
              ext k; simp only [mem_Icc, mem_insert, mem_union]; omega
            have hnotmem : j1 ∉ Icc 1 (j1 - 1) ∪ Icc (j1 + 1) H := by
              simp only [mem_union, mem_Icc]; omega
            have hdisj : Disjoint (Icc 1 (j1 - 1)) (Icc (j1 + 1) H) := by
              rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
            rw [hdecomp, sum_insert hnotmem, if_pos rfl, sum_union hdisj]
            have hleft : ∑ j2 ∈ Icc 1 (j1 - 1),
                (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) ≤
                ∑ h ∈ Icc 1 (H - 1), g h := by
              have heqL : ∑ j2 ∈ Icc 1 (j1 - 1),
                  (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) =
                  ∑ h ∈ Icc 1 (j1 - 1), g h := by
                refine Finset.sum_bij (fun j2 _ => j1 - j2) ?_ ?_ ?_ ?_
                · intro j2 hj2; rw [mem_Icc] at hj2 ⊢; omega
                · intro a1 ha1 a2 ha2 heq'; rw [mem_Icc] at ha1 ha2; omega
                · intro h hh; rw [mem_Icc] at hh
                  exact ⟨j1 - h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j2 hj2; rw [mem_Icc] at hj2
                  rw [if_neg (by omega), if_neg (by omega)]
              rw [heqL]
              exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => hnn _)
            have hright : ∑ j2 ∈ Icc (j1 + 1) H,
                (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) ≤
                ∑ h ∈ Icc 1 (H - 1), g h := by
              have heqR : ∑ j2 ∈ Icc (j1 + 1) H,
                  (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) =
                  ∑ h ∈ Icc 1 (H - j1), g h := by
                refine Finset.sum_bij (fun j2 _ => j2 - j1) ?_ ?_ ?_ ?_
                · intro j2 hj2; rw [mem_Icc] at hj2 ⊢; omega
                · intro a1 ha1 a2 ha2 heq'; rw [mem_Icc] at ha1 ha2; omega
                · intro h hh; rw [mem_Icc] at hh
                  exact ⟨j1 + h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j2 hj2; rw [mem_Icc] at hj2
                  rw [if_neg (by omega), if_pos (by omega)]
              rw [heqR]
              exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => hnn _)
            linarith
          calc ∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H,
                (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2))
              ≤ ∑ _j1 ∈ Icc 1 H, ((N : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1), g h) :=
                sum_le_sum hsplit_j
            _ = (H : ℝ) * ((N : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1), g h) := by
                rw [sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]
            _ = (H : ℝ) * (N : ℝ) + 2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), g h := by ring
  have hNH : ((N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : N + H ≤ 2 * N := by omega
    exact_mod_cast this
  have hcomb : (H : ℝ) ^ 2 * ‖∑ n ∈ Icc 1 N, z n‖ ^ 2 ≤
      2 * (N : ℝ) * ((H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖) := by
    have hnn_rhs : 0 ≤ (H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
      have : 0 ≤ ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ :=
        sum_nonneg (fun _ _ => norm_nonneg _)
      positivity
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Icc 1 N, z n‖ ^ 2
        ≤ ((N + H : ℕ) : ℝ) * ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 := hCS
      _ ≤ ((N + H : ℕ) : ℝ) * ((H : ℝ) * (N : ℝ) +
            2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖) :=
          mul_le_mul_of_nonneg_left hexpand (Nat.cast_nonneg _)
      _ ≤ 2 * (N : ℝ) * ((H : ℝ) * (N : ℝ) +
            2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖) :=
          mul_le_mul_of_nonneg_right hNH hnn_rhs
  have hH2pos : 0 < (H : ℝ) ^ 2 := by positivity
  have hdiv := (le_div_iff₀' hH2pos).mpr hcomb
  have hrhs :
      2 * (N : ℝ) * ((H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖) /
      (H : ℝ) ^ 2 =
      2 * (N : ℝ) ^ 2 / (H : ℝ) +
      4 * (N : ℝ) / (H : ℝ) *
        ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
    field_simp [hHpos.ne']
    ring
  linarith
noncomputable def vdcA (k : ℕ) : ℝ := 1 / ((2 : ℝ) ^ k - 2)
noncomputable def vdcC (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k - 2)
noncomputable def vdcD (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k - 1)
lemma vdcA_pos {k : ℕ} (hk : 2 ≤ k) : 0 < vdcA k := by
  unfold vdcA
  have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k - 2 := by linarith
  positivity
lemma vdcA_succ {k : ℕ} (hk : 2 ≤ k) :
    vdcA (k + 1) = (1 / 2) * (vdcA k / (vdcA k + 1)) := by
  unfold vdcA
  have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h1 : (2 : ℝ) ^ k - 2 ≠ 0 := by linarith
  have h2 : (2 : ℝ) ^ (k + 1) - 2 ≠ 0 := by rw [pow_succ]; linarith
  have h3 : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
  have hsum : (1 : ℝ) / ((2 : ℝ) ^ k - 2) + 1 = ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ k - 2) := by
    rw [one_div, eq_div_iff h1, add_mul, inv_mul_cancel₀ h1]; ring
  rw [hsum, div_div_div_cancel_right₀ h1, pow_succ, one_div_mul_one_div]
  congr 1; ring
lemma vdcC_succ {k : ℕ} (hk : 2 ≤ k) : vdcC (k + 1) = vdcC k / 2 := by
  unfold vdcC
  have h : k + 1 - 2 = (k - 2) + 1 := by omega
  rw [h, pow_succ]
  ring
lemma vdcD_succ {k : ℕ} (hk : 2 ≤ k) : vdcD (k + 1) = vdcD k / 2 := by
  unfold vdcD
  have h : k + 1 - 1 = (k - 1) + 1 := by omega
  rw [h, pow_succ]
  ring
lemma vdcC_le_one {k : ℕ} (_hk : 2 ≤ k) : vdcC k ≤ 1 := by
  unfold vdcC
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := one_le_pow₀ (by norm_num)
  exact div_le_one_of_le₀ h1 (by positivity)
lemma iteratedDeriv_shift_sub {k : ℕ} {f : ℝ → ℝ} {a b h : ℝ} (hh : 0 < h)
    (hf : ∀ x ∈ Set.Icc a (b + h), ContDiffAt ℝ (k + 1) f x) :
    (∀ x ∈ Set.Icc a b, ContDiffAt ℝ k (fun y => f (y + h) - f y) x) ∧
    ∀ x ∈ Set.Icc a b, ∃ ξ ∈ Set.Ioo x (x + h),
      iteratedDeriv k (fun y => f (y + h) - f y) x = h * iteratedDeriv (k + 1) f ξ := by
  have hcd_add : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ (k + 1) (fun y => f (y + h)) x := by
    intro x hx
    exact (hf (x + h) ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp x
      (contDiffAt_id.add contDiffAt_const)
  have hcd_id : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ (k + 1) f x :=
    fun x hx => hf x ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨fun x hx => ((hcd_add x hx).sub (hcd_id x hx)).of_le (by norm_cast; omega), ?_⟩
  intro x hx
  have hsub : iteratedDeriv k (fun y => f (y + h) - f y) x =
      iteratedDeriv k (fun y => f (y + h)) x - iteratedDeriv k f x := by
    apply iteratedDeriv_sub
    · exact ((hcd_add x hx).of_le (by norm_cast; omega))
    · exact ((hcd_id x hx).of_le (by norm_cast; omega))
  have hcomp : iteratedDeriv k (fun y => f (y + h)) x = iteratedDeriv k f (x + h) :=
    congrFun (iteratedDeriv_comp_add_const k f h) x
  rw [hsub, hcomp]
  have hdiff : ∀ y ∈ Set.Icc x (x + h), DifferentiableAt ℝ (iteratedDeriv k f) y := by
    intro y hy
    have hy' : y ∈ Set.Icc a (b + h) := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have hcd1 : ContDiffAt ℝ 1 (iteratedDeriv k f) y :=
      contDiffAt_iteratedDeriv ((hf y hy').of_le (by norm_cast; omega))
    exact hcd1.differentiableAt (by norm_num)
  have hcont : ContinuousOn (iteratedDeriv k f) (Set.Icc x (x + h)) :=
    fun y hy => (hdiff y hy).continuousAt.continuousWithinAt
  have hdiff_oo : DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo x (x + h)) :=
    fun y hy => (hdiff y (Set.Ioo_subset_Icc_self hy)).differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv k f) (by linarith : x < x + h)
    hcont hdiff_oo
  refine ⟨ξ, hξ, ?_⟩
  rw [iteratedDeriv_succ]
  have hsubx : x + h - x = h := by ring
  rw [hsubx, eq_div_iff hh.ne'] at hslope
  linarith
lemma vdc_kth_deriv : ∀ k : ℕ, 2 ≤ k →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {a lam α : ℝ}, 0 < lam → lam ≤ 1 → 1 ≤ α →
        ∀ {f : ℝ → ℝ}, (∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), ContDiffAt ℝ k f x) →
        (∀ x ∈ Set.Icc a (a + (N : ℝ) + 1),
          lam ≤ iteratedDeriv k f x ∧ iteratedDeriv k f x ≤ α * lam) →
        ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ≤
          C * α * (N : ℝ) * (lam ^ vdcA k + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨45, by norm_num, ?_⟩
    intro N hN a lam α hlam0 hlam1 hα f hf h2
    have hbd := vdc_second_deriv hN hlam0 hlam1 hα hf h2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hA : vdcA 2 = 1 / 2 := by unfold vdcA; norm_num
    have hC : vdcC 2 = 1 := by unfold vdcC; norm_num
    have hD : vdcD 2 = 1 / 2 := by unfold vdcD; norm_num
    rw [hA, hC, hD, Real.rpow_neg_one]
    have hmul : (N : ℝ) * ((N : ℝ)⁻¹ * lam ^ (-(1 / 2 : ℝ))) = lam ^ (-(1 / 2 : ℝ)) := by
      field_simp [hNpos.ne']
    have hrhs : 45 * α * (N : ℝ) * (lam ^ (1 / 2 : ℝ) + (N : ℝ)⁻¹ * lam ^ (-(1 / 2 : ℝ))) =
        45 * α * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
      calc 45 * α * (N : ℝ) * (lam ^ (1 / 2 : ℝ) + (N : ℝ)⁻¹ * lam ^ (-(1 / 2 : ℝ)))
          = 45 * α * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + (N : ℝ) * ((N : ℝ)⁻¹ * lam ^ (-(1 / 2 : ℝ)))) := by ring
        _ = 45 * α * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by rw [hmul]
    linarith
  | succ k hk ih =>
    obtain ⟨Ck, hCk1, hIH⟩ := ih
    refine ⟨Real.sqrt (4 + 4 * Ck) + 2, by linarith [Real.sqrt_nonneg (4 + 4 * Ck)], ?_⟩
    intro N hN a lam α hlam0 hlam1 hα f hf hk1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hAk_pos : 0 < vdcA k := vdcA_pos hk
    let eH : ℝ := vdcA k / (vdcA k + 1)
    have heH_pos : 0 < eH := by positivity
    have heH_lt1 : eH < 1 := by dsimp [eH]; rw [div_lt_one (by linarith)]; linarith
    have h2A : 2 * vdcA (k + 1) = eH := by rw [vdcA_succ hk]; dsimp [eH]; ring
    have hpow_ge1 : 1 ≤ lam ^ (-eH) := by
      rw [Real.rpow_neg hlam0.le, one_le_inv₀ (Real.rpow_pos_of_pos hlam0 _)]
      exact Real.rpow_le_one hlam0.le hlam1 heH_pos.le
    let H0 : ℕ := ⌊lam ^ (-eH)⌋₊
    have hH0_ge1 : 1 ≤ H0 := Nat.le_floor (by simpa using hpow_ge1)
    let H : ℕ := min N H0
    have hH1 : 1 ≤ H := le_min hN hH0_ge1
    have hHN : H ≤ N := min_le_left N H0
    have hH_le_H0 : H ≤ H0 := min_le_right N H0
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hH_le_pow : (H : ℝ) ≤ lam ^ (-eH) :=
      (Nat.cast_le.mpr hH_le_H0).trans (Nat.floor_le (by positivity))
    have hHlam_le1 : (H : ℝ) * lam ≤ 1 := by
      calc (H : ℝ) * lam ≤ lam ^ (-eH) * lam := mul_le_mul_of_nonneg_right hH_le_pow hlam0.le
        _ = lam ^ (-eH) * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = lam ^ (1 - eH) := by rw [← Real.rpow_add hlam0]; congr 1; ring
        _ ≤ 1 := Real.rpow_le_one hlam0.le hlam1 (by linarith)
    have hHlam_ak : ((H : ℝ) * lam) ^ vdcA k ≤ lam ^ eH := by
      have h1 : (H : ℝ) * lam ≤ lam ^ (1 - eH) := by
        calc (H : ℝ) * lam ≤ lam ^ (-eH) * lam ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hH_le_pow hlam0.le
          _ = lam ^ (1 - eH) := by rw [← Real.rpow_add hlam0]; congr 1; ring
      calc ((H : ℝ) * lam) ^ vdcA k ≤ (lam ^ (1 - eH)) ^ vdcA k :=
            Real.rpow_le_rpow (by positivity) h1 hAk_pos.le
        _ = lam ^ ((1 - eH) * vdcA k) := (Real.rpow_mul hlam0.le _ _).symm
        _ = lam ^ eH := by
            congr 1; dsimp [eH]; field_simp [(by linarith : vdcA k + 1 ≠ 0)]; ring
    have hA := weyl_vdc_A hH1 hHN (z := fun n => eUnit (f (a + (n : ℝ))))
      (fun n => (norm_eUnit _).le)
    have hinner : ∀ h ∈ Icc 1 (H - 1),
        ‖∑ n ∈ Icc 1 (N - h),
          eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖ ≤
        Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
      intro h hh
      rw [mem_Icc] at hh
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hNh1 : 1 ≤ N - h := by omega
      have hNh_pos : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - h)
      have hNh_le : ((N - h : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N h
      have hshift_sum :
          ∑ n ∈ Icc 1 (N - h),
            eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ)))) =
          ∑ n ∈ Icc 1 (N - h),
            eUnit ((fun y => f (y + (h : ℝ)) - f y) (a + (n : ℝ))) := by
        refine sum_congr rfl fun n _ => ?_
        rw [← eUnit_sub]
        congr 1
        push_cast; ring
      rw [hshift_sum]
      have hsub_dom : ∀ x ∈ Set.Icc a (a + ((N - h : ℕ) : ℝ) + 1 + (h : ℝ)), ContDiffAt ℝ (k + 1) f x := by
        intro x hx
        refine hf x ⟨hx.1, ?_⟩
        have hcast : ((N - h : ℕ) : ℝ) + (h : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : h ≤ N)
        linarith [hx.2]
      obtain ⟨hg_cd, hg_mvt⟩ := iteratedDeriv_shift_sub hhpos hsub_dom
      have hmu0 : 0 < (h : ℝ) * lam := mul_pos hhpos hlam0
      have hmu1 : (h : ℝ) * lam ≤ 1 := by
        calc (h : ℝ) * lam ≤ (H : ℝ) * lam := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : h ≤ H)) hlam0.le
          _ ≤ 1 := hHlam_le1
      have hg_bd : ∀ x ∈ Set.Icc a (a + ((N - h : ℕ) : ℝ) + 1),
          (h : ℝ) * lam ≤ iteratedDeriv k (fun y => f (y + (h : ℝ)) - f y) x ∧
          iteratedDeriv k (fun y => f (y + (h : ℝ)) - f y) x ≤ α * ((h : ℝ) * lam) := by
        intro x hx
        obtain ⟨ξ, hξ, hξ_eq⟩ := hg_mvt x hx
        have hξ_mem : ξ ∈ Set.Icc a (a + (N : ℝ) + 1) := by
          have hcast : ((N - h : ℕ) : ℝ) + (h : ℝ) = (N : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (by omega : h ≤ N)
          exact ⟨by linarith [hx.1, hξ.1], by linarith [hx.2, hξ.2]⟩
        have hfk := hk1 ξ hξ_mem
        rw [hξ_eq]
        constructor
        · exact mul_le_mul_of_nonneg_left hfk.1 hhpos.le
        · calc (h : ℝ) * iteratedDeriv (k + 1) f ξ ≤ (h : ℝ) * (α * lam) :=
                mul_le_mul_of_nonneg_left hfk.2 hhpos.le
            _ = α * ((h : ℝ) * lam) := by ring
      have hstep := hIH hNh1 hmu0 hmu1 hα hg_cd hg_bd
      have ht1 : ((N - h : ℕ) : ℝ) * ((h : ℝ) * lam) ^ vdcA k ≤ (N : ℝ) * lam ^ eH := by
        calc ((N - h : ℕ) : ℝ) * ((h : ℝ) * lam) ^ vdcA k
            ≤ (N : ℝ) * ((H : ℝ) * lam) ^ vdcA k := by
              gcongr
              exact_mod_cast (by omega : h ≤ H)
          _ ≤ (N : ℝ) * lam ^ eH := mul_le_mul_of_nonneg_left hHlam_ak hNpos.le
      have ht2 : ((N - h : ℕ) : ℝ) * (((N - h : ℕ) : ℝ) ^ (-vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k)) ≤
          (N : ℝ) * ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
        have h1ck : 0 ≤ 1 - vdcC k := by linarith [vdcC_le_one hk]
        have hNpow1 : ((N - h : ℕ) : ℝ) * ((N - h : ℕ) : ℝ) ^ (-vdcC k) =
            ((N - h : ℕ) : ℝ) ^ (1 - vdcC k) := by
          calc ((N - h : ℕ) : ℝ) * ((N - h : ℕ) : ℝ) ^ (-vdcC k)
              = ((N - h : ℕ) : ℝ) ^ (1 : ℝ) * ((N - h : ℕ) : ℝ) ^ (-vdcC k) := by rw [Real.rpow_one]
            _ = ((N - h : ℕ) : ℝ) ^ (1 + -vdcC k) := (Real.rpow_add hNh_pos _ _).symm
            _ = ((N - h : ℕ) : ℝ) ^ (1 - vdcC k) := by rw [sub_eq_add_neg]
        have hNpow2 : (N : ℝ) * (N : ℝ) ^ (-vdcC k) = (N : ℝ) ^ (1 - vdcC k) := by
          calc (N : ℝ) * (N : ℝ) ^ (-vdcC k)
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-vdcC k) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (1 + -vdcC k) := (Real.rpow_add hNpos _ _).symm
            _ = (N : ℝ) ^ (1 - vdcC k) := by rw [sub_eq_add_neg]
        have hNle : ((N - h : ℕ) : ℝ) ^ (1 - vdcC k) ≤ (N : ℝ) ^ (1 - vdcC k) :=
          Real.rpow_le_rpow hNh_pos.le hNh_le h1ck
        have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh.1
        have hd_pos : 0 < vdcD k := by unfold vdcD; positivity
        have hh_pow : (h : ℝ) ^ (-vdcD k) ≤ 1 := by
          rw [Real.rpow_neg hhpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hhpos _)]
          exact Real.one_le_rpow hh_ge1 hd_pos.le
        have hmul_pow : ((h : ℝ) * lam) ^ (-vdcD k) ≤ lam ^ (-vdcD k) := by
          rw [Real.mul_rpow hhpos.le hlam0.le]
          calc (h : ℝ) ^ (-vdcD k) * lam ^ (-vdcD k) ≤ 1 * lam ^ (-vdcD k) :=
                mul_le_mul_of_nonneg_right hh_pow (Real.rpow_nonneg hlam0.le _)
            _ = lam ^ (-vdcD k) := one_mul _
        calc ((N - h : ℕ) : ℝ) * (((N - h : ℕ) : ℝ) ^ (-vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k))
            = (((N - h : ℕ) : ℝ) * ((N - h : ℕ) : ℝ) ^ (-vdcC k)) * ((h : ℝ) * lam) ^ (-vdcD k) := by ring
          _ = ((N - h : ℕ) : ℝ) ^ (1 - vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k) := by rw [hNpow1]
          _ ≤ (N : ℝ) ^ (1 - vdcC k) * lam ^ (-vdcD k) :=
              mul_le_mul hNle hmul_pow (Real.rpow_nonneg hmu0.le _) (Real.rpow_nonneg hNpos.le _)
          _ = (N : ℝ) * ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by rw [← hNpow2]; ring
      calc ‖∑ n ∈ Icc 1 (N - h),
              eUnit ((fun y => f (y + (h : ℝ)) - f y) (a + (n : ℝ)))‖
          ≤ Ck * α * ((N - h : ℕ) : ℝ) *
              (((h : ℝ) * lam) ^ vdcA k + ((N - h : ℕ) : ℝ) ^ (-vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k)) := hstep
        _ = Ck * α * (((N - h : ℕ) : ℝ) * ((h : ℝ) * lam) ^ vdcA k +
              ((N - h : ℕ) : ℝ) * (((N - h : ℕ) : ℝ) ^ (-vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k))) := by ring
        _ ≤ Ck * α * ((N : ℝ) * lam ^ eH + (N : ℝ) * ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) := by
              exact mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
        _ = Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by ring
    have hinvH : 1 / (H : ℝ) ≤ 2 * lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) := by
      dsimp [H]
      by_cases hmin : N ≤ H0
      · rw [min_eq_left hmin]
        have h1 : 1 / (N : ℝ) ≤ (N : ℝ) ^ (-vdcC k) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith [vdcC_le_one hk])
        have hlam_ge1 : 1 ≤ lam ^ (-vdcD k) := by
          rw [Real.rpow_neg hlam0.le, one_le_inv₀ (Real.rpow_pos_of_pos hlam0 _)]
          exact Real.rpow_le_one hlam0.le hlam1 (by unfold vdcD; positivity)
        have h2 : (N : ℝ) ^ (-vdcC k) ≤ (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _) hlam_ge1
        have h3 : 0 ≤ 2 * lam ^ eH := by positivity
        linarith
      · push Not at hmin
        rw [min_eq_right hmin.le]
        have hH0_gt : lam ^ (-eH) < (H0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have hH0_ge : lam ^ (-eH) ≤ 2 * (H0 : ℝ) := by
          have : (1 : ℝ) ≤ (H0 : ℝ) := by exact_mod_cast hH0_ge1
          linarith
        have h1 : 1 / (H0 : ℝ) ≤ 2 * lam ^ eH := by
          have hH0_pos : (0 : ℝ) < (H0 : ℝ) := by exact_mod_cast (by omega : 0 < H0)
          rw [div_le_iff₀ hH0_pos]
          have hmul : lam ^ eH * lam ^ (-eH) = 1 := by
            rw [← Real.rpow_add hlam0, add_neg_cancel, Real.rpow_zero]
          calc (1 : ℝ) = lam ^ eH * lam ^ (-eH) := hmul.symm
            _ ≤ lam ^ eH * (2 * (H0 : ℝ)) := mul_le_mul_of_nonneg_left hH0_ge (Real.rpow_nonneg hlam0.le _)
            _ = 2 * lam ^ eH * (H0 : ℝ) := by ring
        have h2 : 0 ≤ (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) := by positivity
        linarith
    have hsum_le : ∑ h ∈ Icc 1 (H - 1),
        ‖∑ n ∈ Icc 1 (N - h),
          eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖ ≤
        (H : ℝ) * (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) := by
      calc ∑ h ∈ Icc 1 (H - 1),
            ‖∑ n ∈ Icc 1 (N - h),
              eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖
          ≤ ∑ _h ∈ Icc 1 (H - 1),
              (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) :=
            sum_le_sum hinner
        _ = ((Icc 1 (H - 1)).card : ℝ) *
              (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) := by simp
        _ ≤ (H : ℝ) * (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) := by
            have hcard : ((Icc 1 (H - 1)).card : ℝ) ≤ (H : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : H - 1 + 1 - 1 ≤ H)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hsq_bd : ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ^ 2 ≤
        (4 + 4 * Ck) * α ^ 2 * (N : ℝ) ^ 2 *
          (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
      have hα_le_sq : α ≤ α ^ 2 := by nlinarith
      have h1_le_sq : 1 ≤ α ^ 2 := by nlinarith
      have hterm1 : 2 * (N : ℝ) ^ 2 / (H : ℝ) ≤
          4 * α ^ 2 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
        have hstep1 : 2 * (N : ℝ) ^ 2 / (H : ℝ) = 2 * (N : ℝ) ^ 2 * (1 / (H : ℝ)) := by ring
        rw [hstep1]
        have hnn : 0 ≤ lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) := by positivity
        calc 2 * (N : ℝ) ^ 2 * (1 / (H : ℝ))
            ≤ 2 * (N : ℝ) ^ 2 * (2 * lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) :=
              mul_le_mul_of_nonneg_left hinvH (by positivity)
          _ ≤ 4 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
              have : 0 ≤ (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) := by positivity
              nlinarith
          _ ≤ 4 * α ^ 2 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
              have : 0 ≤ (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by positivity
              nlinarith
      have hterm2 : 4 * (N : ℝ) / (H : ℝ) *
          ∑ h ∈ Icc 1 (H - 1),
            ‖∑ n ∈ Icc 1 (N - h),
              eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖ ≤
          4 * Ck * α ^ 2 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
        calc 4 * (N : ℝ) / (H : ℝ) *
              ∑ h ∈ Icc 1 (H - 1),
                ‖∑ n ∈ Icc 1 (N - h),
                  eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖
            ≤ 4 * (N : ℝ) / (H : ℝ) *
              ((H : ℝ) * (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 4 * Ck * α * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
              field_simp [hHpos.ne']
          _ ≤ 4 * Ck * α ^ 2 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
              have : 0 ≤ 4 * Ck * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by positivity
              nlinarith
      linarith
    have hsqrt_le : Real.sqrt (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) ≤
        lam ^ vdcA (k + 1) + (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1)) := by
      have ht1 : Real.sqrt (lam ^ eH) = lam ^ vdcA (k + 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam0.le, ← h2A]; congr 1; ring
      have ht2 : Real.sqrt ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) =
          (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1)) := by
        rw [Real.sqrt_mul (Real.rpow_nonneg hNpos.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hlam0.le, vdcC_succ hk, vdcD_succ hk]
        congr 1 <;> congr 1 <;> ring
      rw [← ht1, ← ht2]
      have hnn1 : 0 ≤ Real.sqrt (lam ^ eH) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ Real.sqrt ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := Real.sqrt_nonneg _
      rw [Real.sqrt_le_left (by positivity)]
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    have hnorm_le : ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ≤
        Real.sqrt (4 + 4 * Ck) * α * (N : ℝ) *
          (lam ^ vdcA (k + 1) + (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1))) := by
      have h1 := Real.sqrt_le_sqrt hsq_bd
      rw [Real.sqrt_sq (norm_nonneg _)] at h1
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), Real.sqrt_sq hNpos.le] at h1
      calc ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖
          ≤ Real.sqrt (4 + 4 * Ck) * α * (N : ℝ) *
              Real.sqrt (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := h1
        _ ≤ Real.sqrt (4 + 4 * Ck) * α * (N : ℝ) *
              (lam ^ vdcA (k + 1) + (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1))) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have hnn : 0 ≤ α * (N : ℝ) * (lam ^ vdcA (k + 1) + (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1))) := by
      positivity
    nlinarith
lemma vdc_kth_deriv_abs {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {a lam α : ℝ}, 0 < lam → lam ≤ 1 → 1 ≤ α →
        ∀ {f : ℝ → ℝ}, (∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), ContDiffAt ℝ k f x) →
        ((∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), lam ≤ iteratedDeriv k f x ∧ iteratedDeriv k f x ≤ α * lam) ∨
         (∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), lam ≤ -(iteratedDeriv k f x) ∧ -(iteratedDeriv k f x) ≤ α * lam)) →
        ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ≤
          C * α * (N : ℝ) * (lam ^ vdcA k + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
  obtain ⟨C, hC1, hpos⟩ := vdc_kth_deriv k hk
  refine ⟨C, hC1, ?_⟩
  intro N hN a lam α hlam0 hlam1 hα f hf hsign
  rcases hsign with hp | hn
  · exact hpos hN hlam0 hlam1 hα hf hp
  · have hneg_cd : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), ContDiffAt ℝ k (fun y => -f y) x :=
      fun x hx => (hf x hx).neg
    have hneg_bd : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1),
        lam ≤ iteratedDeriv k (fun y => -f y) x ∧ iteratedDeriv k (fun y => -f y) x ≤ α * lam := by
      intro x hx
      have hnd : iteratedDeriv k (fun y => -f y) x = -(iteratedDeriv k f x) := iteratedDeriv_neg k f x
      rw [hnd]
      exact hn x hx
    have hres := hpos hN hlam0 hlam1 hα hneg_cd hneg_bd
    have hstar : ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ =
        ‖∑ n ∈ Icc 1 N, eUnit (-f (a + (n : ℝ)))‖ := by
      have : ∑ n ∈ Icc 1 N, eUnit (-f (a + (n : ℝ))) =
          star (∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))) := by
        rw [Complex.star_def, map_sum (starRingEnd ℂ)]
        refine sum_congr rfl fun n _ => eUnit_neg _
      rw [this, norm_star]
    rw [hstar]
    exact hres
lemma iteratedDeriv_log_affine (k : ℕ) (hk : 1 ≤ k) {q r x : ℝ} (hq : 0 < q) (hpos : 0 < q * x + r) :
    iteratedDeriv k (fun y : ℝ => Real.log (q * y + r)) x =
      (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * q ^ k * (q * x + r) ^ (-(k : ℤ)) := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    simp only [iteratedDeriv_one, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      one_mul, pow_one, zpow_neg_one]
    have hd : HasDerivAt (fun y : ℝ => Real.log (q * y + r)) (q / (q * x + r)) x := by
      have h1 : HasDerivAt (fun y : ℝ => q * y + r) q x := by
        simpa using ((hasDerivAt_id x).const_mul q).add_const r
      exact h1.log hpos.ne'
    rw [hd.deriv, div_eq_mul_inv]
  | succ k hk ih =>
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv k (fun y : ℝ => Real.log (q * y + r))) =ᶠ[𝓝 x]
        (fun y : ℝ => (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * q ^ k * (q * y + r) ^ (-(k : ℤ))) := by
      have hopen : IsOpen {y : ℝ | 0 < q * y + r} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hpos] with y hy
      exact ih hy
    rw [hev.deriv_eq]
    have hpow : HasDerivAt (fun y : ℝ => (q * y + r) ^ (-(k : ℤ)))
        (((-(k : ℤ) : ℤ) : ℝ) * (q * x + r) ^ (-(k : ℤ) - 1) * q) x := by
      have h1 : HasDerivAt (fun y : ℝ => q * y + r) q x := by
        simpa using ((hasDerivAt_id x).const_mul q).add_const r
      exact (hasDerivAt_zpow (-(k : ℤ)) (q * x + r) (Or.inl hpos.ne')).comp x h1
    have hfull := hpow.const_mul ((-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * q ^ k)
    rw [hfull.deriv]
    have hfac : ((k : ℕ).factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hsub : k + 1 - 1 = k := by omega
    have hpow_neg : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ]
    have hzpow : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hsub, hzpow, hfac, hpow_neg, pow_succ]
    push_cast
    ring
lemma contDiffAt_log_affine (k : ℕ) {q r x : ℝ} (hpos : 0 < q * x + r) :
    ContDiffAt ℝ k (fun y : ℝ => Real.log (q * y + r)) x := by
  have h1 : ContDiffAt ℝ k (fun y : ℝ => q * y + r) x :=
    (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  exact (Real.contDiffAt_log.mpr hpos.ne').comp x h1
lemma exp_sum_ap_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {q : ℕ}, 1 ≤ q → ∀ {r : ℕ}, 1 ≤ r → r ≤ q →
      ∀ {A N : ℕ}, 1 ≤ N → q ≤ A → N ≤ A →
      ∀ {T : ℝ}, 1 ≤ |T| →
      ((k - 1).factorial : ℝ) * |T| * (q : ℝ) ^ k / (2 * Real.pi * ((q : ℝ) * (A : ℝ)) ^ k) ≤ 1 →
      ‖∑ m ∈ Icc 1 N,
        (((q * (A + m) + r : ℕ) : ℂ) ^ (-(Complex.I * (T : ℂ))))‖ ≤
        C * (A : ℝ) *
          ((((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ vdcA k +
           (A : ℝ) ^ (-vdcC k) * (((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ (-vdcD k)) := by
  obtain ⟨C0, hC0, hvdc⟩ := vdc_kth_deriv_abs hk
  refine ⟨C0 * (5 : ℝ) ^ k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) * (2 * Real.pi) ^ vdcD k + 1, by
    have : 0 ≤ C0 * (5 : ℝ) ^ k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) * (2 * Real.pi) ^ vdcD k := by
      have : 0 < vdcD k := by unfold vdcD; positivity
      positivity
    linarith, ?_⟩
  intro q hq r hr1 hrq A N hN hqA hNA T hT1 hlam_top
  have hN2A : N ≤ 2 * A := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTpos : 0 < |T| := by linarith
  let f : ℝ → ℝ := fun x => -(T / (2 * Real.pi)) * Real.log ((q : ℝ) * x + (r : ℝ))
  have hsum_eq : ∑ m ∈ Icc 1 N, (((q * (A + m) + r : ℕ) : ℂ) ^ (-(Complex.I * (T : ℂ)))) =
      ∑ m ∈ Icc 1 N, eUnit (f ((A : ℝ) + (m : ℝ))) := by
    refine sum_congr rfl fun m _ => ?_
    have hpos_m : (0 : ℝ) < ((q * (A + m) + r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < q * (A + m) + r)
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos_m.ne')]
    unfold eUnit f
    have hlog : Complex.log (((q * (A + m) + r : ℕ) : ℂ)) =
        (Real.log ((q : ℝ) * ((A : ℝ) + (m : ℝ)) + (r : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpos_m.le]
      congr 1; push_cast; ring
    rw [hlog]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    push_cast
    field_simp [hpi]
  rw [hsum_eq]
  have hcd : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + (N : ℝ) + 1), ContDiffAt ℝ k f x := by
    intro x hx
    have hpx : 0 < (q : ℝ) * x + (r : ℝ) := by
      have : (0 : ℝ) ≤ (q : ℝ) * x := by nlinarith [hx.1]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    exact contDiffAt_const.mul (contDiffAt_log_affine k hpx)
  let lam : ℝ := ((k - 1).factorial : ℝ) * |T| * (q : ℝ) ^ k / (2 * Real.pi * (5 * (q : ℝ) * (A : ℝ)) ^ k)
  let α : ℝ := (5 : ℝ) ^ k
  have hlam0 : 0 < lam := by
    have : 0 < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
    positivity
  have hlam_eq : α * lam = ((k - 1).factorial : ℝ) * |T| * (q : ℝ) ^ k / (2 * Real.pi * ((q : ℝ) * (A : ℝ)) ^ k) := by
    dsimp [α, lam]
    have h5 : (5 * (q : ℝ) * (A : ℝ)) ^ k = (5 : ℝ) ^ k * ((q : ℝ) * (A : ℝ)) ^ k := by
      rw [mul_assoc, mul_pow]
    rw [h5]
    have h5ne : (5 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h5ne]
  have hα : 1 ≤ α := one_le_pow₀ (by norm_num)
  have hlam1 : lam ≤ 1 := by
    have h1 : lam ≤ α * lam := le_mul_of_one_le_left hlam0.le hα
    linarith [hlam_eq]
  have hderiv_abs : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + (N : ℝ) + 1),
      iteratedDeriv k f x =
        (-1 : ℝ) ^ k * (T / (2 * Real.pi)) * ((k - 1).factorial : ℝ) * (q : ℝ) ^ k *
          ((q : ℝ) * x + (r : ℝ)) ^ (-(k : ℤ)) := by
    intro x hx
    have hpx : 0 < (q : ℝ) * x + (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith [hx.1]
    dsimp [f]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_log_affine k (by omega) hqpos hpx]
    have hneg : -(T / (2 * Real.pi)) * ((-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * (q : ℝ) ^ k *
        ((q : ℝ) * x + (r : ℝ)) ^ (-(k : ℤ))) =
        (-1 : ℝ) ^ k * (T / (2 * Real.pi)) * ((k - 1).factorial : ℝ) * (q : ℝ) ^ k *
          ((q : ℝ) * x + (r : ℝ)) ^ (-(k : ℤ)) := by
      have hp : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ]
      rw [hp]; ring
    exact hneg
  have hrange : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + (N : ℝ) + 1),
      (q : ℝ) * (A : ℝ) ≤ (q : ℝ) * x + (r : ℝ) ∧
      (q : ℝ) * x + (r : ℝ) ≤ 5 * (q : ℝ) * (A : ℝ) := by
    intro x hx
    have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
    have hN_le : (N : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hN2A
    have h1_le : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
    constructor
    · have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith [hx.1]
    · nlinarith [hx.2]
  have hsign : (∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + (N : ℝ) + 1),
      lam ≤ iteratedDeriv k f x ∧ iteratedDeriv k f x ≤ α * lam) ∨
      (∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + (N : ℝ) + 1),
      lam ≤ -(iteratedDeriv k f x) ∧ -(iteratedDeriv k f x) ≤ α * lam) := by
    have hmag : ∀ x ∈ Set.Icc (A : ℝ) ((A : ℝ) + (N : ℝ) + 1),
        lam ≤ |iteratedDeriv k f x| ∧ |iteratedDeriv k f x| ≤ α * lam := by
      intro x hx
      rw [hderiv_abs x hx]
      have hrx := hrange x hx
      have hpx : 0 < (q : ℝ) * x + (r : ℝ) := lt_of_lt_of_le (by positivity) hrx.1
      have habs :
          |(-1 : ℝ) ^ k * (T / (2 * Real.pi)) * ((k - 1).factorial : ℝ) * (q : ℝ) ^ k *
            ((q : ℝ) * x + (r : ℝ)) ^ (-(k : ℤ))| =
          ((k - 1).factorial : ℝ) * |T| * (q : ℝ) ^ k / (2 * Real.pi * ((q : ℝ) * x + (r : ℝ)) ^ k) := by
        have hfac_p : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
        have hqk_p : (0 : ℝ) < (q : ℝ) ^ k := by positivity
        have h2pi_p : (0 : ℝ) < 2 * Real.pi := by positivity
        have hzpow_p : (0 : ℝ) < ((q : ℝ) * x + (r : ℝ)) ^ (-(k : ℤ)) := zpow_pos hpx _
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_div, abs_of_pos h2pi_p, abs_of_pos hfac_p, abs_of_pos hqk_p, abs_of_pos hzpow_p,
          zpow_neg, zpow_natCast]
        ring
      rw [habs, hlam_eq]
      dsimp [lam]
      have hpow_lo : ((q : ℝ) * (A : ℝ)) ^ k ≤ ((q : ℝ) * x + (r : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) hrx.1 k
      have hpow_hi : ((q : ℝ) * x + (r : ℝ)) ^ k ≤ (5 * (q : ℝ) * (A : ℝ)) ^ k :=
        pow_le_pow_left₀ hpx.le hrx.2 k
      constructor
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    by_cases hpos_s : 0 ≤ (-1 : ℝ) ^ k * T
    · left
      intro x hx
      have hrx := hrange x hx
      have hpx : 0 < (q : ℝ) * x + (r : ℝ) := lt_of_lt_of_le (by positivity) hrx.1
      have hnn : 0 ≤ iteratedDeriv k f x := by
        rw [hderiv_abs x hx]
        have hfac : 0 ≤ ((k - 1).factorial : ℝ) := Nat.cast_nonneg _
        have h1 : (-1 : ℝ) ^ k * (T / (2 * Real.pi)) * ((k - 1).factorial : ℝ) * (q : ℝ) ^ k *
            ((q : ℝ) * x + (r : ℝ)) ^ (-(k : ℤ)) =
            ((-1 : ℝ) ^ k * T) * (((k - 1).factorial : ℝ) * (q : ℝ) ^ k *
              ((q : ℝ) * x + (r : ℝ)) ^ (-(k : ℤ)) / (2 * Real.pi)) := by ring
        rw [h1]
        exact mul_nonneg hpos_s (by positivity)
      simpa [abs_of_nonneg hnn] using hmag x hx
    · right
      push Not at hpos_s
      intro x hx
      have hrx := hrange x hx
      have hpx : 0 < (q : ℝ) * x + (r : ℝ) := lt_of_lt_of_le (by positivity) hrx.1
      have hnp : iteratedDeriv k f x ≤ 0 := by
        rw [hderiv_abs x hx]
        have h1 : (-1 : ℝ) ^ k * (T / (2 * Real.pi)) * ((k - 1).factorial : ℝ) * (q : ℝ) ^ k *
            ((q : ℝ) * x + (r : ℝ)) ^ (-(k : ℤ)) =
            ((-1 : ℝ) ^ k * T) * (((k - 1).factorial : ℝ) * (q : ℝ) ^ k *
              ((q : ℝ) * x + (r : ℝ)) ^ (-(k : ℤ)) / (2 * Real.pi)) := by ring
        rw [h1]
        exact mul_nonpos_of_nonpos_of_nonneg hpos_s.le (by positivity)
      simpa [abs_of_nonpos hnp] using hmag x hx
  have hres := hvdc hN hlam0 hlam1 hα hcd hsign
  let Mval : ℝ := ((k - 1).factorial : ℝ) * |T| / (A : ℝ) ^ k
  have hMpos : 0 < Mval := by
    have : 0 < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
    positivity
  have hlam_simp : lam = Mval / (2 * Real.pi * (5 : ℝ) ^ k) := by
    dsimp [lam, Mval]
    have h5 : (5 * (q : ℝ) * (A : ℝ)) ^ k = (5 : ℝ) ^ k * (q : ℝ) ^ k * (A : ℝ) ^ k := by
      rw [mul_pow, mul_pow]
    rw [h5]
    have hqne : (q : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hqne]
  have hden_ge1 : 1 ≤ 2 * Real.pi * (5 : ℝ) ^ k := by
    have h1 : 1 ≤ (5 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [Real.pi_gt_three]
  have hlam_le_M : lam ≤ Mval := by
    rw [hlam_simp]; exact div_le_self hMpos.le hden_ge1
  have hA_term : lam ^ vdcA k ≤ Mval ^ vdcA k :=
    Real.rpow_le_rpow hlam0.le hlam_le_M (vdcA_pos hk).le
  have hD_term : lam ^ (-vdcD k) = (2 * Real.pi) ^ vdcD k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) * Mval ^ (-vdcD k) := by
    rw [hlam_simp, Real.div_rpow hMpos.le (by positivity), Real.rpow_neg hMpos.le,
      Real.rpow_neg (by positivity), div_inv_eq_mul]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (5 : ℝ) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  have hfactor_ge1 : 1 ≤ (2 * Real.pi) ^ vdcD k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) := by
    have hd_pos : 0 < vdcD k := by unfold vdcD; positivity
    have h1 : 1 ≤ (2 * Real.pi) ^ vdcD k := Real.one_le_rpow (by linarith [Real.pi_gt_three]) hd_pos.le
    have h2 : 1 ≤ (5 : ℝ) ^ ((k : ℝ) * vdcD k) := Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  have hcombine : lam ^ vdcA k + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) ≤
      (2 * Real.pi) ^ vdcD k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) *
        (Mval ^ vdcA k + (N : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k)) := by
    rw [hD_term]
    have h1 : lam ^ vdcA k ≤ (2 * Real.pi) ^ vdcD k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) * Mval ^ vdcA k :=
      hA_term.trans (le_mul_of_one_le_left (Real.rpow_nonneg hMpos.le _) hfactor_ge1)
    linarith
  have hN_le_A : (N : ℝ) ≤ (A : ℝ) := by exact_mod_cast hNA
  have h1ck : 0 ≤ 1 - vdcC k := by linarith [vdcC_le_one hk]
  have hN_mon : (N : ℝ) * (Mval ^ vdcA k + (N : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k)) ≤
      (A : ℝ) * (Mval ^ vdcA k + (A : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k)) := by
    have h1 : (N : ℝ) * Mval ^ vdcA k ≤ (A : ℝ) * Mval ^ vdcA k :=
      mul_le_mul_of_nonneg_right hN_le_A (Real.rpow_nonneg hMpos.le _)
    have hNpow : (N : ℝ) * (N : ℝ) ^ (-vdcC k) = (N : ℝ) ^ (1 - vdcC k) := by
      calc (N : ℝ) * (N : ℝ) ^ (-vdcC k)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-vdcC k) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + -vdcC k) := (Real.rpow_add hNpos _ _).symm
        _ = (N : ℝ) ^ (1 - vdcC k) := by rw [sub_eq_add_neg]
    have hApow : (A : ℝ) * (A : ℝ) ^ (-vdcC k) = (A : ℝ) ^ (1 - vdcC k) := by
      calc (A : ℝ) * (A : ℝ) ^ (-vdcC k)
          = (A : ℝ) ^ (1 : ℝ) * (A : ℝ) ^ (-vdcC k) := by rw [Real.rpow_one]
        _ = (A : ℝ) ^ (1 + -vdcC k) := (Real.rpow_add hApos _ _).symm
        _ = (A : ℝ) ^ (1 - vdcC k) := by rw [sub_eq_add_neg]
    have h2 : (N : ℝ) * ((N : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k)) ≤
        (A : ℝ) * ((A : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k)) := by
      calc (N : ℝ) * ((N : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k))
          = ((N : ℝ) * (N : ℝ) ^ (-vdcC k)) * Mval ^ (-vdcD k) := by ring
        _ = (N : ℝ) ^ (1 - vdcC k) * Mval ^ (-vdcD k) := by rw [hNpow]
        _ ≤ (A : ℝ) ^ (1 - vdcC k) * Mval ^ (-vdcD k) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hNpos.le hN_le_A h1ck)
              (Real.rpow_nonneg hMpos.le _)
        _ = (A : ℝ) * ((A : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k)) := by rw [← hApow]; ring
    linarith
  calc ‖∑ m ∈ Icc 1 N, eUnit (f ((A : ℝ) + (m : ℝ)))‖
      ≤ C0 * α * (N : ℝ) * (lam ^ vdcA k + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := hres
    _ ≤ C0 * α * (N : ℝ) * ((2 * Real.pi) ^ vdcD k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) *
          (Mval ^ vdcA k + (N : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k))) :=
        mul_le_mul_of_nonneg_left hcombine (by positivity)
    _ = (C0 * (5 : ℝ) ^ k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) * (2 * Real.pi) ^ vdcD k) *
          ((N : ℝ) * (Mval ^ vdcA k + (N : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k))) := by
        dsimp [α]; ring
    _ ≤ (C0 * (5 : ℝ) ^ k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) * (2 * Real.pi) ^ vdcD k) *
          ((A : ℝ) * (Mval ^ vdcA k + (A : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k))) :=
        mul_le_mul_of_nonneg_left hN_mon (by positivity)
    _ ≤ (C0 * (5 : ℝ) ^ k * (5 : ℝ) ^ ((k : ℝ) * vdcD k) * (2 * Real.pi) ^ vdcD k + 1) * (A : ℝ) *
          (Mval ^ vdcA k + (A : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k)) := by
        have hnn : 0 ≤ (A : ℝ) * (Mval ^ vdcA k + (A : ℝ) ^ (-vdcC k) * Mval ^ (-vdcD k)) := by positivity
        nlinarith
lemma abel_sum_decreasing_weight {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw_nn : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ w n)
    (hw_anti : ∀ n, 1 ≤ n → n + 1 ≤ N → w (n + 1) ≤ w n)
    (hpart : ∀ m, 1 ≤ m → m ≤ N → ‖∑ n ∈ Icc 1 m, c n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, c n * (w n : ℂ)‖ ≤ w 1 * B := by
  let S : ℕ → ℂ := fun m => ∑ n ∈ Icc 1 m, c n
  have habel : ∑ n ∈ Icc 1 N, c n * (w n : ℂ) =
      S N * (w N : ℂ) + ∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ) := by
    clear hw_nn hw_anti hpart
    induction N, hN using Nat.le_induction with
    | base => simp [S]
    | succ M hM ih =>
      have h1 : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc 1 (M + 1 - 1) = insert M (Icc 1 (M - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp), ih, h2, sum_insert (by simp; omega)]
      have hSM : S (M + 1) = S M + c (M + 1) := by
        dsimp [S]; rw [h1, sum_insert (by simp), add_comm]
      rw [hSM]
      push_cast
      ring
  rw [habel]
  have htele : w N + ∑ m ∈ Icc 1 (N - 1), (w m - w (m + 1)) = w 1 := by
    clear hw_nn hw_anti hpart habel
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      have h2 : Icc 1 (M + 1 - 1) = insert M (Icc 1 (M - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp; omega)]
      linarith
  calc ‖S N * (w N : ℂ) + ∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ)‖
      ≤ ‖S N * (w N : ℂ)‖ + ‖∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ‖S N‖ * w N + ∑ m ∈ Icc 1 (N - 1), ‖S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn N hN le_rfl)]
        gcongr; exact norm_sum_le _ _
    _ ≤ B * w N + ∑ m ∈ Icc 1 (N - 1), B * (w m - w (m + 1)) := by
        have h1 : ‖S N‖ * w N ≤ B * w N :=
          mul_le_mul_of_nonneg_right (hpart N hN le_rfl) (hw_nn N hN le_rfl)
        have h2 : ∑ m ∈ Icc 1 (N - 1), ‖S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ ≤
            ∑ m ∈ Icc 1 (N - 1), B * (w m - w (m + 1)) := by
          refine sum_le_sum fun m hm => ?_
          rw [mem_Icc] at hm
          have hdiff : 0 ≤ w m - w (m + 1) := sub_nonneg.mpr (hw_anti m hm.1 (by omega))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_right (hpart m hm.1 (by omega)) hdiff
        linarith
    _ = B * (w N + ∑ m ∈ Icc 1 (N - 1), (w m - w (m + 1))) := by
        rw [← mul_sum]; ring
    _ = w 1 * B := by rw [htele, mul_comm]
lemma cpow_norm_natCast {n : ℕ} (hn : 1 ≤ n) (σ T : ℝ) :
    ‖(n : ℂ) ^ (-(σ + Complex.I * T))‖ = (n : ℝ) ^ (-σ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  congr 1
  simp
lemma summable_natCast_cpow {σ T : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-(σ + Complex.I * T))) := by
  refine Summable.of_norm ?_
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
  refine h1.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  · rw [if_neg hn, cpow_norm_natCast (by omega)]
lemma dirichlet_norm_eq_one_of_isUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have hord : u ^ Fintype.card (ZMod q)ˣ = 1 := pow_card_eq_one
  have h1 : χ (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hord, Units.val_one, map_one]
  have h2 : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, h1, norm_one]
  have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  have hnn : 0 ≤ ‖χ (u : ZMod q)‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hlt hnn hpos.ne'
    rw [one_pow] at this; linarith
  · have : (1 : ℝ) ^ Fintype.card (ZMod q)ˣ < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
    rw [one_pow] at this; linarith
lemma dirichlet_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    ‖χ x‖ ≤ 1 := by
  by_cases hu : IsUnit x
  · exact (dirichlet_norm_eq_one_of_isUnit χ hu).le
  · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
lemma summable_dirichlet_cpow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ T : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else χ (n : ZMod q) * (n : ℂ) ^ (-(σ + Complex.I * T))) := by
  refine (summable_natCast_cpow (T := T) hσ).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, if_neg hn, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (dirichlet_norm_le_one χ (n : ZMod q))
lemma tail_ap_bound {q r M : ℕ} (hq : 1 ≤ q) (hr1 : 1 ≤ r) (hrq : r ≤ q) (hM : 1 ≤ M)
    {σ T : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 1 ≤ |T|) :
    ‖∑' m : ℕ, (((q * (M + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
      1 / ((q : ℝ) * |T|) + 2 * (2 + |T|) / ((q : ℝ) * (M : ℝ)) := by
  let s : ℂ := (σ : ℂ) + Complex.I * (T : ℂ)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hTpos : 0 < |T| := by linarith
  have hs_norm : ‖s‖ ≤ 2 + |T| := by
    calc ‖(σ : ℂ) + Complex.I * (T : ℂ)‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (T : ℂ)‖ := norm_add_le _ _
      _ = |σ| + |T| := by simp [Complex.norm_real]
      _ ≤ 2 + |T| := by rw [abs_of_pos (by linarith)]; linarith
  have hs1_ge : |T| ≤ ‖s - 1‖ := by
    have him : (s - 1).im = T := by simp [s]
    calc |T| = |(s - 1).im| := by rw [him]
      _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
  have hs1_ne : s - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hs1_ge; linarith
  let x : ℕ → ℝ := fun m => (q : ℝ) * ((M + m : ℕ) : ℝ) + (r : ℝ)
  have hx_pos : ∀ m, 0 < x m := fun m => by dsimp [x]; positivity
  have hx_ge : ∀ m, (q : ℝ) * ((M + m : ℕ) : ℝ) ≤ x m := fun m => by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hx_succ : ∀ m, x (m + 1) = x m + (q : ℝ) := fun m => by dsimp [x]; push_cast; ring
  have hint_step : ∀ m : ℕ,
      ∫ u in (x m)..(x (m + 1)), (u : ℂ) ^ (-s) =
        ((x m : ℂ) ^ (1 - s) - (x (m + 1) : ℂ) ^ (1 - s)) / (s - 1) := by
    intro m
    have hderiv : ∀ u ∈ Set.uIcc (x m) (x (m + 1)),
        HasDerivAt (fun t : ℝ => -((t : ℂ) ^ (1 - s)) / (s - 1)) ((u : ℂ) ^ (-s)) u := by
      intro u hu
      have hu_pos : 0 < u := by
        rw [Set.uIcc_of_le (by rw [hx_succ]; linarith)] at hu
        exact lt_of_lt_of_le (hx_pos m) hu.1
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (1 - s - 1)) u := by
        have hcp := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) (x := (u : ℂ)) (by
          left; simp [hu_pos])).hasDerivAt
        exact hcp.comp_ofReal
      have h2 := (h1.neg).div_const (s - 1)
      have hderiv_val : -((1 - s) * (u : ℂ) ^ (1 - s - 1)) / (s - 1) = (u : ℂ) ^ (-s) := by
        rw [show (1 - s - 1 : ℂ) = -s by ring]
        field_simp [hs1_ne]
        ring
      exact hderiv_val ▸ h2
    have hint_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume (x m) (x (m + 1)) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      have hu_pos : 0 < u := by
        rw [Set.uIcc_of_le (by rw [hx_succ]; linarith)] at hu
        exact lt_of_lt_of_le (hx_pos m) hu.1
      have hcp : ContinuousAt (fun z : ℂ => z ^ (-s)) (u : ℂ) :=
        continuousAt_cpow_const (Or.inl (by simp [hu_pos]))
      exact (hcp.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
    ring
  have herr_step : ∀ m : ℕ,
      ‖(x m : ℂ) ^ (-s) - (1 / (q : ℂ)) * ∫ u in (x m)..(x (m + 1)), (u : ℂ) ^ (-s)‖ ≤
        ‖s‖ * (q : ℝ) * (x m) ^ (-σ - 1) := by
    intro m
    have hconst : (x m : ℂ) ^ (-s) = (1 / (q : ℂ)) * ∫ _u in (x m)..(x (m + 1)), (x m : ℂ) ^ (-s) := by
      rw [intervalIntegral.integral_const, hx_succ]
      simp only [add_sub_cancel_left, Complex.real_smul, Complex.ofReal_natCast]
      have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
      field_simp [hqne]
    have hint1 : IntervalIntegrable (fun _u : ℝ => (x m : ℂ) ^ (-s)) volume (x m) (x (m + 1)) :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume (x m) (x (m + 1)) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      have hu_pos : 0 < u := by
        rw [Set.uIcc_of_le (by rw [hx_succ]; linarith)] at hu
        exact lt_of_lt_of_le (hx_pos m) hu.1
      have hcp : ContinuousAt (fun z : ℂ => z ^ (-s)) (u : ℂ) :=
        continuousAt_cpow_const (Or.inl (by simp [hu_pos]))
      exact (hcp.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rw [hconst, ← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, norm_mul, one_div, norm_inv,
      Complex.norm_natCast]
    have hpt : ∀ u ∈ Set.Icc (x m) (x (m + 1)),
        ‖(x m : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * (q : ℝ) * (x m) ^ (-σ - 1) := by
      intro u hu
      have hdiff_on : ∀ t ∈ Set.Icc (x m) u,
          HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le (hx_pos m) ht.1
        have hcp := (Complex.hasStrictDerivAt_cpow_const (c := -s) (x := (t : ℂ)) (by left; simp [ht_pos])).hasDerivAt
        exact hcp.comp_ofReal
      have hbd : ∀ t ∈ Set.Icc (x m) u, ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (x m) ^ (-σ - 1) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le (hx_pos m) ht.1
        rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-s - 1).re = -σ - 1 := by simp [s]
        rw [hre]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hx_pos m) ht.1 (by linarith)) (norm_nonneg _)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun y : ℝ => (y : ℂ) ^ (-s)) (f' := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1))
        (s := Set.Icc (x m) u)
        (fun t ht => (hdiff_on t ht).hasDerivWithinAt)
        (fun t ht => hbd t ht)
        (convex_Icc _ _)
        ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
      rw [norm_sub_rev] at hmvt
      have hu_sub : u - x m ≤ (q : ℝ) := by linarith [hu.2, hx_succ m]
      calc ‖(x m : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖
          ≤ ‖s‖ * (x m) ^ (-σ - 1) * ‖u - x m‖ := hmvt
        _ = ‖s‖ * (x m) ^ (-σ - 1) * (u - x m) := by rw [Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]
        _ ≤ ‖s‖ * (x m) ^ (-σ - 1) * (q : ℝ) :=
            mul_le_mul_of_nonneg_left hu_sub (by positivity)
        _ = ‖s‖ * (q : ℝ) * (x m) ^ (-σ - 1) := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := x m) (b := x (m + 1))
      (f := fun u : ℝ => (x m : ℂ) ^ (-s) - (u : ℂ) ^ (-s))
      (C := ‖s‖ * (q : ℝ) * (x m) ^ (-σ - 1))
      (fun u hu => hpt u (by
        rw [Set.uIoc_of_le (by rw [hx_succ]; linarith)] at hu
        exact ⟨hu.1.le, hu.2⟩))
    have hlen : |x (m + 1) - x m| = (q : ℝ) := by
      rw [hx_succ, add_sub_cancel_left, abs_of_pos hqpos]
    rw [hlen] at hint_le
    calc (q : ℝ)⁻¹ * ‖∫ u in (x m)..(x (m + 1)), ((x m : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
        ≤ (q : ℝ)⁻¹ * (‖s‖ * (q : ℝ) * (x m) ^ (-σ - 1) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ‖s‖ * (q : ℝ) * (x m) ^ (-σ - 1) := by field_simp [hqpos.ne']
  have hpart : ∀ L : ℕ,
      ‖∑ m ∈ Finset.range L, (((q * (M + m) + r : ℕ) : ℂ) ^ (-s))‖ ≤
        1 / ((q : ℝ) * |T|) + ‖(x L : ℂ) ^ (1 - s)‖ / ((q : ℝ) * |T|) +
        2 * (2 + |T|) / ((q : ℝ) * (M : ℝ)) := by
    intro L
    have htele_int : ∑ m ∈ Finset.range L,
        ((1 / (q : ℂ)) * ∫ u in (x m)..(x (m + 1)), (u : ℂ) ^ (-s)) =
        ((x 0 : ℂ) ^ (1 - s) - (x L : ℂ) ^ (1 - s)) / ((q : ℂ) * (s - 1)) := by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ih, hint_step L]
        have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
        field_simp [hqne, hs1_ne]
        ring
    have hdecomp : ∑ m ∈ Finset.range L, (((q * (M + m) + r : ℕ) : ℂ) ^ (-s)) =
        ((x 0 : ℂ) ^ (1 - s) - (x L : ℂ) ^ (1 - s)) / ((q : ℂ) * (s - 1)) +
        ∑ m ∈ Finset.range L,
          ((x m : ℂ) ^ (-s) - (1 / (q : ℂ)) * ∫ u in (x m)..(x (m + 1)), (u : ℂ) ^ (-s)) := by
      rw [← htele_int, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      have hxcast : ((q * (M + m) + r : ℕ) : ℂ) = (x m : ℂ) := by dsimp [x]; push_cast; ring
      rw [hxcast]; ring
    rw [hdecomp]
    have hmain : ‖((x 0 : ℂ) ^ (1 - s) - (x L : ℂ) ^ (1 - s)) / ((q : ℂ) * (s - 1))‖ ≤
        1 / ((q : ℝ) * |T|) + ‖(x L : ℂ) ^ (1 - s)‖ / ((q : ℝ) * |T|) := by
      rw [norm_div, norm_mul, Complex.norm_natCast]
      have hx0_ge1 : 1 ≤ x 0 := by
        have : (1 : ℝ) ≤ (q : ℝ) * ((M + 0 : ℕ) : ℝ) := by
          have : 1 ≤ q * M := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        linarith [hx_ge 0]
      have hx0_norm : ‖(x 0 : ℂ) ^ (1 - s)‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hx_pos 0)]
        have hre : (1 - s).re = 1 - σ := by simp [s]
        rw [hre]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx0_ge1 (by linarith)
      have hden_ge : (q : ℝ) * |T| ≤ (q : ℝ) * ‖s - 1‖ :=
        mul_le_mul_of_nonneg_left hs1_ge hqpos.le
      calc ‖(x 0 : ℂ) ^ (1 - s) - (x L : ℂ) ^ (1 - s)‖ / ((q : ℝ) * ‖s - 1‖)
          ≤ (‖(x 0 : ℂ) ^ (1 - s)‖ + ‖(x L : ℂ) ^ (1 - s)‖) / ((q : ℝ) * ‖s - 1‖) :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)
        _ ≤ (1 + ‖(x L : ℂ) ^ (1 - s)‖) / ((q : ℝ) * |T|) := by
            calc (‖(x 0 : ℂ) ^ (1 - s)‖ + ‖(x L : ℂ) ^ (1 - s)‖) / ((q : ℝ) * ‖s - 1‖)
                ≤ (1 + ‖(x L : ℂ) ^ (1 - s)‖) / ((q : ℝ) * ‖s - 1‖) := by gcongr
              _ ≤ (1 + ‖(x L : ℂ) ^ (1 - s)‖) / ((q : ℝ) * |T|) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 1 / ((q : ℝ) * |T|) + ‖(x L : ℂ) ^ (1 - s)‖ / ((q : ℝ) * |T|) := add_div _ _ _
    have herr_sum : ∑ m ∈ Finset.range L, ‖s‖ * (q : ℝ) * (x m) ^ (-σ - 1) ≤
        2 * (2 + |T|) / ((q : ℝ) * (M : ℝ)) := by
      have hterm : ∀ m, (x m) ^ (-σ - 1) ≤ 1 / ((q : ℝ) ^ 2 * ((M + m : ℕ) : ℝ) ^ 2) := by
        intro m
        have hqm_pos : (0 : ℝ) < (q : ℝ) * ((M + m : ℕ) : ℝ) := by
          have : 0 < q * (M + m) := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        have hqm_ge1 : (1 : ℝ) ≤ (q : ℝ) * ((M + m : ℕ) : ℝ) := by
          have : 1 ≤ q * (M + m) := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        calc (x m) ^ (-σ - 1) ≤ ((q : ℝ) * ((M + m : ℕ) : ℝ)) ^ (-σ - 1) :=
              Real.rpow_le_rpow_of_nonpos hqm_pos (hx_ge m) (by linarith)
          _ ≤ ((q : ℝ) * ((M + m : ℕ) : ℝ)) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hqm_ge1 (by linarith)
          _ = 1 / ((q : ℝ) ^ 2 * ((M + m : ℕ) : ℝ) ^ 2) := by
              rw [Real.rpow_neg hqm_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast, mul_pow, one_div]
      have hinv_sq : ∑ m ∈ Finset.range L, (1 : ℝ) / ((M + m : ℕ) : ℝ) ^ 2 ≤ 2 / (M : ℝ) := by
        cases L with
        | zero => simp; positivity
        | succ L =>
          rw [Finset.sum_range_succ']
          have hrest : ∑ k ∈ Finset.range L, (1 : ℝ) / ((M + (k + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
            have hle_t : ∀ k ∈ Finset.range L,
                (1 : ℝ) / ((M + (k + 1) : ℕ) : ℝ) ^ 2 ≤
                1 / ((M + k : ℕ) : ℝ) - 1 / ((M + k + 1 : ℕ) : ℝ) := by
              intro k _
              have h1 : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + k)
              have h2 : (0 : ℝ) < ((M + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + k + 1)
              have hcast : ((M + (k + 1) : ℕ) : ℝ) = ((M + k + 1 : ℕ) : ℝ) := by push_cast; ring
              rw [hcast]
              have hdiff : 1 / ((M + k : ℕ) : ℝ) - 1 / ((M + k + 1 : ℕ) : ℝ) =
                  1 / (((M + k : ℕ) : ℝ) * ((M + k + 1 : ℕ) : ℝ)) := by
                have hsub : ((M + k + 1 : ℕ) : ℝ) - ((M + k : ℕ) : ℝ) = 1 := by push_cast; ring
                field_simp [h1.ne', h2.ne']
                linarith
              rw [hdiff]
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith [show ((M + k : ℕ) : ℝ) ≤ ((M + k + 1 : ℕ) : ℝ) by push_cast; linarith])
            have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n,
                (1 / ((M + k : ℕ) : ℝ) - 1 / ((M + k + 1 : ℕ) : ℝ)) =
                1 / (M : ℝ) - 1 / ((M + n : ℕ) : ℝ) := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                rw [Finset.sum_range_succ, ih]
                have hc : ((M + (n + 1) : ℕ) : ℝ) = ((M + n + 1 : ℕ) : ℝ) := by push_cast; ring
                rw [hc]; ring
            calc ∑ k ∈ Finset.range L, (1 : ℝ) / ((M + (k + 1) : ℕ) : ℝ) ^ 2
                ≤ ∑ k ∈ Finset.range L, (1 / ((M + k : ℕ) : ℝ) - 1 / ((M + k + 1 : ℕ) : ℝ)) :=
                  sum_le_sum hle_t
              _ = 1 / (M : ℝ) - 1 / ((M + L : ℕ) : ℝ) := htele L
              _ ≤ 1 / (M : ℝ) := by
                  have : 0 ≤ 1 / ((M + L : ℕ) : ℝ) := by positivity
                  linarith
          have h0 : (1 : ℝ) / ((M + 0 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
            simp only [add_zero]
            have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            exact one_div_le_one_div_of_le hMpos (by nlinarith)
          have h2M : 1 / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
          linarith
      calc ∑ m ∈ Finset.range L, ‖s‖ * (q : ℝ) * (x m) ^ (-σ - 1)
          ≤ ∑ m ∈ Finset.range L, ‖s‖ * (q : ℝ) * (1 / ((q : ℝ) ^ 2 * ((M + m : ℕ) : ℝ) ^ 2)) :=
            sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hterm m) (by positivity)
        _ = (‖s‖ / (q : ℝ)) * ∑ m ∈ Finset.range L, (1 : ℝ) / ((M + m : ℕ) : ℝ) ^ 2 := by
            rw [mul_sum]
            refine sum_congr rfl fun m _ => ?_
            field_simp [hqpos.ne']
        _ ≤ ((2 + |T|) / (q : ℝ)) * (2 / (M : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hs_norm hqpos.le) hinv_sq
              (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * (2 + |T|) / ((q : ℝ) * (M : ℝ)) := by ring
    calc ‖((x 0 : ℂ) ^ (1 - s) - (x L : ℂ) ^ (1 - s)) / ((q : ℂ) * (s - 1)) +
          ∑ m ∈ Finset.range L,
            ((x m : ℂ) ^ (-s) - (1 / (q : ℂ)) * ∫ u in (x m)..(x (m + 1)), (u : ℂ) ^ (-s))‖
        ≤ ‖((x 0 : ℂ) ^ (1 - s) - (x L : ℂ) ^ (1 - s)) / ((q : ℂ) * (s - 1))‖ +
          ‖∑ m ∈ Finset.range L,
            ((x m : ℂ) ^ (-s) - (1 / (q : ℂ)) * ∫ u in (x m)..(x (m + 1)), (u : ℂ) ^ (-s))‖ :=
          norm_add_le _ _
      _ ≤ (1 / ((q : ℝ) * |T|) + ‖(x L : ℂ) ^ (1 - s)‖ / ((q : ℝ) * |T|)) +
          ∑ m ∈ Finset.range L, ‖s‖ * (q : ℝ) * (x m) ^ (-σ - 1) := by
          gcongr
          exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => herr_step m)
      _ ≤ 1 / ((q : ℝ) * |T|) + ‖(x L : ℂ) ^ (1 - s)‖ / ((q : ℝ) * |T|) +
          2 * (2 + |T|) / ((q : ℝ) * (M : ℝ)) := by linarith
  have hsum_m : Summable (fun m : ℕ => (((q * (M + m) + r : ℕ) : ℂ) ^ (-s))) := by
    have hinj : Function.Injective (fun m : ℕ => q * (M + m) + r) := by
      intro m1 m2 h
      have h1 : q * (M + m1) = q * (M + m2) := Nat.add_right_cancel h
      have h2 : M + m1 = M + m2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h1
      omega
    have hcomp := (summable_natCast_cpow (T := T) hσ).comp_injective hinj
    refine hcomp.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [if_neg (by omega : q * (M + m) + r ≠ 0)]
  have htend_sum : Tendsto (fun L : ℕ => ‖∑ m ∈ Finset.range L, (((q * (M + m) + r : ℕ) : ℂ) ^ (-s))‖)
      atTop (𝓝 ‖∑' m : ℕ, (((q * (M + m) + r : ℕ) : ℂ) ^ (-s))‖) :=
    hsum_m.hasSum.tendsto_sum_nat.norm
  have htend_xL : Tendsto (fun L : ℕ => ‖(x L : ℂ) ^ (1 - s)‖) atTop (𝓝 0) := by
    have hrew : (fun L : ℕ => ‖(x L : ℂ) ^ (1 - s)‖) = fun L : ℕ => (x L) ^ (1 - σ) := by
      ext L
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hx_pos L)]
      congr 1; simp [s]
    rw [hrew]
    have hx_top : Tendsto x atTop atTop := by
      refine tendsto_atTop_mono (fun L => hx_ge L) ?_
      have h1 : Tendsto (fun L : ℕ => (M : ℝ) + (L : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (M : ℝ) tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul_atTop hqpos
      refine h2.congr fun L => ?_
      push_cast; ring
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp hx_top |>.congr fun L => by
      simp [show -(σ - 1) = 1 - σ by ring]
  have htend_rhs : Tendsto (fun L : ℕ =>
      1 / ((q : ℝ) * |T|) + ‖(x L : ℂ) ^ (1 - s)‖ / ((q : ℝ) * |T|) +
      2 * (2 + |T|) / ((q : ℝ) * (M : ℝ)))
      atTop (𝓝 (1 / ((q : ℝ) * |T|) + 2 * (2 + |T|) / ((q : ℝ) * (M : ℝ)))) := by
    have h0 : Tendsto (fun L : ℕ => ‖(x L : ℂ) ^ (1 - s)‖ / ((q : ℝ) * |T|)) atTop (𝓝 0) := by
      simpa using htend_xL.div_const ((q : ℝ) * |T|)
    have h1 := ((tendsto_const_nhds (x := 1 / ((q : ℝ) * |T|))).add h0).add
      (tendsto_const_nhds (x := 2 * (2 + |T|) / ((q : ℝ) * (M : ℝ))))
    simpa using h1
  exact le_of_tendsto_of_tendsto htend_sum htend_rhs (Eventually.of_forall hpart)
lemma harmonic_sum_le_log_add_one (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (max 1 (N : ℝ)) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ M =>
      have hIcc : Icc 1 (M + 2) = insert (M + 2) (Icc 1 (M + 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have h1 : max (1 : ℝ) ((M + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ M + 1))
      have h2 : max (1 : ℝ) ((M + 2 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ M + 2))
      rw [h1] at ih
      rw [h2]
      have hlog_step : (1 : ℝ) / ((M + 2 : ℕ) : ℝ) ≤
          Real.log ((M + 2 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have hdiv : ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) = 1 - 1 / ((M + 2 : ℕ) : ℝ) := by
          have hc : ((M + 2 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          field_simp [hpos2.ne']; linarith
        have hlog_le := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        have hneg : Real.log (((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) =
            -Real.log (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg]
        linarith [hdiv, hlog_le]
      linarith
lemma dyadic_ap_weighted_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {q r A : ℕ}, 1 ≤ q → 1 ≤ r → r ≤ q → q ≤ A →
      ∀ {σ T : ℝ}, 1 < σ → 1 ≤ |T| →
      ((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k) ≤ 2 * Real.pi →
      ‖∑ m ∈ Icc 1 A,
        (((q * (A + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
        C * ((((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ vdcA k +
             (A : ℝ) ^ (-vdcC k) * (((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ (-vdcD k)) := by
  obtain ⟨C, hC1, hexp⟩ := exp_sum_ap_bound hk
  refine ⟨C, hC1, ?_⟩
  intro q r A hq hr1 hrq hqA σ T hσ hT1 hlam_bd
  have hA1 : 1 ≤ A := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlam_top : ((k - 1).factorial : ℝ) * |T| * (q : ℝ) ^ k / (2 * Real.pi * ((q : ℝ) * (A : ℝ)) ^ k) ≤ 1 := by
    have hqne : (q : ℝ) ^ k ≠ 0 := by positivity
    have hsimp : ((k - 1).factorial : ℝ) * |T| * (q : ℝ) ^ k / (2 * Real.pi * ((q : ℝ) * (A : ℝ)) ^ k) =
        (((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) / (2 * Real.pi) := by
      rw [mul_pow]; field_simp [hqne]
    rw [hsimp, div_le_one (by positivity)]
    exact hlam_bd
  let c : ℕ → ℂ := fun m => (((q * (A + m) + r : ℕ) : ℂ) ^ (-(Complex.I * (T : ℂ))))
  let w : ℕ → ℝ := fun m => ((q * (A + m) + r : ℕ) : ℝ) ^ (-σ)
  have hrew : ∑ m ∈ Icc 1 A, (((q * (A + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T))) =
      ∑ m ∈ Icc 1 A, c m * (w m : ℂ) := by
    refine sum_congr rfl fun m _ => ?_
    have hpos : (0 : ℝ) < ((q * (A + m) + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q * (A + m) + r)
    dsimp [c, w]
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le, ← Complex.cpow_add _ _ (by exact_mod_cast hpos.ne')]
    congr 1; push_cast; ring
  rw [hrew]
  let B : ℝ := C * (A : ℝ) *
    ((((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ vdcA k +
     (A : ℝ) ^ (-vdcC k) * (((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ (-vdcD k))
  have hB : 0 ≤ B := by
    have : 0 ≤ ((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k) := by positivity
    have : 0 ≤ (((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ vdcA k := Real.rpow_nonneg this _
    have : 0 ≤ (A : ℝ) ^ (-vdcC k) := Real.rpow_nonneg hApos.le _
    have : 0 ≤ (((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ (-vdcD k) := Real.rpow_nonneg (by positivity) _
    positivity
  have habel := abel_sum_decreasing_weight hA1 hB
    (c := c) (w := w)
    (fun m _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun m _ _ => by
      dsimp [w]
      have hpos : (0 : ℝ) < ((q * (A + m) + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q * (A + m) + r)
      have hle : ((q * (A + m) + r : ℕ) : ℝ) ≤ ((q * (A + (m + 1)) + r : ℕ) : ℝ) := by
        exact_mod_cast (by nlinarith : q * (A + m) + r ≤ q * (A + (m + 1)) + r)
      exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith))
    (fun m hm1 hmA => hexp hq hr1 hrq hm1 hqA hmA hT1 hlam_top)
  have hw1 : w 1 ≤ 1 / (A : ℝ) := by
    dsimp [w]
    have hgeA : (A : ℝ) ≤ ((q * (A + 1) + r : ℕ) : ℝ) := by
      have : A ≤ q * (A + 1) + r := by nlinarith
      exact_mod_cast this
    have hge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    calc ((q * (A + 1) + r : ℕ) : ℝ) ^ (-σ)
        ≤ (A : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos hApos hgeA (by linarith)
      _ ≤ (A : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      _ = 1 / (A : ℝ) := by rw [Real.rpow_neg_one, one_div]
  calc ‖∑ m ∈ Icc 1 A, c m * (w m : ℂ)‖
      ≤ w 1 * B := habel
    _ ≤ (1 / (A : ℝ)) * B := mul_le_mul_of_nonneg_right hw1 hB
    _ = C * ((((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ vdcA k +
             (A : ℝ) ^ (-vdcC k) * (((k - 1).factorial : ℝ) * |T| / ((A : ℝ) ^ k)) ^ (-vdcD k)) := by
        dsimp [B]; field_simp [hApos.ne']
lemma dyadic_block_power_saving {k : ℕ} (hk : 2 ≤ k) (q : ℕ) (hq : 1 ≤ q) :
    ∃ (C η T₁ : ℝ), 0 < η ∧ 1 ≤ T₁ ∧ 0 ≤ C ∧
      ∀ {r A : ℕ}, 1 ≤ r → r ≤ q → ∀ {σ T : ℝ}, 1 < σ → T₁ ≤ |T| →
        (if k = 2 then |T| ^ (2 / 3 : ℝ) ≤ (A : ℝ) ∧ (A : ℝ) ≤ |T| ^ (2 : ℝ)
         else |T| ^ (1 / ((k : ℝ) - 1 / 2)) ≤ (A : ℝ) ∧ (A : ℝ) ≤ |T| ^ (1 / ((k : ℝ) - 3 / 2))) →
        ‖∑ m ∈ Icc 1 A, (((q * (A + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
          C * |T| ^ (-η) := by
  obtain ⟨Ck, hCk1, hdyad⟩ := dyadic_ap_weighted_bound hk
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
  have hAk_pos : 0 < vdcA k := vdcA_pos hk
  have hDk_pos : 0 < vdcD k := by unfold vdcD; positivity
  by_cases hk2 : k = 2
  · subst hk2
    let η : ℝ := 1 / 6
    let T₁ : ℝ := max (max ((q : ℝ) ^ 2 + 10) 100) 100
    refine ⟨Ck * 2, η, T₁, by positivity, by dsimp [T₁]; exact le_trans (by norm_num) (le_max_right _ _), by positivity, ?_⟩
    intro r A hr1 hrq σ T hσ hT hA_rng
    simp only [↓reduceIte] at hA_rng
    have hT_ge100 : 100 ≤ |T| := le_trans (by dsimp [T₁]; exact le_max_right _ _) hT
    have hT_gt0 : 0 < |T| := by linarith
    have hT_ge1 : 1 ≤ |T| := by linarith
    have hqA : q ≤ A := by
      have hqR : (q : ℝ) ≤ |T| ^ (2 / 3 : ℝ) := by
        have hq2 : (q : ℝ) ^ 2 ≤ |T| := by
          have : (q : ℝ) ^ 2 + 10 ≤ |T| := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
          linarith
        calc (q : ℝ) = ((q : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]; norm_num
          _ ≤ |T| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hq2 (by norm_num)
          _ ≤ |T| ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
      exact_mod_cast hqR.trans hA_rng.1
    have hApos : (0 : ℝ) < (A : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_gt0 _) hA_rng.1
    have hM_le : ((2 - 1).factorial : ℝ) * |T| / (A : ℝ) ^ 2 ≤ |T| ^ (-(1 / 3 : ℝ)) := by
      have hfac1 : ((2 - 1).factorial : ℝ) = 1 := by norm_num
      rw [hfac1, one_mul]
      have hA2 : |T| ^ (4 / 3 : ℝ) ≤ (A : ℝ) ^ 2 := by
        calc |T| ^ (4 / 3 : ℝ) = (|T| ^ (2 / 3 : ℝ)) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hT_gt0.le]; congr 1; norm_num
          _ ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hA_rng.1 2
      calc |T| / (A : ℝ) ^ 2 ≤ |T| / |T| ^ (4 / 3 : ℝ) :=
            div_le_div_of_nonneg_left hT_gt0.le (by positivity) hA2
        _ = |T| ^ (1 - 4 / 3 : ℝ) := by
            rw [Real.rpow_sub hT_gt0, Real.rpow_one]
        _ = |T| ^ (-(1 / 3 : ℝ)) := by congr 1; norm_num
    have hlam_bd : ((2 - 1).factorial : ℝ) * |T| / (A : ℝ) ^ 2 ≤ 2 * Real.pi := by
      have h1 : |T| ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT_ge1 (by norm_num)
      linarith [Real.pi_gt_three]
    have hres := hdyad hq hr1 hrq hqA hσ hT_ge1 hlam_bd
    have hA2 : vdcA 2 = 1 / 2 := by unfold vdcA; norm_num
    have hC2 : vdcC 2 = 1 := by unfold vdcC; norm_num
    have hD2 : vdcD 2 = 1 / 2 := by unfold vdcD; norm_num
    rw [hA2, hC2, hD2] at hres
    have ht1 : (((2 - 1).factorial : ℝ) * |T| / (A : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ |T| ^ (-η) := by
      calc (((2 - 1).factorial : ℝ) * |T| / (A : ℝ) ^ 2) ^ (1 / 2 : ℝ)
          ≤ (|T| ^ (-(1 / 3 : ℝ))) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hM_le (by norm_num)
        _ = |T| ^ (-η) := by rw [← Real.rpow_mul hT_gt0.le]; congr 1; dsimp [η]; norm_num
    have ht2 : (A : ℝ) ^ (-1 : ℝ) * (((2 - 1).factorial : ℝ) * |T| / (A : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ |T| ^ (-η) := by
      have hfac1 : ((2 - 1).factorial : ℝ) = 1 := by norm_num
      rw [hfac1, one_mul]
      have hsimp : (A : ℝ) ^ (-1 : ℝ) * (|T| / (A : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = |T| ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow hT_gt0.le (by positivity), ← Real.rpow_natCast (A : ℝ) 2,
          ← Real.rpow_mul hApos.le]
        have heq : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
        rw [heq, div_eq_mul_inv, Real.rpow_neg_one, inv_inv]
        field_simp [hApos.ne']
      rw [hsimp]
      exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by dsimp [η]; norm_num)
    calc ‖∑ m ∈ Icc 1 A, (((q * (A + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖
        ≤ Ck * ((((2 - 1).factorial : ℝ) * |T| / (A : ℝ) ^ 2) ^ (1 / 2 : ℝ) +
          (A : ℝ) ^ (-1 : ℝ) * (((2 - 1).factorial : ℝ) * |T| / (A : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) := hres
      _ ≤ Ck * (|T| ^ (-η) + |T| ^ (-η)) := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
      _ = Ck * 2 * |T| ^ (-η) := by ring
  · have hk3 : 3 ≤ k := by omega
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    let e1 : ℝ := 1 / (2 * (k : ℝ) - 1)
    let e2 : ℝ := 1 / (2 * (k : ℝ) - 3)
    have he1_pos : 0 < e1 := by
      dsimp [e1]; have : 0 < 2 * (k : ℝ) - 1 := by linarith
      positivity
    have he2_pos : 0 < e2 := by
      dsimp [e2]; have : 0 < 2 * (k : ℝ) - 3 := by linarith
      positivity
    let η : ℝ := min (e1 * vdcA k) (e2 * vdcD k)
    have hη_pos : 0 < η := lt_min (mul_pos he1_pos hAk_pos) (mul_pos he2_pos hDk_pos)
    let T₁ : ℝ := max (max ((q : ℝ) ^ k + 10) (((k - 1).factorial : ℝ) ^ (2 * k) + 10)) 100
    refine ⟨Ck * (((k - 1).factorial : ℝ) ^ vdcA k + ((k - 1).factorial : ℝ) ^ (-vdcD k)),
      η, T₁, hη_pos, by dsimp [T₁]; exact le_trans (by norm_num) (le_max_right _ _), by positivity, ?_⟩
    intro r A hr1 hrq σ T hσ hT hA_rng
    rw [if_neg hk2] at hA_rng
    have hT_ge100 : 100 ≤ |T| := le_trans (le_max_right _ _) hT
    have hT_gt0 : 0 < |T| := by linarith
    have hT_ge1 : 1 ≤ |T| := by linarith
    have hqA : q ≤ A := by
      have hqk : (q : ℝ) ^ k ≤ |T| := by
        have : (q : ℝ) ^ k + 10 ≤ |T| := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
        linarith
      have hqR : (q : ℝ) ≤ |T| ^ (1 / ((k : ℝ) - 1 / 2)) := by
        calc (q : ℝ) = ((q : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
              have hkne : (k : ℝ) ≠ 0 := by linarith
              rw [mul_one_div_cancel hkne, Real.rpow_one]
          _ ≤ |T| ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by positivity) hqk (by positivity)
          _ ≤ |T| ^ (1 / ((k : ℝ) - 1 / 2)) :=
              Real.rpow_le_rpow_of_exponent_le hT_ge1 (one_div_le_one_div_of_le (by linarith) (by linarith))
      exact_mod_cast hqR.trans hA_rng.1
    have hApos : (0 : ℝ) < (A : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_gt0 _) hA_rng.1
    have hT_div_Ak : |T| / (A : ℝ) ^ k ≤ |T| ^ (-e1) := by
      have hAk : |T| ^ ((k : ℝ) / ((k : ℝ) - 1 / 2)) ≤ (A : ℝ) ^ k := by
        calc |T| ^ ((k : ℝ) / ((k : ℝ) - 1 / 2))
            = (|T| ^ (1 / ((k : ℝ) - 1 / 2))) ^ (k : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hT_gt0.le]; congr 1; ring
          _ ≤ (A : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hA_rng.1 k
      have hexp1 : 1 - (k : ℝ) / ((k : ℝ) - 1 / 2) = -e1 := by
        dsimp [e1]
        have h1 : (k : ℝ) - 1 / 2 ≠ 0 := by linarith
        have h2 : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
        have hlhs : 1 - (k : ℝ) / ((k : ℝ) - 1 / 2) = (-1 / 2) / ((k : ℝ) - 1 / 2) := by
          rw [eq_div_iff h1, sub_mul, one_mul, div_mul_cancel₀ _ h1]; ring
        rw [hlhs, ← neg_div, div_eq_div_iff h1 h2]; ring
      calc |T| / (A : ℝ) ^ k ≤ |T| / |T| ^ ((k : ℝ) / ((k : ℝ) - 1 / 2)) :=
            div_le_div_of_nonneg_left hT_gt0.le (by positivity) hAk
        _ = |T| ^ (1 - (k : ℝ) / ((k : ℝ) - 1 / 2)) := by
            rw [Real.rpow_sub hT_gt0, Real.rpow_one]
        _ = |T| ^ (-e1) := by rw [hexp1]
    have hlam_bd : ((k - 1).factorial : ℝ) * |T| / (A : ℝ) ^ k ≤ 2 * Real.pi := by
      have hfac_le : ((k - 1).factorial : ℝ) ≤ |T| ^ e1 := by
        have hfk : ((k - 1).factorial : ℝ) ^ (2 * k) ≤ |T| := by
          have : ((k - 1).factorial : ℝ) ^ (2 * k) + 10 ≤ |T| :=
            le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
          linarith
        calc ((k - 1).factorial : ℝ)
            = (((k - 1).factorial : ℝ) ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hfac_pos.le]
              have hne : 2 * (k : ℝ) ≠ 0 := by linarith
              have hc : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
              rw [hc, mul_one_div_cancel hne, Real.rpow_one]
          _ ≤ |T| ^ (1 / (2 * (k : ℝ))) := Real.rpow_le_rpow (by positivity) hfk (by positivity)
          _ ≤ |T| ^ e1 := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by
              dsimp [e1]; exact one_div_le_one_div_of_le (by linarith) (by linarith))
      calc ((k - 1).factorial : ℝ) * |T| / (A : ℝ) ^ k
          = ((k - 1).factorial : ℝ) * (|T| / (A : ℝ) ^ k) := by ring
        _ ≤ |T| ^ e1 * |T| ^ (-e1) :=
            mul_le_mul hfac_le hT_div_Ak (by positivity) (by positivity)
        _ = 1 := by rw [← Real.rpow_add hT_gt0, add_neg_cancel, Real.rpow_zero]
        _ ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hres := hdyad hq hr1 hrq hqA hσ hT_ge1 hlam_bd
    have ht1 : (((k - 1).factorial : ℝ) * |T| / (A : ℝ) ^ k) ^ vdcA k ≤
        ((k - 1).factorial : ℝ) ^ vdcA k * |T| ^ (-η) := by
      have hrew : ((k - 1).factorial : ℝ) * |T| / (A : ℝ) ^ k =
          ((k - 1).factorial : ℝ) * (|T| / (A : ℝ) ^ k) := by ring
      rw [hrew, Real.mul_rpow hfac_pos.le (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hfac_pos.le _)
      calc (|T| / (A : ℝ) ^ k) ^ vdcA k ≤ (|T| ^ (-e1)) ^ vdcA k :=
            Real.rpow_le_rpow (by positivity) hT_div_Ak hAk_pos.le
        _ = |T| ^ (-(e1 * vdcA k)) := by rw [← Real.rpow_mul hT_gt0.le]; congr 1; ring
        _ ≤ |T| ^ (-η) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by
            have : η ≤ e1 * vdcA k := min_le_left _ _
            linarith)
    have ht2 : (A : ℝ) ^ (-vdcC k) * (((k - 1).factorial : ℝ) * |T| / (A : ℝ) ^ k) ^ (-vdcD k) ≤
        ((k - 1).factorial : ℝ) ^ (-vdcD k) * |T| ^ (-η) := by
      have hrew : ((k - 1).factorial : ℝ) * |T| / (A : ℝ) ^ k =
          ((k - 1).factorial : ℝ) * (|T| / (A : ℝ) ^ k) := by ring
      rw [hrew, Real.mul_rpow hfac_pos.le (by positivity)]
      have hC_eq : vdcC k = 2 * vdcD k := by
        unfold vdcC vdcD
        have hsub : k - 1 = (k - 2) + 1 := by omega
        rw [hsub, pow_succ]; field_simp
      have hsimp : (A : ℝ) ^ (-vdcC k) * (|T| / (A : ℝ) ^ k) ^ (-vdcD k) =
          ((A : ℝ) ^ (k - 2) / |T|) ^ vdcD k := by
        rw [hC_eq, Real.div_rpow hT_gt0.le (by positivity),
          Real.div_rpow (by positivity) hT_gt0.le,
          ← Real.rpow_natCast (A : ℝ) k, ← Real.rpow_natCast (A : ℝ) (k - 2),
          ← Real.rpow_mul hApos.le, ← Real.rpow_mul hApos.le]
        have hkm2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
        rw [hkm2, div_eq_mul_inv, div_eq_mul_inv, Real.rpow_neg hT_gt0.le]
        have hA_inv : ((A : ℝ) ^ ((k : ℝ) * -vdcD k))⁻¹ = (A : ℝ) ^ ((k : ℝ) * vdcD k) := by
          rw [mul_neg, Real.rpow_neg hApos.le, inv_inv]
        rw [hA_inv]
        have hexp : (A : ℝ) ^ (-(2 * vdcD k)) * (A : ℝ) ^ ((k : ℝ) * vdcD k) =
            (A : ℝ) ^ (((k : ℝ) - 2) * vdcD k) := by
          rw [← Real.rpow_add hApos]; congr 1; ring
        calc (A : ℝ) ^ (-(2 * vdcD k)) * ((|T| ^ vdcD k)⁻¹ * (A : ℝ) ^ ((k : ℝ) * vdcD k))
            = ((A : ℝ) ^ (-(2 * vdcD k)) * (A : ℝ) ^ ((k : ℝ) * vdcD k)) * (|T| ^ vdcD k)⁻¹ := by ring
          _ = (A : ℝ) ^ (((k : ℝ) - 2) * vdcD k) * (|T| ^ vdcD k)⁻¹ := by rw [hexp]
      have hratio : (A : ℝ) ^ (k - 2) / |T| ≤ |T| ^ (-e2) := by
        have hAkm2 : (A : ℝ) ^ (k - 2) ≤ |T| ^ (((k : ℝ) - 2) / ((k : ℝ) - 3 / 2)) := by
          have hkm2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
          calc (A : ℝ) ^ (k - 2) ≤ (|T| ^ (1 / ((k : ℝ) - 3 / 2))) ^ (k - 2) :=
                pow_le_pow_left₀ hApos.le hA_rng.2 (k - 2)
            _ = |T| ^ (((k : ℝ) - 2) / ((k : ℝ) - 3 / 2)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hT_gt0.le, hkm2]; congr 1; ring
        have hexp2 : ((k : ℝ) - 2) / ((k : ℝ) - 3 / 2) - 1 = -e2 := by
          dsimp [e2]
          have h1 : (k : ℝ) - 3 / 2 ≠ 0 := by linarith
          have h2 : 2 * (k : ℝ) - 3 ≠ 0 := by linarith
          have hlhs : ((k : ℝ) - 2) / ((k : ℝ) - 3 / 2) - 1 = (-1 / 2) / ((k : ℝ) - 3 / 2) := by
            rw [eq_div_iff h1, sub_mul, one_mul, div_mul_cancel₀ _ h1]; ring
          rw [hlhs, ← neg_div, div_eq_div_iff h1 h2]; ring
        calc (A : ℝ) ^ (k - 2) / |T| ≤ |T| ^ (((k : ℝ) - 2) / ((k : ℝ) - 3 / 2)) / |T| :=
              div_le_div_of_nonneg_right hAkm2 hT_gt0.le
          _ = |T| ^ (((k : ℝ) - 2) / ((k : ℝ) - 3 / 2) - 1) := by
              rw [Real.rpow_sub hT_gt0, Real.rpow_one]
          _ = |T| ^ (-e2) := by rw [hexp2]
      calc (A : ℝ) ^ (-vdcC k) * (((k - 1).factorial : ℝ) ^ (-vdcD k) * (|T| / (A : ℝ) ^ k) ^ (-vdcD k))
          = ((k - 1).factorial : ℝ) ^ (-vdcD k) * ((A : ℝ) ^ (-vdcC k) * (|T| / (A : ℝ) ^ k) ^ (-vdcD k)) := by ring
        _ = ((k - 1).factorial : ℝ) ^ (-vdcD k) * ((A : ℝ) ^ (k - 2) / |T|) ^ vdcD k := by rw [hsimp]
        _ ≤ ((k - 1).factorial : ℝ) ^ (-vdcD k) * (|T| ^ (-e2)) ^ vdcD k :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio hDk_pos.le) (by positivity)
        _ = ((k - 1).factorial : ℝ) ^ (-vdcD k) * |T| ^ (-(e2 * vdcD k)) := by
            rw [← Real.rpow_mul hT_gt0.le]; congr 2; ring
        _ ≤ ((k - 1).factorial : ℝ) ^ (-vdcD k) * |T| ^ (-η) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by
              have : η ≤ e2 * vdcD k := min_le_right _ _
              linarith)) (by positivity)
    calc ‖∑ m ∈ Icc 1 A, (((q * (A + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖
        ≤ Ck * ((((k - 1).factorial : ℝ) * |T| / (A : ℝ) ^ k) ^ vdcA k +
          (A : ℝ) ^ (-vdcC k) * (((k - 1).factorial : ℝ) * |T| / (A : ℝ) ^ k) ^ (-vdcD k)) := hres
      _ ≤ Ck * (((k - 1).factorial : ℝ) ^ vdcA k * |T| ^ (-η) +
          ((k - 1).factorial : ℝ) ^ (-vdcD k) * |T| ^ (-η)) :=
          mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
      _ = Ck * (((k - 1).factorial : ℝ) ^ vdcA k + ((k - 1).factorial : ℝ) ^ (-vdcD k)) * |T| ^ (-η) := by ring
private lemma sum_Icc_pow_two_dyadic (J0 J1 : ℕ) (hJ : J0 ≤ J1) (g : ℕ → ℂ) :
    ∑ u ∈ Icc (2 ^ J0 + 1) (2 ^ J1), g u =
      ∑ j ∈ Ico J0 J1, ∑ m ∈ Icc 1 (2 ^ j), g (2 ^ j + m) := by
  induction J1, hJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    have hIco : Ico J0 (J + 1) = insert J (Ico J0 J) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    rw [hIco, sum_insert (by simp)]
    have hIcc : Icc (2 ^ J0 + 1) (2 ^ (J + 1)) =
        Icc (2 ^ J0 + 1) (2 ^ J) ∪ Icc (2 ^ J + 1) (2 ^ (J + 1)) := by
      ext u; simp only [mem_Icc, mem_union]
      have : 2 ^ J0 ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ
      omega
    have hdisj : Disjoint (Icc (2 ^ J0 + 1) (2 ^ J)) (Icc (2 ^ J + 1) (2 ^ (J + 1))) := by
      rw [disjoint_left]; intro u h1 h2
      simp only [mem_Icc] at h1 h2; omega
    rw [hIcc, sum_union hdisj, ih, add_comm]
    congr 1
    refine Finset.sum_bij (fun u _ => u - 2 ^ J) ?_ ?_ ?_ ?_
    · intro u hu; rw [mem_Icc] at hu ⊢; rw [pow_succ] at hu; omega
    · intro u1 hu1 u2 hu2 heq; rw [mem_Icc] at hu1 hu2; omega
    · intro m hm; rw [mem_Icc] at hm
      refine ⟨2 ^ J + m, mem_Icc.mpr ⟨by omega, by rw [pow_succ]; omega⟩, by omega⟩
    · intro u hu; rw [mem_Icc] at hu
      have : 2 ^ J + (u - 2 ^ J) = u := by omega
      rw [this]
private lemma sum_Icc_ap_split {q A0 A1 : ℕ} (hq : 1 ≤ q) (hA : A0 ≤ A1) (f : ℕ → ℂ) :
    ∑ n ∈ Icc (q * (A0 + 1) + 1) (q * (A1 + 1)), f n =
      ∑ r ∈ Icc 1 q, ∑ u ∈ Icc (A0 + 1) A1, f (q * u + r) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun n _ => (if n % q = 0 then q else n % q, (n - 1) / q)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_Icc] at hn
    rw [Finset.mem_product, mem_Icc, mem_Icc]
    have hmod_lt : n % q < q := Nat.mod_lt n (by omega)
    have hdiv_lo : A0 + 1 ≤ (n - 1) / q := by
      rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
    have hdiv_hi : (n - 1) / q ≤ A1 := by
      have : (n - 1) / q < A1 + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]; omega
      omega
    refine ⟨⟨?_, ?_⟩, hdiv_lo, hdiv_hi⟩ <;> split_ifs <;> omega
  · intro n1 hn1 n2 hn2 heq
    rw [mem_Icc] at hn1 hn2
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    have hrec : ∀ n, 1 ≤ n → n = q * ((n - 1) / q) + (if n % q = 0 then q else n % q) := by
      intro n hn
      have hd := Nat.div_add_mod (n - 1) q
      have hlt : (n - 1) % q < q := Nat.mod_lt _ (by omega)
      have hn_eq : n = q * ((n - 1) / q) + ((n - 1) % q + 1) := by omega
      by_cases hc : (n - 1) % q + 1 = q
      · have hqdiv : n % q = 0 := by
          have : n = q * ((n - 1) / q + 1) := by nlinarith
          rw [this, Nat.mul_mod_right]
        rw [if_pos hqdiv]; nlinarith
      · have hqmod : n % q = (n - 1) % q + 1 := by
          conv_lhs => rw [hn_eq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [if_neg (by omega), hqmod]; exact hn_eq
    have hn1_pos : 1 ≤ n1 := by omega
    have hn2_pos : 1 ≤ n2 := by omega
    rw [hrec n1 hn1_pos, hrec n2 hn2_pos, h1, h2]
  · intro p hp
    rw [Finset.mem_product, mem_Icc, mem_Icc] at hp
    refine ⟨q * p.2 + p.1, mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
    apply Prod.ext
    · dsimp only
      by_cases hc : p.1 = q
      · have hm : (q * p.2 + p.1) % q = 0 := by
          rw [hc, show q * p.2 + q = q * (p.2 + 1) by ring, Nat.mul_mod_right]
        rw [if_pos hm, hc]
      · have hm : (q * p.2 + p.1) % q = p.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [if_neg (by omega), hm]
    · dsimp only
      have hsub : q * p.2 + p.1 - 1 = q * p.2 + (p.1 - 1) := by omega
      rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  · intro n hn
    rw [mem_Icc] at hn
    dsimp only
    congr 1
    have hd := Nat.div_add_mod (n - 1) q
    have hlt : (n - 1) % q < q := Nat.mod_lt _ (by omega)
    have hn_eq : n = q * ((n - 1) / q) + ((n - 1) % q + 1) := by omega
    by_cases hc : (n - 1) % q + 1 = q
    · have hqdiv : n % q = 0 := by
        have : n = q * ((n - 1) / q + 1) := by nlinarith
        rw [this, Nat.mul_mod_right]
      rw [if_pos hqdiv]; nlinarith
    · have hqmod : n % q = (n - 1) % q + 1 := by
        conv_lhs => rw [hn_eq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg (by omega), hqmod]; exact hn_eq
private lemma norm_dirichletL_sigma_gt_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ T : ℝ} (hσ2 : 2 < σ) :
    ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else χ (n : ZMod q) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤ 2 := by
  have hσ : 1 < σ := by linarith
  have hsum2 : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
    refine h1.congr fun n => ?_
    by_cases hn : n = 0 <;> simp [hn]
  have htsum_le : ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else χ (n : ZMod q) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ) := by
    calc ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else χ (n : ZMod q) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖
        ≤ ∑' n : ℕ, ‖if n = 0 then (0 : ℂ) else χ (n : ZMod q) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖ :=
          norm_tsum_le_tsum_norm (summable_dirichlet_cpow χ hσ).norm
      _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ) := by
          refine Summable.tsum_le_tsum (fun n => ?_) (summable_dirichlet_cpow χ hσ).norm hsum2
          by_cases hn : n = 0
          · simp [hn]
          · rw [if_neg hn, if_neg hn, norm_mul, cpow_norm_natCast (by omega)]
            have hpow : (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
            exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (dirichlet_norm_le_one χ (n : ZMod q))).trans hpow
  have h2_le : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ)) ≤ 2 := by
    refine le_of_tendsto hsum2.hasSum.tendsto_sum_nat (Eventually.of_forall fun L => ?_)
    cases L with
    | zero => simp
    | succ L =>
      cases L with
      | zero => simp
      | succ L =>
        have h1 : ∑ n ∈ Finset.range (L + 2), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ)) =
            1 + ∑ k ∈ Finset.range L, ((k + 2 : ℕ) : ℝ) ^ (-2 : ℝ) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          rw [if_pos rfl, add_zero, if_neg (by omega), Nat.cast_one, Real.one_rpow, add_comm]
          congr 1
        rw [h1]
        have htele : ∑ k ∈ Finset.range L, ((k + 2 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 1 := by
          have hstep : ∀ k ∈ Finset.range L,
              ((k + 2 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
            intro k _
            have h1' : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have h2' : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
            have hpow : ((k + 2 : ℕ) : ℝ) ^ (-2 : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
              rw [Real.rpow_neg h2'.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
            rw [hpow]
            have hd : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
                1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
              have hsub : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
              field_simp [h1'.ne', h2'.ne']; linarith
            rw [hd]
            exact one_div_le_one_div_of_le (by positivity)
              (by nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by push_cast; linarith])
          have ht : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
              1 - 1 / ((n + 1 : ℕ) : ℝ) := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, ih]
              have hc : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
              rw [hc]; ring
          calc ∑ k ∈ Finset.range L, ((k + 2 : ℕ) : ℝ) ^ (-2 : ℝ)
              ≤ ∑ k ∈ Finset.range L, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := sum_le_sum hstep
            _ = 1 - 1 / ((L + 1 : ℕ) : ℝ) := ht L
            _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / ((L + 1 : ℕ) : ℝ) by positivity]
        linarith
  exact htsum_le.trans h2_le
private lemma norm_dirichletL_tail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {A1 : ℕ} {σ T : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT_ge1 : 1 ≤ |T|)
    (hA1_ge_T2 : |T| ^ (2 : ℝ) ≤ (A1 : ℝ)) :
    ‖∑' k : ℕ, (if q * (A1 + 1) + 1 + k = 0 then (0 : ℂ) else
      χ ((q * (A1 + 1) + 1 + k : ℕ) : ZMod q) *
        (((q * (A1 + 1) + 1 + k : ℕ) : ℂ) ^ (-(σ + Complex.I * T))))‖ ≤ 10 * (q : ℝ) := by
  have hq : 1 ≤ q := NeZero.one_le
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let f : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else χ (n : ZMod q) * ((n : ℂ) ^ (-(σ + Complex.I * T)))
  have hf_sum : Summable f := summable_dirichlet_cpow χ hσ
  have hsum_k : Summable (fun k : ℕ => f (q * (A1 + 1) + 1 + k)) :=
    hf_sum.comp_injective (fun k1 k2 h => by omega)
  have hsum_r : ∀ r ∈ Icc 1 q,
      Summable (fun m : ℕ => (((q * (A1 + 1 + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))) := by
    intro r hr
    rw [mem_Icc] at hr
    have hinj : Function.Injective (fun m : ℕ => q * (A1 + 1 + m) + r) := by
      intro m1 m2 h
      have h1 : q * (A1 + 1 + m1) = q * (A1 + 1 + m2) := Nat.add_right_cancel h
      have h2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h1
      omega
    refine (summable_natCast_cpow (T := T) hσ).comp_injective hinj |>.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [if_neg (by omega : q * (A1 + 1 + m) + r ≠ 0)]
  have htail_eq : ∑' k : ℕ, f (q * (A1 + 1) + 1 + k) =
      ∑ r ∈ Icc 1 q, χ (r : ZMod q) *
        ∑' m : ℕ, (((q * (A1 + 1 + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T))) := by
    have hpart_eq : ∀ L : ℕ,
        ∑ k ∈ Finset.range (q * L), f (q * (A1 + 1) + 1 + k) =
        ∑ r ∈ Icc 1 q, χ (r : ZMod q) *
          ∑ m ∈ Finset.range L, (((q * (A1 + 1 + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T))) := by
      intro L
      have h1 : ∑ r ∈ Icc 1 q, χ (r : ZMod q) *
            ∑ m ∈ Finset.range L, (((q * (A1 + 1 + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T))) =
          ∑ r ∈ Icc 1 q, ∑ m ∈ Finset.range L, f (q * (A1 + 1 + m) + r) := by
        refine sum_congr rfl fun r hr => ?_
        rw [mem_Icc] at hr
        rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        dsimp [f]
        rw [if_neg (by omega : q * (A1 + 1 + m) + r ≠ 0)]
        have hmod : ((q * (A1 + 1 + m) + r : ℕ) : ZMod q) = (r : ZMod q) := by push_cast; simp
        rw [hmod]
      rw [h1, ← Finset.sum_product']
      refine Finset.sum_bij (fun k _ => (k % q + 1, k / q)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [mem_range] at hk
        rw [Finset.mem_product, mem_Icc, mem_range]
        have hmod : k % q < q := Nat.mod_lt k (by omega)
        have hdiv : k / q < L := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hk)
        exact ⟨⟨by omega, by omega⟩, hdiv⟩
      · intro k1 _ k2 _ heq
        have h1' := congrArg Prod.fst heq
        have h2' := congrArg Prod.snd heq
        dsimp only at h1' h2'
        have hd1 := Nat.div_add_mod k1 q
        have hd2 := Nat.div_add_mod k2 q
        nlinarith
      · intro p hp
        rw [Finset.mem_product, mem_Icc, mem_range] at hp
        have hlt_qL : q * p.2 + (p.1 - 1) < q * L := by
          have hle : q * (p.2 + 1) ≤ q * L := Nat.mul_le_mul_left q hp.2
          have hmul : q * (p.2 + 1) = q * p.2 + q := by ring
          omega
        refine ⟨q * p.2 + (p.1 - 1), mem_range.mpr hlt_qL, ?_⟩
        apply Prod.ext
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        · dsimp only
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      · intro k _
        dsimp only
        congr 1
        have hd := Nat.div_add_mod k q
        nlinarith
    have ht1 : Tendsto (fun L : ℕ => ∑ k ∈ Finset.range (q * L), f (q * (A1 + 1) + 1 + k))
        atTop (𝓝 (∑' k : ℕ, f (q * (A1 + 1) + 1 + k))) := by
      have hmul_top : Tendsto (fun L : ℕ => q * L) atTop atTop :=
        tendsto_atTop_mono (fun L => by nlinarith : ∀ L, L ≤ q * L) tendsto_id
      exact hsum_k.hasSum.tendsto_sum_nat.comp hmul_top
    have ht2 : Tendsto (fun L : ℕ => ∑ r ∈ Icc 1 q, χ (r : ZMod q) *
          ∑ m ∈ Finset.range L, (((q * (A1 + 1 + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T))))
        atTop (𝓝 (∑ r ∈ Icc 1 q, χ (r : ZMod q) *
          ∑' m : ℕ, (((q * (A1 + 1 + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T))))) := by
      refine tendsto_finset_sum _ fun r hr => ?_
      exact tendsto_const_nhds.mul (hsum_r r hr).hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique (ht1.congr hpart_eq) ht2
  change ‖∑' k : ℕ, f (q * (A1 + 1) + 1 + k)‖ ≤ 10 * (q : ℝ)
  rw [htail_eq]
  calc ‖∑ r ∈ Icc 1 q, χ (r : ZMod q) *
          ∑' m : ℕ, (((q * (A1 + 1 + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖
      ≤ ∑ r ∈ Icc 1 q, ‖χ (r : ZMod q) *
          ∑' m : ℕ, (((q * (A1 + 1 + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Icc 1 q,
          (1 / ((q : ℝ) * |T|) + 2 * (2 + |T|) / ((q : ℝ) * ((A1 + 1 : ℕ) : ℝ))) := by
        refine sum_le_sum fun r hr => ?_
        rw [mem_Icc] at hr
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (dirichlet_norm_le_one χ (r : ZMod q))).trans
          (tail_ap_bound hq hr.1 hr.2 (by omega : 1 ≤ A1 + 1) hσ hσ2 hT_ge1)
    _ = (q : ℝ) * (1 / ((q : ℝ) * |T|) + 2 * (2 + |T|) / ((q : ℝ) * ((A1 + 1 : ℕ) : ℝ))) := by
        simp [Nat.card_Icc, show q + 1 - 1 = q by omega]; ring
    _ ≤ 10 * (q : ℝ) := by
        have h1 : 1 / ((q : ℝ) * |T|) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith
        have hA1_ge_T : |T| ≤ ((A1 + 1 : ℕ) : ℝ) := by
          have hT2 : |T| ≤ |T| ^ (2 : ℝ) := by
            have : |T| ≤ |T| * |T| := by nlinarith
            simpa [Real.rpow_two, sq] using this
          have : (A1 : ℝ) ≤ ((A1 + 1 : ℕ) : ℝ) := by push_cast; linarith
          linarith [hT2, hA1_ge_T2]
        have h2 : 2 * (2 + |T|) / ((q : ℝ) * ((A1 + 1 : ℕ) : ℝ)) ≤ 6 := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith
        nlinarith
theorem norm_dirichletL_le_div_K {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : ℕ) (hK : 3 ≤ K) :
    ∃ C T₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ C ∧
      ∀ (σ T : ℝ), 1 < σ → T₀ ≤ |T| →
        ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else χ (n : ZMod q) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
          (2 / (K : ℝ)) * Real.log |T| + C := by
  have hq : 1 ≤ q := NeZero.one_le
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hreg : ∀ k ∈ Icc 2 K,
      ∃ (C η T₁ : ℝ), 0 < η ∧ 1 ≤ T₁ ∧ 0 ≤ C ∧
        ∀ {r A : ℕ}, 1 ≤ r → r ≤ q → ∀ {σ T : ℝ}, 1 < σ → T₁ ≤ |T| →
          (if k = 2 then |T| ^ (2 / 3 : ℝ) ≤ (A : ℝ) ∧ (A : ℝ) ≤ |T| ^ (2 : ℝ)
           else |T| ^ (1 / ((k : ℝ) - 1 / 2)) ≤ (A : ℝ) ∧ (A : ℝ) ≤ |T| ^ (1 / ((k : ℝ) - 3 / 2))) →
          ‖∑ m ∈ Icc 1 A, (((q * (A + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
            C * |T| ^ (-η) := fun k hk => dyadic_block_power_saving (mem_Icc.mp hk).1 q hq
  choose Cf ηf Tf hηf hTf hCf hbd_f using hreg
  let S_k := Icc 2 K
  have hSk_ne : S_k.Nonempty := ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let ηmin : ℝ := S_k.inf' hSk_ne (fun k => if hk : k ∈ S_k then ηf k hk else 1)
  have hηmin_pos : 0 < ηmin := by
    dsimp [ηmin]; rw [Finset.lt_inf'_iff]; intro k hk; simp only [hk, ↓reduceDIte]; exact hηf k hk
  let Cmax : ℝ := ∑ k ∈ S_k, if hk : k ∈ S_k then Cf k hk else 0
  have hCmax_nn : 0 ≤ Cmax := sum_nonneg fun k hk => by simp only [hk, ↓reduceDIte]; exact hCf k hk
  let Tmax : ℝ := max (max (100 * (q : ℝ) + 100) (∑ k ∈ S_k, if hk : k ∈ S_k then Tf k hk else 0))
    ((4 * (q : ℝ) * (Cmax + 1) / ηmin + 10) ^ (2 / ηmin) + 100)
  let T₀ : ℝ := max Tmax (Real.exp ((4 * (K : ℝ)) * (Real.log (q : ℝ) + 2)))
  refine ⟨10 * (q : ℝ) + Real.log (q : ℝ) + 20, T₀, ?_, by positivity, ?_⟩
  · have : 100 ≤ Tmax := le_trans (le_trans (by linarith) (le_max_left _ _)) (le_max_left _ _)
    exact le_trans (by norm_num) (le_trans this (le_max_left _ _))
  intro σ T hσ hT
  have hT_ge100 : 100 ≤ |T| := by
    have : 100 ≤ Tmax := le_trans (le_trans (by linarith) (le_max_left _ _)) (le_max_left _ _)
    exact le_trans this (le_trans (le_max_left _ _) hT)
  have hT_gt0 : 0 < |T| := by linarith
  have hT_ge1 : 1 ≤ |T| := by linarith
  by_cases hσ2 : σ ≤ 2
  swap
  · push Not at hσ2
    have h2 := norm_dirichletL_sigma_gt_two χ (T := T) hσ2
    have hlog_nn : 0 ≤ (2 / (K : ℝ)) * Real.log |T| := mul_nonneg (by positivity) (Real.log_nonneg hT_ge1)
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    linarith
  let X0 : ℝ := |T| ^ (1 / ((K : ℝ) - 1 / 2))
  let J0 : ℕ := Nat.clog 2 ⌈X0⌉₊
  let A0 : ℕ := 2 ^ J0
  let J1 : ℕ := max J0 (Nat.clog 2 ⌈|T| ^ (2 : ℝ)⌉₊)
  let A1 : ℕ := 2 ^ J1
  have hKR : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hX0_pos : 0 < X0 := Real.rpow_pos_of_pos hT_gt0 _
  have hX0_ge2 : 2 ≤ X0 := by
    have hlogT : 4 * (K : ℝ) * (Real.log (q : ℝ) + 2) ≤ Real.log |T| := by
      have h1 : Real.exp (4 * (K : ℝ) * (Real.log (q : ℝ) + 2)) ≤ |T| := le_trans (le_max_right _ _) hT
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    have hlogX0 : Real.log 2 ≤ Real.log X0 := by
      dsimp [X0]; rw [Real.log_rpow hT_gt0]
      have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h2 : (K : ℝ) - 1 / 2 ≤ 4 * (K : ℝ) * (Real.log (q : ℝ) + 2) := by nlinarith
      have h3 : (1 : ℝ) ≤ (1 / ((K : ℝ) - 1 / 2)) * Real.log |T| := by
        rw [one_div_mul_eq_div, one_le_div (by linarith)]; linarith
      linarith
    exact (Real.log_le_log_iff (by norm_num) hX0_pos).mp hlogX0
  have hJ0_le_J1 : J0 ≤ J1 := le_max_left _ _
  have hA0_le_A1 : A0 ≤ A1 := Nat.pow_le_pow_right (by norm_num) hJ0_le_J1
  have hA0_ge_X0 : X0 ≤ (A0 : ℝ) := by
    have h1 : ⌈X0⌉₊ ≤ 2 ^ J0 := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil X0).trans (by exact_mod_cast h1)
  have hA0_le : (A0 : ℝ) ≤ 2 * X0 + 2 := by
    by_cases hJ0 : J0 = 0
    · simp only [A0, hJ0, pow_zero, Nat.cast_one]; linarith
    · have hlt : 2 ^ (J0 - 1) < ⌈X0⌉₊ := Nat.pow_pred_clog_lt_self (by norm_num) (by
        have : (2 : ℝ) ≤ (⌈X0⌉₊ : ℝ) := hX0_ge2.trans (Nat.le_ceil X0)
        have : 2 ≤ ⌈X0⌉₊ := by exact_mod_cast this
        omega)
      have hltR : ((2 ^ (J0 - 1) : ℕ) : ℝ) < X0 := by exact_mod_cast Nat.lt_ceil.mp hlt
      have hpow : (A0 : ℝ) = 2 * ((2 ^ (J0 - 1) : ℕ) : ℝ) := by
        dsimp [A0]
        have : 2 ^ J0 = 2 * 2 ^ (J0 - 1) := by
          cases hJ : J0 with
          | zero => omega
          | succ m => simp [pow_succ, mul_comm]
        exact_mod_cast this
      linarith
  have hA1_ge_T2 : |T| ^ (2 : ℝ) ≤ (A1 : ℝ) := by
    have h1 : ⌈|T| ^ (2 : ℝ)⌉₊ ≤ 2 ^ (Nat.clog 2 ⌈|T| ^ (2 : ℝ)⌉₊) := Nat.le_pow_clog (by norm_num) _
    have h2 : 2 ^ (Nat.clog 2 ⌈|T| ^ (2 : ℝ)⌉₊) ≤ A1 :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans h2)
  let f : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else χ (n : ZMod q) * ((n : ℂ) ^ (-(σ + Complex.I * T)))
  have hf_sum : Summable f := summable_dirichlet_cpow χ hσ
  have hsplit_head_rest : ∑' n : ℕ, f n =
      (∑ n ∈ Icc 1 (q * (A0 + 1)), f n) +
      (∑ n ∈ Icc (q * (A0 + 1) + 1) (q * (A1 + 1)), f n) +
      (∑' k : ℕ, f (q * (A1 + 1) + 1 + k)) := by
    have h1 := hf_sum.sum_add_tsum_nat_add (q * (A1 + 1) + 1)
    rw [← h1]
    have htsum_eq : ∑' k : ℕ, f (k + (q * (A1 + 1) + 1)) = ∑' k : ℕ, f (q * (A1 + 1) + 1 + k) :=
      tsum_congr fun k => by rw [add_comm]
    rw [htsum_eq]
    congr 1
    have hrange : Finset.range (q * (A1 + 1) + 1) =
        insert 0 (Icc 1 (q * (A0 + 1)) ∪ Icc (q * (A0 + 1) + 1) (q * (A1 + 1))) := by
      ext n
      simp only [mem_range, mem_insert, mem_union, mem_Icc]
      have hqA_le : q * (A0 + 1) ≤ q * (A1 + 1) := Nat.mul_le_mul_left q (Nat.add_le_add_right hA0_le_A1 1)
      omega
    rw [hrange, sum_insert (by simp)]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, zero_add]
    exact sum_union (by
      rw [disjoint_left]; intro n h1 h2
      simp only [mem_Icc] at h1 h2; omega)
  have hhead_bd : ‖∑ n ∈ Icc 1 (q * (A0 + 1)), f n‖ ≤
      (2 / (K : ℝ)) * Real.log |T| + Real.log (q : ℝ) + 4 := by
    have h1 : ‖∑ n ∈ Icc 1 (q * (A0 + 1)), f n‖ ≤
        ∑ n ∈ Icc 1 (q * (A0 + 1)), (1 : ℝ) / (n : ℝ) := by
      calc ‖∑ n ∈ Icc 1 (q * (A0 + 1)), f n‖
          ≤ ∑ n ∈ Icc 1 (q * (A0 + 1)), ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Icc 1 (q * (A0 + 1)), (1 : ℝ) / (n : ℝ) := by
            refine sum_le_sum fun n hn => ?_
            rw [mem_Icc] at hn
            dsimp [f]
            rw [if_neg (by omega), norm_mul, cpow_norm_natCast hn.1]
            have hpow : (n : ℝ) ^ (-σ) ≤ 1 / (n : ℝ) := by
              rw [one_div, ← Real.rpow_neg_one]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.1) (by linarith)
            exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (dirichlet_norm_le_one χ (n : ZMod q))).trans hpow
    have hharm := harmonic_sum_le_log_add_one (q * (A0 + 1))
    have hqA_ge1 : (1 : ℝ) ≤ ((q * (A0 + 1) : ℕ) : ℝ) := by
      have : 1 ≤ q * (A0 + 1) := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.succ_pos A0))
      exact_mod_cast this
    rw [max_eq_right hqA_ge1] at hharm
    have hqA_le : ((q * (A0 + 1) : ℕ) : ℝ) ≤ (q : ℝ) * (4 * X0) := by
      push_cast
      have hA0_le' : (A0 : ℝ) + 1 ≤ 4 * X0 := by linarith [hA0_le, hX0_ge2]
      exact mul_le_mul_of_nonneg_left hA0_le' hqpos.le
    have hlog_le : Real.log ((q * (A0 + 1) : ℕ) : ℝ) ≤ Real.log (q : ℝ) + Real.log 4 + Real.log X0 := by
      calc Real.log ((q * (A0 + 1) : ℕ) : ℝ)
          ≤ Real.log ((q : ℝ) * (4 * X0)) := Real.log_le_log (by positivity) hqA_le
        _ = Real.log (q : ℝ) + Real.log (4 * X0) := Real.log_mul hqpos.ne' (by positivity)
        _ = Real.log (q : ℝ) + (Real.log 4 + Real.log X0) := by rw [Real.log_mul (by norm_num) hX0_pos.ne']
        _ = Real.log (q : ℝ) + Real.log 4 + Real.log X0 := by ring
    have hlog4 : Real.log 4 ≤ 3 := by
      have h1 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      have h2 := Real.log_le_log (by norm_num) h1
      rwa [Real.log_exp] at h2
    have hlogX0 : Real.log X0 ≤ (2 / (K : ℝ)) * Real.log |T| := by
      dsimp [X0]; rw [Real.log_rpow hT_gt0]
      have hcoef : 1 / ((K : ℝ) - 1 / 2) ≤ 2 / (K : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right hcoef (Real.log_nonneg hT_ge1)
    linarith
  have hmid_bd : ‖∑ n ∈ Icc (q * (A0 + 1) + 1) (q * (A1 + 1)), f n‖ ≤ 2 := by
    have hdecomp : ∑ n ∈ Icc (q * (A0 + 1) + 1) (q * (A1 + 1)), f n =
        ∑ r ∈ Icc 1 q, χ (r : ZMod q) *
          ∑ j ∈ Ico J0 J1,
            ∑ m ∈ Icc 1 (2 ^ j),
              (((q * (2 ^ j + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T))) := by
      rw [sum_Icc_ap_split hq hA0_le_A1 f]
      refine sum_congr rfl fun r hr => ?_
      rw [mem_Icc] at hr
      have hfactor : ∀ u ∈ Icc (A0 + 1) A1,
          f (q * u + r) = χ (r : ZMod q) * (((q * u + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T))) := by
        intro u _
        dsimp [f]
        rw [if_neg (by omega : q * u + r ≠ 0)]
        have hmod : ((q * u + r : ℕ) : ZMod q) = (r : ZMod q) := by push_cast; simp
        rw [hmod]
      rw [sum_congr rfl hfactor, ← mul_sum]
      congr 1
      exact sum_Icc_pow_two_dyadic J0 J1 hJ0_le_J1 (fun u => (((q * u + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T))))
    rw [hdecomp]
    have hblock : ∀ r ∈ Icc 1 q, ∀ j ∈ Ico J0 J1,
        ‖∑ m ∈ Icc 1 (2 ^ j), (((q * (2 ^ j + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
          Cmax * |T| ^ (-ηmin) := by
      intro r hr j hj
      rw [mem_Icc] at hr
      rw [mem_Ico] at hj
      have hA_lo : X0 ≤ ((2 ^ j : ℕ) : ℝ) :=
        hA0_ge_X0.trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj.1)
      have hA_hi : ((2 ^ j : ℕ) : ℝ) ≤ |T| ^ (2 : ℝ) := by
        have hJ1_eq : J1 = Nat.clog 2 ⌈|T| ^ (2 : ℝ)⌉₊ := by dsimp [J1] at hj ⊢; omega
        have hj_lt : j < Nat.clog 2 ⌈|T| ^ (2 : ℝ)⌉₊ := by omega
        have hpow_lt : 2 ^ j < ⌈|T| ^ (2 : ℝ)⌉₊ := by
          have h1 : 2 ^ j ≤ 2 ^ (Nat.clog 2 ⌈|T| ^ (2 : ℝ)⌉₊ - 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 2 ^ (Nat.clog 2 ⌈|T| ^ (2 : ℝ)⌉₊ - 1) < ⌈|T| ^ (2 : ℝ)⌉₊ :=
            Nat.pow_pred_clog_lt_self (by norm_num) (by
              have : (2 : ℝ) ≤ |T| ^ (2 : ℝ) := by
                have : (2 : ℝ) ≤ |T| * |T| := by nlinarith
                simpa [Real.rpow_two, sq] using this
              have : (2 : ℝ) ≤ (⌈|T| ^ (2 : ℝ)⌉₊ : ℝ) := this.trans (Nat.le_ceil _)
              have : 2 ≤ ⌈|T| ^ (2 : ℝ)⌉₊ := by exact_mod_cast this
              omega)
          omega
        exact (Nat.lt_ceil.mp hpow_lt).le
      have hex_k : ∃ k ∈ S_k,
          if k = 2 then |T| ^ (2 / 3 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ∧ ((2 ^ j : ℕ) : ℝ) ≤ |T| ^ (2 : ℝ)
          else |T| ^ (1 / ((k : ℝ) - 1 / 2)) ≤ ((2 ^ j : ℕ) : ℝ) ∧
               ((2 ^ j : ℕ) : ℝ) ≤ |T| ^ (1 / ((k : ℝ) - 3 / 2)) := by
        by_cases h2 : |T| ^ (2 / 3 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ)
        · refine ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
          simp only [↓reduceIte]; exact ⟨h2, hA_hi⟩
        · push Not at h2
          let P : ℕ → Prop := fun k => 3 ≤ k ∧ k ≤ K ∧ |T| ^ (1 / ((k : ℝ) - 1 / 2)) ≤ ((2 ^ j : ℕ) : ℝ)
          have hPK : P K := ⟨hK, le_rfl, hA_lo⟩
          let k0 := Nat.find (⟨K, hPK⟩ : ∃ k, P k)
          have hk0_spec : P k0 := Nat.find_spec (⟨K, hPK⟩ : ∃ k, P k)
          refine ⟨k0, mem_Icc.mpr ⟨by omega, hk0_spec.2.1⟩, ?_⟩
          rw [if_neg (by omega)]
          refine ⟨hk0_spec.2.2, ?_⟩
          by_cases hk3 : k0 = 3
          · rw [hk3]
            have heq : (1 : ℝ) / (((3 : ℕ) : ℝ) - 3 / 2) = 2 / 3 := by norm_num
            rw [heq]; exact h2.le
          · have hnot : ¬ P (k0 - 1) := Nat.find_min (⟨K, hPK⟩ : ∃ k, P k) (by omega)
            have hlt : ((2 ^ j : ℕ) : ℝ) < |T| ^ (1 / (((k0 - 1 : ℕ) : ℝ) - 1 / 2)) := by
              by_contra hge; push Not at hge; exact hnot ⟨by omega, by omega, hge⟩
            have heq : ((k0 - 1 : ℕ) : ℝ) - 1 / 2 = (k0 : ℝ) - 3 / 2 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k0)]; norm_num; ring
            rw [heq] at hlt
            exact hlt.le
      obtain ⟨k, hkS, hk_rng⟩ := hex_k
      have hT_ge_Tf : Tf k hkS ≤ |T| := by
        have h1 : Tf k hkS ≤ ∑ k' ∈ S_k, if hk' : k' ∈ S_k then Tf k' hk' else 0 := by
          have := single_le_sum
            (f := fun k' => if hk' : k' ∈ S_k then Tf k' hk' else 0)
            (fun k' hk' => by simp only [hk', ↓reduceDIte]; linarith [hTf k' hk']) hkS
          simpa only [hkS, ↓reduceDIte] using this
        exact le_trans h1 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT)))
      have hres := hbd_f k hkS hr.1 hr.2 hσ hT_ge_Tf hk_rng
      have hCf_le : Cf k hkS ≤ Cmax := by
        have := single_le_sum
          (f := fun k' => if hk' : k' ∈ S_k then Cf k' hk' else 0)
          (fun k' hk' => by simp only [hk', ↓reduceDIte]; exact hCf k' hk') hkS
        simpa only [hkS, ↓reduceDIte] using this
      have hη_ge : ηmin ≤ ηf k hkS := by
        have := Finset.inf'_le (f := fun k' => if hk' : k' ∈ S_k then ηf k' hk' else 1) hkS
        simpa only [hkS, ↓reduceDIte] using this
      have hpow_le : |T| ^ (-ηf k hkS) ≤ |T| ^ (-ηmin) :=
        Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
      exact hres.trans (mul_le_mul hCf_le hpow_le (Real.rpow_nonneg hT_gt0.le _) hCmax_nn)
    have hcard_J : ((Ico J0 J1).card : ℝ) ≤ 4 * Real.log |T| := by
      rw [Nat.card_Ico]
      by_cases hJ : J1 ≤ J0
      · have : J1 - J0 = 0 := by omega
        rw [this, Nat.cast_zero]; exact mul_nonneg (by norm_num) (Real.log_nonneg hT_ge1)
      · push Not at hJ
        have hJ1_eq : J1 = Nat.clog 2 ⌈|T| ^ (2 : ℝ)⌉₊ := by dsimp [J1] at hJ ⊢; omega
        have hpow_lt : 2 ^ (J1 - 1) < ⌈|T| ^ (2 : ℝ)⌉₊ := by
          rw [hJ1_eq]
          exact Nat.pow_pred_clog_lt_self (by norm_num) (by
            have : (2 : ℝ) ≤ |T| ^ (2 : ℝ) := by
              have : (2 : ℝ) ≤ |T| * |T| := by nlinarith
              simpa [Real.rpow_two, sq] using this
            have : (2 : ℝ) ≤ (⌈|T| ^ (2 : ℝ)⌉₊ : ℝ) := this.trans (Nat.le_ceil _)
            have : 2 ≤ ⌈|T| ^ (2 : ℝ)⌉₊ := by exact_mod_cast this
            omega)
        have hltR : (2 : ℝ) ^ (J1 - 1) < |T| ^ (2 : ℝ) := by exact_mod_cast Nat.lt_ceil.mp hpow_lt
        have hlog_lt := Real.log_lt_log (by positivity) hltR
        rw [Real.log_pow, Real.log_rpow hT_gt0] at hlog_lt
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hJ1_sub : ((J1 - 1 : ℕ) : ℝ) ≤ 4 * Real.log |T| := by nlinarith [Real.log_nonneg hT_ge1]
        have hJ0_ge1 : 1 ≤ J0 := by
          have : (2 : ℝ) ≤ (⌈X0⌉₊ : ℝ) := hX0_ge2.trans (Nat.le_ceil _)
          have : 2 ≤ ⌈X0⌉₊ := by exact_mod_cast this
          have h1 : 1 ≤ Nat.clog 2 2 := by decide
          exact h1.trans (Nat.clog_mono_right 2 this)
        exact (Nat.cast_le.mpr (by omega : J1 - J0 ≤ J1 - 1)).trans hJ1_sub
    have hlog_rpow : Real.log |T| ≤ (2 / ηmin) * |T| ^ (ηmin / 2) := by
      have h1 : Real.log (|T| ^ (ηmin / 2)) ≤ |T| ^ (ηmin / 2) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_gt0 _)).trans (by linarith)
      rw [Real.log_rpow hT_gt0] at h1
      have h2 : Real.log |T| = (2 / ηmin) * ((ηmin / 2) * Real.log |T|) := by field_simp [hηmin_pos.ne']
      rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hT_half : 4 * (q : ℝ) * (Cmax + 1) / ηmin + 10 ≤ |T| ^ (ηmin / 2) := by
      have hbase : (4 * (q : ℝ) * (Cmax + 1) / ηmin + 10) ^ (2 / ηmin) ≤ |T| := by
        have h1 : (4 * (q : ℝ) * (Cmax + 1) / ηmin + 10) ^ (2 / ηmin) + 100 ≤ Tmax := le_max_right _ _
        have h2 : Tmax ≤ |T| := le_trans (le_max_left _ _) hT
        linarith
      calc 4 * (q : ℝ) * (Cmax + 1) / ηmin + 10
          = ((4 * (q : ℝ) * (Cmax + 1) / ηmin + 10) ^ (2 / ηmin)) ^ (ηmin / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            have : (2 / ηmin) * (ηmin / 2) = 1 := by field_simp [hηmin_pos.ne']
            rw [this, Real.rpow_one]
        _ ≤ |T| ^ (ηmin / 2) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    have hprod_le2 : (q : ℝ) * (4 * Real.log |T|) * (Cmax * |T| ^ (-ηmin)) ≤ 2 := by
      have hsplit_p : |T| ^ (ηmin / 2) * |T| ^ (-ηmin) = (|T| ^ (ηmin / 2))⁻¹ := by
        rw [← Real.rpow_add hT_gt0, ← Real.rpow_neg hT_gt0.le]; congr 1; ring
      have h2mul : 2 * (4 * (q : ℝ) * (Cmax + 1) / ηmin + 10) =
          8 * (q : ℝ) * (Cmax + 1) / ηmin + 20 := by ring
      calc (q : ℝ) * (4 * Real.log |T|) * (Cmax * |T| ^ (-ηmin))
          ≤ (q : ℝ) * (4 * ((2 / ηmin) * |T| ^ (ηmin / 2))) * ((Cmax + 1) * |T| ^ (-ηmin)) := by
            have h1 : Real.log |T| ≤ (2 / ηmin) * |T| ^ (ηmin / 2) := hlog_rpow
            have h2 : Cmax * |T| ^ (-ηmin) ≤ (Cmax + 1) * |T| ^ (-ηmin) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hT_gt0.le _)
            gcongr
        _ = (8 * (q : ℝ) * (Cmax + 1) / ηmin) * (|T| ^ (ηmin / 2) * |T| ^ (-ηmin)) := by ring
        _ = (8 * (q : ℝ) * (Cmax + 1) / ηmin) / |T| ^ (ηmin / 2) := by rw [hsplit_p, ← div_eq_mul_inv]
        _ ≤ (8 * (q : ℝ) * (Cmax + 1) / ηmin) / (4 * (q : ℝ) * (Cmax + 1) / ηmin + 10) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hT_half
        _ ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc ‖∑ r ∈ Icc 1 q, χ (r : ZMod q) *
            ∑ j ∈ Ico J0 J1,
              ∑ m ∈ Icc 1 (2 ^ j),
                (((q * (2 ^ j + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖
        ≤ ∑ r ∈ Icc 1 q, ‖χ (r : ZMod q) *
            ∑ j ∈ Ico J0 J1,
              ∑ m ∈ Icc 1 (2 ^ j),
                (((q * (2 ^ j + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Icc 1 q, ∑ j ∈ Ico J0 J1,
            ‖∑ m ∈ Icc 1 (2 ^ j),
              (((q * (2 ^ j + m) + r : ℕ) : ℂ) ^ (-(σ + Complex.I * T)))‖ := by
          refine sum_le_sum fun r _ => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (dirichlet_norm_le_one χ (r : ZMod q))).trans (norm_sum_le _ _)
      _ ≤ ∑ _r ∈ Icc 1 q, ∑ _j ∈ Ico J0 J1, (Cmax * |T| ^ (-ηmin)) :=
          sum_le_sum fun r hr => sum_le_sum fun j hj => hblock r hr j hj
      _ = (q : ℝ) * ((Ico J0 J1).card : ℝ) * (Cmax * |T| ^ (-ηmin)) := by
          simp [Nat.card_Icc, show q + 1 - 1 = q by omega, mul_assoc]
      _ ≤ (q : ℝ) * (4 * Real.log |T|) * (Cmax * |T| ^ (-ηmin)) := by
          have hnn : 0 ≤ Cmax * |T| ^ (-ηmin) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_J hqpos.le) hnn
      _ ≤ 2 := hprod_le2
  have htail_bd : ‖∑' k : ℕ, f (q * (A1 + 1) + 1 + k)‖ ≤ 10 * (q : ℝ) :=
    norm_dirichletL_tail χ hσ hσ2 hT_ge1 hA1_ge_T2
  change ‖∑' n : ℕ, f n‖ ≤ (2 / (K : ℝ)) * Real.log |T| + (10 * (q : ℝ) + Real.log (q : ℝ) + 20)
  rw [hsplit_head_rest]
  calc ‖(∑ n ∈ Icc 1 (q * (A0 + 1)), f n) +
        (∑ n ∈ Icc (q * (A0 + 1) + 1) (q * (A1 + 1)), f n) +
        (∑' k : ℕ, f (q * (A1 + 1) + 1 + k))‖
      ≤ ‖(∑ n ∈ Icc 1 (q * (A0 + 1)), f n) +
          (∑ n ∈ Icc (q * (A0 + 1) + 1) (q * (A1 + 1)), f n)‖ +
        ‖∑' k : ℕ, f (q * (A1 + 1) + 1 + k)‖ := norm_add_le _ _
    _ ≤ ‖∑ n ∈ Icc 1 (q * (A0 + 1)), f n‖ +
        ‖∑ n ∈ Icc (q * (A0 + 1) + 1) (q * (A1 + 1)), f n‖ +
        ‖∑' k : ℕ, f (q * (A1 + 1) + 1 + k)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((2 / (K : ℝ)) * Real.log |T| + Real.log (q : ℝ) + 4) + 2 + 10 * (q : ℝ) := by linarith
    _ ≤ (2 / (K : ℝ)) * Real.log |T| + (10 * (q : ℝ) + Real.log (q : ℝ) + 20) := by linarith
end

section
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
private lemma sum_union_le_add {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ => hf x
  linarith
private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, sum_insert ha]
    exact (sum_union_le_add hf).trans (add_le_add le_rfl ih)
private lemma norm_exp_neg_I_mul (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-Complex.I * (r : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]
private lemma norm_exp_I_mul (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * (r : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]
private lemma star_exp_I_mul (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
lemma theta_dyadic_card_le {j : ℕ} (hj : 1 ≤ j) :
    (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
      (4 : ℝ) * (2 : ℝ) ^ j / (j : ℝ) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htheta_ub := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (j + 1) : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have htheta_lb : (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) *
      ((j : ℝ) * Real.log 2) ≤ Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := by
    unfold Chebyshev.theta
    have hsub : (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆
        (Finset.Iic ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [mem_filter, mem_Ioc, Finset.mem_Iic, Nat.floor_natCast] at hp ⊢
      exact ⟨hp.1.2, hp.2⟩
    have hle1 : ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.Iic ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    have hle2 : (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2) ≤
        ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
      calc (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2)
          = ∑ _p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((j : ℝ) * Real.log 2) := by simp
        _ ≤ ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hp_gt : ((2 ^ j : ℕ) : ℝ) < (p : ℝ) := by
              exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
            have hlog_pow : (j : ℝ) * Real.log 2 = Real.log ((2 ^ j : ℕ) : ℝ) := by
              push_cast; rw [Real.log_pow]
            rw [hlog_pow]
            exact Real.log_le_log (by positivity) hp_gt.le
    exact hle2.trans hle1
  have hcomb : (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2) ≤
      (2 * Real.log 2) * (2 * (2 : ℝ) ^ j) := by
    have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
      rw [pow_succ]; push_cast; ring
    rw [hlog4, hcast] at htheta_ub
    rw [hcast] at htheta_lb
    linarith
  rw [le_div_iff₀ hjpos]
  nlinarith [hlog2_pos]
lemma sum_inv_primes_le {X : ℕ} (hX : 3 ≤ X) :
    ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      20 * Real.log (Real.log (X : ℝ)) + 20 := by
  let J : ℕ := Nat.clog 2 X
  have hX_le : X ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) X
  have hJ1 : 1 ≤ J := by
    have : 1 ≤ Nat.clog 2 2 := by decide
    exact this.trans (Nat.clog_mono_right 2 (by omega))
  have hsub : (Icc 1 X).filter Nat.Prime ⊆
      ({2} : Finset ℕ) ∪ (Ico 1 J).biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_union, Finset.mem_singleton,
      Finset.mem_biUnion, mem_Ico, mem_Ioc] at hp ⊢
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hp3 : 3 ≤ p := by have := hp.2.two_le; omega
      let j := Nat.clog 2 p - 1
      have hclog_ge2 : 2 ≤ Nat.clog 2 p := by
        have : 2 ≤ Nat.clog 2 3 := by decide
        exact this.trans (Nat.clog_mono_right 2 hp3)
      have hj1 : 1 ≤ j := by omega
      have hjJ : j < J := by
        have : Nat.clog 2 p ≤ J := Nat.clog_mono_right 2 hp.1.2
        omega
      refine ⟨j, ⟨hj1, hjJ⟩, ⟨?_, ?_⟩, hp.2⟩
      · exact Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      · have heq : j + 1 = Nat.clog 2 p := by omega
        rw [heq]; exact Nat.le_pow_clog (by norm_num) p
  have hsum_le : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      1 / 2 + ∑ j ∈ Ico 1 J,
        ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (Ico 1 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Ico 1 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          sum_union_le_add (fun _ => by positivity)
      _ ≤ 1 / 2 + ∑ j ∈ Ico 1 J,
            ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          simp only [Finset.sum_singleton, Nat.cast_ofNat]
          gcongr
          exact sum_biUnion_le_sum (fun _ => by positivity)
  have hblock : ∀ j ∈ Ico 1 J,
      ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 4 / (j : ℝ) := by
    intro j hj
    rw [mem_Ico] at hj
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    calc ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / ((2 : ℝ) ^ j) := by
          refine sum_le_sum fun p hp => ?_
          have hp_gt : (2 : ℝ) ^ j < (p : ℝ) := by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le h2j hp_gt.le
      _ = (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) / ((2 : ℝ) ^ j) := by
          simp [div_eq_mul_inv]
      _ ≤ ((4 : ℝ) * (2 : ℝ) ^ j / (j : ℝ)) / ((2 : ℝ) ^ j) :=
          div_le_div_of_nonneg_right (theta_dyadic_card_le hj.1) h2j.le
      _ = 4 / (j : ℝ) := by field_simp [h2j.ne']
  have hharm : ∑ j ∈ Ico 1 J, (4 : ℝ) / (j : ℝ) ≤ 4 * (Real.log (max 1 ((J : ℝ))) + 1) := by
    have hsubI : Ico 1 J ⊆ Icc 1 J := fun j hj => by
      simp only [mem_Ico, mem_Icc] at hj ⊢; omega
    calc ∑ j ∈ Ico 1 J, (4 : ℝ) / (j : ℝ)
        ≤ ∑ j ∈ Icc 1 J, (4 : ℝ) / (j : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => by positivity)
      _ = 4 * ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ ≤ 4 * (Real.log (max 1 (J : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one J) (by norm_num)
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h3 : Real.exp 1 ≤ (X : ℝ) := by
      have he := Real.exp_one_lt_d9
      have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hJ_le : (J : ℝ) ≤ 4 * Real.log (X : ℝ) := by
    have h2 : 2 ^ (J - 1) < X := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have h2R : (2 : ℝ) ^ (J - 1) < (X : ℝ) := by exact_mod_cast h2
    have hlog := Real.log_lt_log (by positivity) h2R
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hJsub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hJ1, Nat.cast_one]
    rw [hJsub] at hlog
    nlinarith
  have hmaxJ : max 1 (J : ℝ) = (J : ℝ) := max_eq_right (by exact_mod_cast hJ1)
  have hlogJ : Real.log (max 1 (J : ℝ)) ≤ Real.log 4 + Real.log (Real.log (X : ℝ)) := by
    rw [hmaxJ]
    calc Real.log (J : ℝ) ≤ Real.log (4 * Real.log (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < J)) hJ_le
      _ = Real.log 4 + Real.log (Real.log (X : ℝ)) := Real.log_mul (by norm_num) (by linarith)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at this
  have hloglog_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_ge1
  have hsum_blk : ∑ j ∈ Ico 1 J,
      ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ j ∈ Ico 1 J, (4 : ℝ) / (j : ℝ) := sum_le_sum hblock
  linarith
lemma summable_primes_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
  exact h1.comp_injective Subtype.val_injective
lemma tsum_primes_gt_rpow_le {Y : ℕ} (hY : 3 ≤ Y) :
    ∑' p : Nat.Primes,
      (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log (Y : ℝ)))) ≤ 20 := by
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have h3 : Real.exp 1 ≤ (Y : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  let σ : ℝ := 1 + 1 / Real.log (Y : ℝ)
  have hσ : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / Real.log (Y : ℝ) by positivity]
  have hfin : ∀ F : Finset Nat.Primes,
      ∑ p ∈ F, (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) ≤ 20 := by
    intro F
    let M : ℕ := F.sup (fun p => (p : ℕ)) + 1
    let K : ℕ := Nat.clog 2 M + 1
    have hK_pow : ∀ p ∈ F, (p : ℕ) ≤ 2 ^ K * Y := by
      intro p hp
      have h1 : (p : ℕ) ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp)
      have h2 : M ≤ 2 ^ (Nat.clog 2 M) := Nat.le_pow_clog (by norm_num) M
      have h3 : 2 ^ (Nat.clog 2 M) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have hle_nat : ∑ p ∈ F, (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) ≤
        ∑ p ∈ (Ioc Y (2 ^ K * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) := by
      rw [← Finset.sum_filter_not_add_sum_filter F (fun p : Nat.Primes => (p : ℕ) ≤ Y)]
      have hzero : ∑ p ∈ F.filter (fun p : Nat.Primes => (p : ℕ) ≤ Y),
          (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) = 0 :=
        sum_eq_zero fun p hp => if_pos (mem_filter.mp hp).2
      rw [hzero, add_zero]
      have hrew : ∑ p ∈ F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y),
          (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) =
          ∑ p ∈ F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y), ((p : ℕ) : ℝ) ^ (-σ) :=
        sum_congr rfl fun p hp => if_neg (mem_filter.mp hp).2
      rw [hrew]
      have himg : ∑ p ∈ F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y), ((p : ℕ) : ℝ) ^ (-σ) =
          ∑ n ∈ (F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y)).image (fun p : Nat.Primes => (p : ℕ)),
            (n : ℝ) ^ (-σ) := by
        symm
        exact sum_image (f := fun n : ℕ => (n : ℝ) ^ (-σ))
          (fun _ _ _ _ h => Subtype.ext h)
      rw [himg]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
      rw [mem_filter] at hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hK_pow p hp.1⟩, p.prop⟩
    have hpart : (Ioc Y (2 ^ K * Y)).filter Nat.Prime ⊆
        (Finset.range K).biUnion (fun j => (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime) := by
      intro p hp
      simp only [mem_filter, mem_Ioc, Finset.mem_biUnion, mem_range] at hp ⊢
      let q0 := (p - 1) / Y
      have hq0_ge1 : 1 ≤ q0 := by dsimp [q0]; rw [Nat.le_div_iff_mul_le (by omega)]; omega
      let j := Nat.log 2 q0
      have hj_pow : 2 ^ j ≤ q0 := Nat.pow_log_le_self 2 (by omega)
      have hj_lt : q0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q0
      have hj_lt_K : j < K := by
        by_contra hge; push Not at hge
        have h1 : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
        have h2 : 2 ^ K * Y ≤ q0 * Y := Nat.mul_le_mul_right Y (h1.trans hj_pow)
        have h3 : q0 * Y ≤ p - 1 := Nat.div_mul_le_self (p - 1) Y
        omega
      refine ⟨j, hj_lt_K, ⟨?_, ?_⟩, hp.2⟩
      · have h1 : 2 ^ j * Y ≤ q0 * Y := Nat.mul_le_mul_right Y hj_pow
        have h2 : q0 * Y ≤ p - 1 := Nat.div_mul_le_self (p - 1) Y
        omega
      · have h1 : p - 1 < (q0 + 1) * Y := by
          have := Nat.lt_mul_div_succ (p - 1) (by omega : 0 < Y); rw [mul_comm] at this; exact this
        have h2 : (q0 + 1) * Y ≤ 2 ^ (j + 1) * Y := Nat.mul_le_mul_right Y (by omega)
        omega
    have hblk : ∀ j ∈ Finset.range K,
        ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) ≤
          (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
      intro j _
      have h2jY_pos : (0 : ℝ) < (2 : ℝ) ^ j * (Y : ℝ) := by positivity
      have htheta := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (j + 1) * Y : ℕ) : ℝ)) (Nat.cast_nonneg _)
      have hcard_le : (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) ≤
          (4 * (2 : ℝ) ^ j * (Y : ℝ)) / Real.log (Y : ℝ) := by
        have hlb : (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ) ≤
            Chebyshev.theta ((2 ^ (j + 1) * Y : ℕ) : ℝ) := by
          unfold Chebyshev.theta
          have hsub : (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime ⊆
              (Finset.Iic ⌊((2 ^ (j + 1) * Y : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
            intro p hp
            simp only [mem_filter, mem_Ioc, Finset.mem_Iic, Nat.floor_natCast] at hp ⊢
            exact ⟨hp.1.2, hp.2⟩
          calc (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ)
              = ∑ _p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, Real.log (Y : ℝ) := by simp
            _ ≤ ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, Real.log (p : ℝ) := by
                refine sum_le_sum fun p hp => ?_
                have hp_gt : (Y : ℝ) < (p : ℝ) := by
                  have h1 : Y ≤ 2 ^ j * Y := Nat.le_mul_of_pos_left Y (by positivity)
                  have h2 : 2 ^ j * Y < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
                  exact_mod_cast (by omega : Y < p)
                exact Real.log_le_log (by positivity) hp_gt.le
            _ ≤ ∑ p ∈ (Finset.Iic ⌊((2 ^ (j + 1) * Y : ℕ) : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
                sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
                  Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
        have hlog4_le2 : Real.log 4 ≤ 2 := by
          have h1 : (4 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (1 : ℝ)
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_pos (1 : ℝ)]
          have := Real.log_le_log (by norm_num) h1
          rwa [Real.log_exp] at this
        have hcast : ((2 ^ (j + 1) * Y : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j * (Y : ℝ) := by
          rw [pow_succ]; push_cast; ring
        rw [hcast] at htheta hlb
        rw [le_div_iff₀ hlogY_pos]
        nlinarith [hlb, htheta, hlog4_le2]
      have hterm_le : ∀ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime,
          (p : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) := by
        intro p hp
        have hp_gt : (2 : ℝ) ^ j * (Y : ℝ) < (p : ℝ) := by
          exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
        exact Real.rpow_le_rpow_of_nonpos h2jY_pos hp_gt.le (by linarith)
      have hpow_simp : ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) =
          (1 / ((2 : ℝ) ^ j * (Y : ℝ))) * (1 / Real.exp 1) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
        dsimp [σ]
        rw [show -(1 + 1 / Real.log (Y : ℝ)) = -1 + (-(1 / Real.log (Y : ℝ))) by ring,
          Real.rpow_add h2jY_pos, Real.rpow_neg_one, Real.mul_rpow (by positivity) (by positivity)]
        have hY_exp : (Y : ℝ) ^ (-(1 / Real.log (Y : ℝ))) = 1 / Real.exp 1 := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (Y : ℝ))]
          have : Real.log (Y : ℝ) * -(1 / Real.log (Y : ℝ)) = -1 := by field_simp [hlogY_pos.ne']
          rw [this, Real.exp_neg, one_div]
        have h2_pow : ((2 : ℝ) ^ j) ^ (-(1 / Real.log (Y : ℝ))) = (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (2 ^ (-(1 / Real.log (Y : ℝ)))) j,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hY_exp, h2_pow, one_div]; ring
      calc ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ)
          ≤ ∑ _p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) :=
            sum_le_sum hterm_le
        _ = (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) *
              ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) := by simp
        _ ≤ ((4 * (2 : ℝ) ^ j * (Y : ℝ)) / Real.log (Y : ℝ)) *
              ((1 / ((2 : ℝ) ^ j * (Y : ℝ))) * (1 / Real.exp 1) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j) := by
            rw [hpow_simp]; exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
            field_simp [h2jY_pos.ne', hlogY_pos.ne', (Real.exp_pos 1).ne']
    let r : ℝ := 2 ^ (-(1 / Real.log (Y : ℝ)))
    have hr_lt1 : r < 1 := by
      dsimp [r]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have h1_sub_r : (1 / 4 : ℝ) / Real.log (Y : ℝ) ≤ 1 - r := by
      let u : ℝ := Real.log 2 / Real.log (Y : ℝ)
      have hu_pos : 0 < u := div_pos (Real.log_pos (by norm_num)) hlogY_pos
      have hu_le1 : u ≤ 1 := by
        dsimp [u]; rw [div_le_one hlogY_pos]; linarith [Real.log_two_lt_d9]
      have hr_eq : r = Real.exp (-u) := by
        dsimp [r, u]; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have hexp_le : Real.exp (-u) ≤ 1 / (1 + u) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
      have h1u : u / 2 ≤ 1 - 1 / (1 + u) := by
        have h1 : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp [(by linarith : 1 + u ≠ 0)]; ring
        rw [h1]; exact div_le_div_of_nonneg_left hu_pos.le (by linarith) (by linarith)
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hu_ge : (1 / 2 : ℝ) / Real.log (Y : ℝ) ≤ u :=
        div_le_div_of_nonneg_right hlog2_ge hlogY_pos.le
      have hdiv2 : (1 / 4 : ℝ) / Real.log (Y : ℝ) = ((1 / 2 : ℝ) / Real.log (Y : ℝ)) / 2 := by ring
      rw [hr_eq]; linarith
    have hgeom : ∑ j ∈ Finset.range K, r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne]
      have heq : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        have hne : 1 - r ≠ 0 := by linarith
        field_simp [hne, (by linarith : r - 1 ≠ 0)]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) (by linarith)
    calc ∑ p ∈ F, (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ))
        ≤ ∑ p ∈ (Ioc Y (2 ^ K * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) := hle_nat
      _ ≤ ∑ p ∈ (Finset.range K).biUnion
            (fun j => (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime), (p : ℝ) ^ (-σ) :=
          sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ j ∈ Finset.range K,
            ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) :=
          sum_biUnion_le_sum (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ j ∈ Finset.range K, (4 / (Real.exp 1 * Real.log (Y : ℝ))) * r ^ j :=
          sum_le_sum hblk
      _ = (4 / (Real.exp 1 * Real.log (Y : ℝ))) * ∑ j ∈ Finset.range K, r ^ j := (mul_sum _ _ _).symm
      _ ≤ (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (1 / ((1 / 4 : ℝ) / Real.log (Y : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h1_sub_r) (by positivity)
      _ = 16 / Real.exp 1 := by field_simp [hlogY_pos.ne', (Real.exp_pos 1).ne']; ring
      _ ≤ 20 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
  exact Real.tsum_le_of_sum_le (fun p => by split_ifs <;> positivity) hfin
lemma norm_inv_one_sub_ge_exp {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Real.exp (w.re - ‖w‖ ^ 2) ≤ ‖(1 - w)⁻¹‖ := by
  have h1w_ne : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw; linarith
  have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, neg_mul,
      mul_neg, neg_neg]
    ring
  have hexp_ge : ‖1 - w‖ ^ 2 ≤ Real.exp (-2 * w.re + ‖w‖ ^ 2) := by
    rw [hsq]; linarith [Real.add_one_le_exp (-2 * w.re + ‖w‖ ^ 2)]
  have hnorm_le : ‖1 - w‖ ≤ Real.exp (-w.re + ‖w‖ ^ 2 / 2) := by
    have h1 := Real.sqrt_le_sqrt hexp_ge
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow, ← Real.exp_mul] at h1
    convert h1 using 2; ring
  have hnorm_le2 : ‖1 - w‖ ≤ Real.exp (-(w.re - ‖w‖ ^ 2)) :=
    hnorm_le.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖]))
  rw [norm_inv]
  have hinv_eq : Real.exp (w.re - ‖w‖ ^ 2) = (Real.exp (-(w.re - ‖w‖ ^ 2)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hinv_eq]
  exact inv_anti₀ (norm_pos_iff.mpr h1w_ne) hnorm_le2
lemma norm_inv_one_sub_le_exp {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w)⁻¹‖ ≤ Real.exp (w.re + 2 * ‖w‖ ^ 2) := by
  have hre_le : w.re ≤ 1 / 2 := (Complex.re_le_norm w).trans hw
  have hre_ge : -(1 / 2 : ℝ) ≤ w.re := by linarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1]
  have h1_sub_re_pos : 0 < 1 - w.re := by linarith
  have hpoly : (1 : ℝ) ≤ (1 + w.re + 2 * w.re ^ 2) * (1 - w.re) := by
    have : (1 + w.re + 2 * w.re ^ 2) * (1 - w.re) - 1 = w.re ^ 2 * (1 - 2 * w.re) := by ring
    nlinarith [sq_nonneg w.re]
  have hexp_ge : 1 ≤ Real.exp (w.re + 2 * w.re ^ 2) * (1 - w.re) := by
    have h1 := Real.add_one_le_exp (w.re + 2 * w.re ^ 2); nlinarith
  have h1w_ge : Real.exp (-(w.re + 2 * ‖w‖ ^ 2)) ≤ ‖1 - w‖ := by
    have hre_sq : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs w.re]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm w) 2
    have h1 : Real.exp (-(w.re + 2 * ‖w‖ ^ 2)) ≤ Real.exp (-(w.re + 2 * w.re ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(w.re + 2 * w.re ^ 2)) ≤ 1 - w.re := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1_sub_re_pos,
        inv_le_iff_one_le_mul₀' h1_sub_re_pos]
      linarith
    have h3 : 1 - w.re ≤ ‖1 - w‖ := by
      have : (1 - w).re = 1 - w.re := by simp
      rw [← this]; exact Complex.re_le_norm _
    exact h1.trans (h2.trans h3)
  rw [norm_inv]
  have := inv_anti₀ (Real.exp_pos _) h1w_ge
  rwa [Real.exp_neg, inv_inv] at this
lemma tsum_primes_inv_sq_le_two :
    ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 2 := by
  refine Real.tsum_le_of_sum_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun F => ?_
  let M : ℕ := F.sup (fun p => (p : ℕ)) + 2
  have himg : ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-2 : ℝ) =
      ∑ n ∈ F.image (fun p : Nat.Primes => (p : ℕ)), (n : ℝ) ^ (-2 : ℝ) := by
    symm
    exact sum_image (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))
      (fun _ _ _ _ h => Subtype.ext h)
  rw [himg]
  have hsub : F.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Icc 2 M := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    exact mem_Icc.mpr ⟨p.prop.two_le, le_trans (Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp) (by omega)⟩
  calc ∑ n ∈ F.image (fun p : Nat.Primes => (p : ℕ)), (n : ℝ) ^ (-2 : ℝ)
      ≤ ∑ n ∈ Icc 2 M, (n : ℝ) ^ (-2 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ∑ n ∈ Icc 2 M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        refine sum_le_sum fun n hn => ?_
        rw [mem_Icc] at hn
        have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hn2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hpow : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
          rw [Real.rpow_neg hn2.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
        rw [hpow]
        have hdiff : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          have hs : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
          field_simp [hn1.ne', hn2.ne']; linarith
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [show ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sub_le n 1])
    _ = 1 - 1 / (M : ℝ) := by
        have htele : ∀ K : ℕ, 2 ≤ K →
            ∑ n ∈ Icc 2 K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (K : ℝ) := by
          intro K hK
          induction K, hK using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
              ext k; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc, sum_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]; ring
        exact htele M (by omega)
    _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
lemma euler_norm_bounds {f : ℕ →*₀ ℂ} {σ : ℝ} (hσ : 1 < σ)
    (hbd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ (-σ)) :
    Real.exp ((∑' p : Nat.Primes, (f p).re) - 2) ≤ ‖∑' n : ℕ, f n‖ ∧
    ‖∑' n : ℕ, f n‖ ≤ Real.exp ((∑' p : Nat.Primes, (f p).re) + 4) := by
  have hsum_f : Summable (fun n => ‖f n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [map_zero, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · exact hbd n (by omega)
  have heuler := EulerProduct.eulerProduct_completely_multiplicative hsum_f
  have hfp_half : ∀ p : Nat.Primes, ‖f p‖ ≤ 1 / 2 := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    calc ‖f p‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := hbd p p.prop.one_le
      _ ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  have hprod_bounds : ∀ N : ℕ,
      Real.exp ((∑ p ∈ N.primesBelow, (f p).re) - 2) ≤ ‖∏ p ∈ N.primesBelow, (1 - f p)⁻¹‖ ∧
      ‖∏ p ∈ N.primesBelow, (1 - f p)⁻¹‖ ≤ Real.exp ((∑ p ∈ N.primesBelow, (f p).re) + 4) := by
    intro N
    rw [norm_prod]
    have hsq_le2 : ∑ p ∈ N.primesBelow, ‖f p‖ ^ 2 ≤ 2 := by
      have hsub : ∑ p ∈ N.primesBelow, ‖f p‖ ^ 2 ≤ ∑ p ∈ N.primesBelow, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hp_p := Nat.prime_of_mem_primesBelow hp
        have h1 : ‖f p‖ ≤ (p : ℝ) ^ (-1 : ℝ) :=
          (hbd p hp_p.one_le).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_p.one_le) (by linarith))
        have h2 : ((p : ℝ) ^ (-1 : ℝ)) ^ 2 = (p : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [← h2]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hlift : ∑ p ∈ N.primesBelow, ((p : ℕ) : ℝ) ^ (-2 : ℝ) ≤
          ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
        let S : Finset Nat.Primes := N.primesBelow.attach.map
          ⟨fun p => ⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩,
           fun _ _ h => Subtype.ext (by injection h)⟩
        have heqS : ∑ p ∈ S, ((p : ℕ) : ℝ) ^ (-2 : ℝ) = ∑ p ∈ N.primesBelow, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
          rw [sum_map]
          exact sum_attach N.primesBelow (fun p => ((p : ℕ) : ℝ) ^ (-2 : ℝ))
        rw [← heqS]
        exact Summable.sum_le_tsum S (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (summable_primes_rpow (by norm_num))
      exact hsub.trans (hlift.trans tsum_primes_inv_sq_le_two)
    constructor
    · calc Real.exp ((∑ p ∈ N.primesBelow, (f p).re) - 2)
          ≤ Real.exp (∑ p ∈ N.primesBelow, ((f p).re - ‖f p‖ ^ 2)) := by
            rw [sum_sub_distrib]; exact Real.exp_le_exp.mpr (by linarith)
        _ = ∏ p ∈ N.primesBelow, Real.exp ((f p).re - ‖f p‖ ^ 2) := Real.exp_sum _ _
        _ ≤ ∏ p ∈ N.primesBelow, ‖(1 - f p)⁻¹‖ :=
            prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp =>
              norm_inv_one_sub_ge_exp (hfp_half ⟨p, Nat.prime_of_mem_primesBelow hp⟩)
    · calc ∏ p ∈ N.primesBelow, ‖(1 - f p)⁻¹‖
          ≤ ∏ p ∈ N.primesBelow, Real.exp ((f p).re + 2 * ‖f p‖ ^ 2) :=
            prod_le_prod (fun _ _ => norm_nonneg _) fun p hp =>
              norm_inv_one_sub_le_exp (hfp_half ⟨p, Nat.prime_of_mem_primesBelow hp⟩)
        _ = Real.exp (∑ p ∈ N.primesBelow, ((f p).re + 2 * ‖f p‖ ^ 2)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp ((∑ p ∈ N.primesBelow, (f p).re) + 4) := by
            rw [sum_add_distrib, ← mul_sum]
            exact Real.exp_le_exp.mpr (by linarith)
  have htend_re : Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, (f p).re) atTop
      (𝓝 (∑' p : Nat.Primes, (f p).re)) := by
    have hsum_nat : Summable (fun n : ℕ => if n.Prime then (f n).re else 0) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
      refine h1.of_norm_bounded fun n => ?_
      by_cases hn : n.Prime
      · rw [if_pos hn, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hbd n hn.one_le)
      · rw [if_neg hn, norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have htsum_eq : ∑' p : Nat.Primes, (f p).re = ∑' n : ℕ, if n.Prime then (f n).re else 0 := by
      have hsub := tsum_subtype_eq_of_support_subset
        (f := fun n : ℕ => if n.Prime then (f n).re else 0)
        (s := {n : ℕ | n.Prime}) (fun n hn => by
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
          exact hn.1)
      rw [← hsub]
      refine tsum_congr fun p => (if_pos p.prop).symm
    rw [htsum_eq]
    have ht := hsum_nat.hasSum.tendsto_sum_nat
    refine ht.congr fun N => ?_
    rw [← sum_filter]; rfl
  have htend_norm := heuler.norm
  constructor
  · exact le_of_tendsto_of_tendsto
      (Real.continuous_exp.continuousAt.tendsto.comp (htend_re.sub (tendsto_const_nhds (x := (2 : ℝ)))))
      htend_norm (Eventually.of_forall fun N => (hprod_bounds N).1)
  · exact le_of_tendsto_of_tendsto htend_norm
      (Real.continuous_exp.continuousAt.tendsto.comp (htend_re.add (tendsto_const_nhds (x := (4 : ℝ)))))
      (Eventually.of_forall fun N => (hprod_bounds N).2)
lemma tsum_primes_rpow_ge {σ : ℝ} (hσ : 1 < σ) :
    Real.log (1 / (σ - 1)) - 4 ≤ ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n => if n = 0 then 0 else (((n : ℝ) ^ (-σ) : ℝ) : ℂ)
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun a b => by
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), Complex.ofReal_mul] }
  have hbd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ (-σ) := by
    intro n hn
    dsimp [f]; rw [if_neg (by omega), Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hup := (euler_norm_bounds hσ hbd).2
  have hre : (fun p : Nat.Primes => (f p).re) = fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := by
    ext p; dsimp [f]; rw [if_neg p.prop.ne_zero, Complex.ofReal_re]
  rw [hre] at hup
  have hzeta_ge : 1 / (σ - 1) ≤ ‖∑' n : ℕ, f n‖ := by
    have hsum_R : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
      refine h1.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
      · rw [if_neg hn]
    have hcast_eq : ∑' n : ℕ, f n = ((∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      dsimp [f]; split_ifs <;> simp
    rw [hcast_eq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n => by split_ifs <;> positivity)]
    have hpart : ∀ N : ℕ, (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
      intro N
      have h1 : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
          ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_succ', if_pos rfl, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
        · intro k1 _ k2 _ h; omega
        · intro n hn; rw [mem_Icc] at hn; exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
        · intro k _; rw [if_neg (by omega)]
      rw [h1]
      have hstep : ∀ n ∈ Icc 1 N,
          (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) ≤ (n : ℝ) ^ (-σ) := by
        intro n hn
        rw [mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => -(t ^ (1 - σ)) / (σ - 1)) (x ^ (-σ)) x := by
          intro x hx
          have hx_pos : 0 < x := by
            rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
            exact lt_of_lt_of_le hn_pos hx.1
          have h1' := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx_pos.ne')).neg.div_const (σ - 1)
          have hval : -((1 - σ) * x ^ (1 - σ - 1)) / (σ - 1) = x ^ (-σ) := by
            rw [show 1 - σ - 1 = -σ by ring]
            have hne : σ - 1 ≠ 0 := by linarith
            field_simp [hne]; ring
          exact hval ▸ h1'
        have hint_c : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          intro x hx
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
          exact (Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le hn_pos hx.1).ne')).continuousWithinAt
        have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c
        have hle_int : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (-σ) ≤
            ∫ _x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℝ) ^ (-σ) :=
          intervalIntegral.integral_mono_on (by push_cast; linarith) hint_c intervalIntegrable_const
            fun x hx => Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
        have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [hlen, one_mul, hint_eq] at hle_int
        have hlhs : -(((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) - -((n : ℝ) ^ (1 - σ)) / (σ - 1) =
            ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by ring
        linarith
      have htele : ∀ K : ℕ, ∑ n ∈ Icc 1 K, (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) =
          (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        intro K
        induction K with
        | zero => simp
        | succ m ih =>
          have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext k; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp), ih]
          ring
      calc (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)
          = ∑ n ∈ Icc 1 N, (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) := (htele N).symm
        _ ≤ ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) := sum_le_sum hstep
    have ht1 : Tendsto (fun N : ℕ => (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1))
        atTop (𝓝 (1 / (σ - 1))) := by
      have h0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) atTop (𝓝 0) := by
        have htop : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp htop |>.congr fun N => by
          simp [show -(σ - 1) = 1 - σ by ring]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (σ - 1)
    have ht2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))
        atTop (𝓝 (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) :=
      hsum_R.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hpart)
  have hlog_le := Real.log_le_log (by positivity : 0 < 1 / (σ - 1)) (hzeta_ge.trans hup)
  rw [Real.log_exp] at hlog_le
  linarith
lemma euler_ratio_norm_le {f₁ f₂ : ℕ →*₀ ℂ} {σ : ℝ} (hσ : 1 < σ)
    (hbd₁ : ∀ n : ℕ, 1 ≤ n → ‖f₁ n‖ ≤ (n : ℝ) ^ (-σ))
    (hbd₂ : ∀ n : ℕ, 1 ≤ n → ‖f₂ n‖ ≤ (n : ℝ) ^ (-σ)) :
    ‖∑' n : ℕ, f₁ n‖ ≤
      ‖∑' n : ℕ, f₂ n‖ * Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := by
  have hsum1 : Summable (fun n => ‖f₁ n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [map_zero, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · exact hbd₁ n (by omega)
  have hsum2 : Summable (fun n => ‖f₂ n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [map_zero, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · exact hbd₂ n (by omega)
  have he1 := EulerProduct.eulerProduct_completely_multiplicative hsum1
  have he2 := EulerProduct.eulerProduct_completely_multiplicative hsum2
  have hsum_diff : Summable (fun p : Nat.Primes => 2 * ‖f₁ p - f₂ p‖) := by
    refine ((summable_primes_rpow hσ).mul_left 4).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    have htri : ‖f₁ p - f₂ p‖ ≤ ‖f₁ p‖ + ‖f₂ p‖ := norm_sub_le _ _
    have h1 := hbd₁ p p.prop.one_le
    have h2 := hbd₂ p p.prop.one_le
    linarith
  have hfin : ∀ N : ℕ,
      ‖∏ p ∈ N.primesBelow, (1 - f₁ p)⁻¹‖ ≤
        ‖∏ p ∈ N.primesBelow, (1 - f₂ p)⁻¹‖ *
          Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := by
    intro N
    have hfp1 : ∀ p ∈ N.primesBelow, ‖f₁ p‖ ≤ 1 / 2 := by
      intro p hp
      have hp_p := Nat.prime_of_mem_primesBelow hp
      calc ‖f₁ p‖ ≤ (p : ℝ) ^ (-σ) := hbd₁ p hp_p.one_le
        _ ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp_p.two_le) (by linarith)
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
    have hne1 : ∀ p ∈ N.primesBelow, 1 - f₁ p ≠ 0 := by
      intro p hp h
      have h1 : f₁ p = 1 := (sub_eq_zero.mp h).symm
      have hfp := hfp1 p hp
      rw [h1, norm_one] at hfp; linarith
    have hne2 : ∀ p ∈ N.primesBelow, 1 - f₂ p ≠ 0 := by
      intro p hp h
      have hp_p := Nat.prime_of_mem_primesBelow hp
      have h2eq : f₂ p = 1 := (sub_eq_zero.mp h).symm
      have h1 : ‖f₂ p‖ ≤ 1 / 2 := by
        calc ‖f₂ p‖ ≤ (p : ℝ) ^ (-σ) := hbd₂ p hp_p.one_le
          _ ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp_p.two_le) (by linarith)
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
      rw [h2eq, norm_one] at h1; linarith
    have hfactor : ∏ p ∈ N.primesBelow, (1 - f₁ p)⁻¹ =
        (∏ p ∈ N.primesBelow, (1 - f₂ p)⁻¹) * ∏ p ∈ N.primesBelow, ((1 - f₂ p) * (1 - f₁ p)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      rw [← mul_assoc, inv_mul_cancel₀ (hne2 p hp), one_mul]
    rw [hfactor, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_prod]
    have hstep : ∀ p ∈ N.primesBelow, ‖(1 - f₂ p) * (1 - f₁ p)⁻¹‖ ≤ Real.exp (2 * ‖f₁ p - f₂ p‖) := by
      intro p hp
      have hid : (1 - f₂ p) * (1 - f₁ p)⁻¹ = 1 + (f₁ p - f₂ p) * (1 - f₁ p)⁻¹ := by
        field_simp [hne1 p hp]; ring
      rw [hid]
      have h1_sub : 1 / 2 ≤ ‖1 - f₁ p‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (f₁ p)
        rw [norm_one] at htri
        linarith [hfp1 p hp]
      have hinv : ‖(1 - f₁ p)⁻¹‖ ≤ 2 := by
        rw [norm_inv]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1_sub
        linarith
      calc ‖1 + (f₁ p - f₂ p) * (1 - f₁ p)⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖(f₁ p - f₂ p) * (1 - f₁ p)⁻¹‖ := norm_add_le _ _
        _ = 1 + ‖f₁ p - f₂ p‖ * ‖(1 - f₁ p)⁻¹‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + ‖f₁ p - f₂ p‖ * 2 := by gcongr
        _ = 2 * ‖f₁ p - f₂ p‖ + 1 := by ring
        _ ≤ Real.exp (2 * ‖f₁ p - f₂ p‖) := Real.add_one_le_exp _
    calc ∏ p ∈ N.primesBelow, ‖(1 - f₂ p) * (1 - f₁ p)⁻¹‖
        ≤ ∏ p ∈ N.primesBelow, Real.exp (2 * ‖f₁ p - f₂ p‖) :=
          prod_le_prod (fun _ _ => norm_nonneg _) hstep
      _ = Real.exp (∑ p ∈ N.primesBelow, 2 * ‖f₁ p - f₂ p‖) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := by
          apply Real.exp_le_exp.mpr
          let S : Finset Nat.Primes := N.primesBelow.attach.map
            ⟨fun p => ⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩,
             fun _ _ h => Subtype.ext (by injection h)⟩
          have heqS : ∑ p ∈ S, 2 * ‖f₁ p - f₂ p‖ = ∑ p ∈ N.primesBelow, 2 * ‖f₁ p - f₂ p‖ := by
            rw [sum_map]
            exact sum_attach N.primesBelow (fun p => 2 * ‖f₁ p - f₂ p‖)
          rw [← heqS]
          exact Summable.sum_le_tsum S (fun _ _ => by positivity) hsum_diff
  exact le_of_tendsto_of_tendsto he1.norm (he2.norm.mul_const _) (Eventually.of_forall hfin)
lemma pretentious_triangle_pointwise {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    1 - (v * star w).re ≤ 2 * (1 - (u * star v).re) + 2 * (1 - (u * star w).re) := by
  have h1 : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖a - b‖ ^ 2 = 2 * (1 - (a * star b).re) := by
    intro a b ha hb
    have hsq : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
      ring
    rw [hsq, ha, hb]; ring
  have htri : ‖v - w‖ ≤ ‖v - u‖ + ‖u - w‖ := by
    have : v - w = (v - u) + (u - w) := by ring
    rw [this]; exact norm_add_le _ _
  have hsq_le : ‖v - w‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * ‖u - w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v - u‖ - ‖u - w‖), norm_nonneg (v - w), norm_nonneg (v - u), norm_nonneg (u - w)]
  have hsym : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
  rw [hsym, h1 v w hv hw, h1 u v hu hv, h1 u w hu hw] at hsq_le
  linarith
private lemma pretentious_prod_char_dist {X Y q q' : ℕ} [NeZero q] [NeZero q'] [NeZero (q * q')]
    (hYX : Y ≤ X) {Q : ℝ} (hqQ : (q : ℝ) ≤ Q) (hq'Q : (q' : ℝ) ≤ Q)
    {g : ℕ → ℂ} (hg : ∀ p, p.Prime → ‖g p‖ = 1)
    (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hdist : ∑ p ∈ (Icc 1 X).filter Nat.Prime,
      (1 - (g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) ≤ Q)
    (χ' : DirichletCharacter ℂ q') (t' : ℝ)
    (hdist' : ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
      (1 - (g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * t' * Real.log (p : ℝ))).re) / (p : ℝ) ≤ Q) :
    let ψ : DirichletCharacter ℂ (q * q') :=
      DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
      star (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) χ')
    ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
      (1 - (ψ (p : ZMod (q * q')) * Complex.exp (-Complex.I * ((t' - t : ℝ) : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) ≤
      4 * Q + 2 * Q ^ 2 := by
  intro ψ
  have hqstar_pos : 0 < q * q' := NeZero.pos (q * q')
  have hsplit : ∀ p ∈ (Icc 1 Y).filter Nat.Prime,
      (1 - (ψ (p : ZMod (q * q')) * Complex.exp (-Complex.I * ((t' - t : ℝ) : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) ≤
        (if p ∣ q * q' then (2 : ℝ) else
          2 * (1 - (g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) +
          2 * (1 - (g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ)) := by
    intro p hp
    have hp_p := (mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.pos
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.one_le
    by_cases hdvd : p ∣ q * q'
    · rw [if_pos hdvd]
      have hre_ge : -1 ≤ (ψ (p : ZMod (q * q')) * Complex.exp (-Complex.I * ((t' - t : ℝ) : ℂ) * Real.log (p : ℝ))).re := by
        have hnorm : ‖ψ (p : ZMod (q * q')) * Complex.exp (-Complex.I * ((t' - t : ℝ) : ℂ) * Real.log (p : ℝ))‖ ≤ 1 := by
          rw [norm_mul]
          have h2 : ‖Complex.exp (-Complex.I * ((t' - t : ℝ) : ℂ) * Real.log (p : ℝ))‖ = 1 := by
            rw [mul_assoc, ← Complex.ofReal_mul]; exact norm_exp_neg_I_mul _
          rw [h2, mul_one]; exact dirichlet_norm_le_one ψ _
        linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1]
      rw [div_le_iff₀ hp_pos]; nlinarith
    · rw [if_neg hdvd]
      have hcop_s : Nat.Coprime p (q * q') := hp_p.coprime_iff_not_dvd.mpr hdvd
      have hcop_q : Nat.Coprime p q := hcop_s.coprime_dvd_right (Nat.dvd_mul_right q q')
      have hcop_q' : Nat.Coprime p q' := hcop_s.coprime_dvd_right (Nat.dvd_mul_left q' q)
      have hu_q : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop_q
      have hu_q' : IsUnit (p : ZMod q') := (ZMod.isUnit_iff_coprime p q').mpr hcop_q'
      have hψ_val : ψ (p : ZMod (q * q')) = χ (p : ZMod q) * star (χ' (p : ZMod q')) := by
        change (DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ (p : ZMod (q * q'))) *
          star (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) χ' (p : ZMod (q * q'))) = _
        have hcopZ : IsCoprime (p : ℤ) (q * q' : ℕ) := by exact_mod_cast hcop_s
        have h1 : DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ (p : ZMod (q * q')) = χ (p : ZMod q) := by
          simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (Nat.dvd_mul_right q q') hcopZ
        have h2 : DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) χ' (p : ZMod (q * q')) = χ' (p : ZMod q') := by
          simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ' (Nat.dvd_mul_left q' q) hcopZ
        rw [h1, h2]
      let u : ℂ := g p
      let v : ℂ := χ (p : ZMod q) * Complex.exp (Complex.I * (t : ℂ) * Real.log (p : ℝ))
      let w : ℂ := χ' (p : ZMod q') * Complex.exp (Complex.I * (t' : ℂ) * Real.log (p : ℝ))
      have hu_n : ‖u‖ = 1 := hg p hp_p
      have hv_n : ‖v‖ = 1 := by
        dsimp [v]; rw [norm_mul, dirichlet_norm_eq_one_of_isUnit χ hu_q, mul_assoc, ← Complex.ofReal_mul,
          norm_exp_I_mul, mul_one]
      have hw_n : ‖w‖ = 1 := by
        dsimp [w]; rw [norm_mul, dirichlet_norm_eq_one_of_isUnit χ' hu_q', mul_assoc, ← Complex.ofReal_mul,
          norm_exp_I_mul, mul_one]
      have hpt := pretentious_triangle_pointwise hu_n hv_n hw_n
      have hstar_e : ∀ r : ℝ, star (Complex.exp (Complex.I * (r : ℂ) * Real.log (p : ℝ))) =
          Complex.exp (-Complex.I * (r : ℂ) * Real.log (p : ℝ)) := by
        intro r; rw [mul_assoc, ← Complex.ofReal_mul, star_exp_I_mul, Complex.ofReal_mul, mul_assoc]
      have hvw : v * star w = ψ (p : ZMod (q * q')) * Complex.exp (-Complex.I * ((t' - t : ℝ) : ℂ) * Real.log (p : ℝ)) := by
        rw [hψ_val]; dsimp [v, w]
        rw [map_mul (starRingEnd ℂ), ← Complex.star_def, hstar_e t']
        have hexp : Complex.exp (Complex.I * (t : ℂ) * Real.log (p : ℝ)) *
            Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ)) =
            Complex.exp (-Complex.I * ((t' - t : ℝ) : ℂ) * Real.log (p : ℝ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc χ (p : ZMod q) * Complex.exp (Complex.I * (t : ℂ) * Real.log (p : ℝ)) *
              (star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ)))
            = χ (p : ZMod q) * star (χ' (p : ZMod q')) *
              (Complex.exp (Complex.I * (t : ℂ) * Real.log (p : ℝ)) *
                Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ))) := by ring
          _ = _ := by rw [hexp]
      have huv : u * star v = g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ)) := by
        dsimp [u, v]; rw [map_mul (starRingEnd ℂ), ← Complex.star_def, hstar_e t]; ring
      have huw : u * star w = g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ)) := by
        dsimp [u, w]; rw [map_mul (starRingEnd ℂ), ← Complex.star_def, hstar_e t']; ring
      rw [hvw, huv, huw] at hpt
      have hdiv := div_le_div_of_nonneg_right hpt hp_pos.le
      linarith [show (2 * (1 - (g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ))).re) +
          2 * (1 - (g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ))).re)) / (p : ℝ) =
          2 * (1 - (g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) +
          2 * (1 - (g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) by ring]
  have h1_nonneg : ∀ p ∈ (Icc 1 X).filter Nat.Prime,
      0 ≤ (1 - (g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) := by
    intro p hp
    have hp_p := (mem_filter.mp hp).2
    have hnorm : ‖g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ))‖ ≤ 1 := by
      rw [norm_mul, norm_mul, hg p hp_p, one_mul, norm_star, mul_assoc, ← Complex.ofReal_mul,
        norm_exp_neg_I_mul, mul_one]
      exact dirichlet_norm_le_one χ _
    exact div_nonneg (by linarith [(Complex.re_le_norm _).trans hnorm]) (Nat.cast_nonneg _)
  have h2_nonneg : ∀ p ∈ (Icc 1 Y).filter Nat.Prime,
      0 ≤ (1 - (g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) := by
    intro p hp
    have hp_p := (mem_filter.mp hp).2
    have hnorm : ‖g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ))‖ ≤ 1 := by
      rw [norm_mul, norm_mul, hg p hp_p, one_mul, norm_star, mul_assoc, ← Complex.ofReal_mul,
        norm_exp_neg_I_mul, mul_one]
      exact dirichlet_norm_le_one χ' _
    exact div_nonneg (by linarith [(Complex.re_le_norm _).trans hnorm]) (Nat.cast_nonneg _)
  have hdvd_sum : ∑ p ∈ (Icc 1 Y).filter Nat.Prime, (if p ∣ q * q' then (2 : ℝ) else 0) ≤ 2 * Q ^ 2 := by
    rw [← sum_filter]
    have hsub : ((Icc 1 Y).filter Nat.Prime).filter (fun p => p ∣ q * q') ⊆ Icc 1 (q * q') := by
      intro p hp
      simp only [mem_filter, mem_Icc] at hp ⊢
      exact ⟨hp.1.1.1, Nat.le_of_dvd hqstar_pos hp.2⟩
    calc ∑ _p ∈ ((Icc 1 Y).filter Nat.Prime).filter (fun p => p ∣ q * q'), (2 : ℝ)
        = ((((Icc 1 Y).filter Nat.Prime).filter (fun p => p ∣ q * q')).card : ℝ) * 2 := by simp
      _ ≤ ((Icc 1 (q * q')).card : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by norm_num)
      _ = 2 * ((q * q' : ℕ) : ℝ) := by
          rw [Nat.card_Icc]; simp [show q * q' + 1 - 1 = q * q' by omega]; ring
      _ ≤ 2 * Q ^ 2 := by push_cast; nlinarith
  have hsubY : (Icc 1 Y).filter Nat.Prime ⊆ (Icc 1 X).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hYX)
  calc ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
        (1 - (ψ (p : ZMod (q * q')) * Complex.exp (-Complex.I * ((t' - t : ℝ) : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ)
      ≤ ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
          ((if p ∣ q * q' then (2 : ℝ) else 0) +
            2 * (1 - (g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) +
            2 * (1 - (g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        have hsp := hsplit p hp
        have hnn1 := h1_nonneg p (hsubY hp)
        have hnn2 := h2_nonneg p hp
        have h2a : 0 ≤ 2 * (1 - (g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) := by
          rw [mul_div_assoc]; positivity
        have h2b : 0 ≤ 2 * (1 - (g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) := by
          rw [mul_div_assoc]; positivity
        by_cases hd : p ∣ q * q'
        · rw [if_pos hd] at hsp ⊢; linarith
        · rw [if_neg hd] at hsp ⊢; linarith
    _ = (∑ p ∈ (Icc 1 Y).filter Nat.Prime, if p ∣ q * q' then (2 : ℝ) else 0) +
        2 * (∑ p ∈ (Icc 1 Y).filter Nat.Prime,
          (1 - (g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ)) +
        2 * (∑ p ∈ (Icc 1 Y).filter Nat.Prime,
          (1 - (g p * star (χ' (p : ZMod q')) * Complex.exp (-Complex.I * (t' : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ)) := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
        congr 1; congr 1
        · refine sum_congr rfl fun p _ => by ring
        · refine sum_congr rfl fun p _ => by ring
    _ ≤ 2 * Q ^ 2 + 2 * Q + 2 * Q := by
        have h1 : ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
            (1 - (g p * star (χ (p : ZMod q)) * Complex.exp (-Complex.I * (t : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) ≤ Q :=
          (sum_le_sum_of_subset_of_nonneg hsubY (fun p hp _ => h1_nonneg p hp)).trans hdist
        linarith
    _ = 4 * Q + 2 * Q ^ 2 := by ring
private lemma dirichletL_lower_of_pretentious {qstar Y : ℕ} [NeZero qstar] (hY : 3 ≤ Y)
    (ψ : DirichletCharacter ℂ qstar) {T D : ℝ}
    (hψ_dist : ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
      (1 - (ψ (p : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) ≤ D) :
    let σ : ℝ := 1 + 1 / Real.log (Y : ℝ)
    Real.exp (-(D + 50)) * Real.log (Y : ℝ) ≤
      ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod qstar) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖ := by
  intro σ
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have h3 : Real.exp 1 ≤ (Y : ℝ) := by
      linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hσ : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / Real.log (Y : ℝ) by positivity]
  let fψ : ℕ →*₀ ℂ :=
    { toFun := fun n => if n = 0 then 0 else ψ (n : ZMod qstar) * ((n : ℂ) ^ (-(σ + Complex.I * T)))
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun a b => by
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb]
        rw [Nat.cast_mul, Nat.cast_mul, map_mul,
          ← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
        ring }
  have hfψ_bd : ∀ n : ℕ, 1 ≤ n → ‖fψ n‖ ≤ (n : ℝ) ^ (-σ) := by
    intro n hn
    dsimp [fψ]; rw [if_neg (by omega), norm_mul, cpow_norm_natCast hn]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (dirichlet_norm_le_one ψ _)
  have heul := (euler_norm_bounds hσ hfψ_bd).1
  have hsum_all : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) := summable_primes_rpow hσ
  have hsum_f : Summable (fun p : Nat.Primes => (fψ p).re) :=
    hsum_all.of_norm_bounded fun p => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hfψ_bd p p.prop.one_le)
  let S : Finset Nat.Primes := ((Icc 1 Y).filter Nat.Prime).attach.map
    ⟨fun p => ⟨p.1, (mem_filter.mp p.2).2⟩,
     fun _ _ h => Subtype.ext (by injection h)⟩
  have hdiff_le : ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-σ) - (fψ p).re) ≤ D + 40 := by
    have hsum_diff : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) - (fψ p).re) := hsum_all.sub hsum_f
    have htail_sum : Summable (fun p : Nat.Primes =>
        if (p : ℕ) ≤ Y then (0 : ℝ) else 2 * ((p : ℕ) : ℝ) ^ (-σ)) :=
      (hsum_all.mul_left 2).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun p => by
        split_ifs
        · positivity
        · exact le_rfl)
    have hhead_support : ∀ p : Nat.Primes, p ∉ S →
        (if (p : ℕ) ≤ Y then
          (1 - (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
         else 0) = 0 := by
      intro p hp
      by_cases hle : (p : ℕ) ≤ Y
      · exfalso; apply hp
        simp only [S, Finset.mem_map, mem_attach, true_and]
        exact ⟨⟨(p : ℕ), mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.one_le, hle⟩, p.prop⟩⟩, rfl⟩
      · exact if_neg hle
    have hhead_sum : Summable (fun p : Nat.Primes =>
        if (p : ℕ) ≤ Y then
          (1 - (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
        else 0) := summable_of_ne_finset_zero hhead_support
    have hpt_le : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) - (fψ p).re ≤
        (if (p : ℕ) ≤ Y then
          (1 - (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
         else 0) +
        (if (p : ℕ) ≤ Y then (0 : ℝ) else 2 * ((p : ℕ) : ℝ) ^ (-σ)) := by
      intro p
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
      have hp_ge1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_le
      have hcpow_eq : (((p : ℕ) : ℂ) ^ (-(σ + Complex.I * T))) =
          ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ)) := by
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
          Complex.ofReal_log hp_pos.le, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hf_re : (fψ p).re = ((p : ℕ) : ℝ) ^ (-σ) *
          (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))).re := by
        dsimp [fψ]; rw [if_neg p.prop.ne_zero, hcpow_eq]
        have hmul : ψ ((p : ℕ) : ZMod qstar) *
            (((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))) =
            ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) *
              (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))) := by ring
        rw [hmul, Complex.re_ofReal_mul]
      by_cases hle : (p : ℕ) ≤ Y
      · rw [if_pos hle, if_pos hle, add_zero, hf_re]
        have h1_sub_nn : 0 ≤ 1 - (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))).re := by
          have hnorm : ‖ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))‖ ≤ 1 := by
            rw [norm_mul, mul_assoc, ← Complex.ofReal_mul, norm_exp_neg_I_mul, mul_one]
            exact dirichlet_norm_le_one ψ _
          linarith [(Complex.re_le_norm _).trans hnorm]
        have hpow_le : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / ((p : ℕ) : ℝ) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
        calc ((p : ℕ) : ℝ) ^ (-σ) - ((p : ℕ) : ℝ) ^ (-σ) *
              (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))).re
            = ((p : ℕ) : ℝ) ^ (-σ) *
              (1 - (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))).re) := by ring
          _ ≤ (1 / ((p : ℕ) : ℝ)) *
              (1 - (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))).re) :=
              mul_le_mul_of_nonneg_right hpow_le h1_sub_nn
          _ = _ := by ring
      · rw [if_neg hle, if_neg hle, zero_add]
        have h1 := (Complex.abs_re_le_norm (fψ p)).trans (hfψ_bd p p.prop.one_le)
        linarith [(abs_le.mp h1).1]
    have htsum_le := Summable.tsum_le_tsum hpt_le hsum_diff (hhead_sum.add htail_sum)
    rw [Summable.tsum_add hhead_sum htail_sum] at htsum_le
    have hhead_eq : ∑' p : Nat.Primes,
        (if (p : ℕ) ≤ Y then
          (1 - (ψ ((p : ℕ) : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log ((p : ℕ) : ℝ))).re) / ((p : ℕ) : ℝ)
         else 0) =
        ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
          (1 - (ψ (p : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) := by
      rw [tsum_eq_sum (s := S) hhead_support]
      simp only [S, sum_map]
      trans ∑ p ∈ ((Icc 1 Y).filter Nat.Prime).attach,
          (1 - (ψ (p.1 : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log (p.1 : ℝ))).re) / (p.1 : ℝ)
      · refine sum_congr rfl fun p _ => if_pos (mem_Icc.mp (mem_filter.mp p.2).1).2
      · exact sum_attach ((Icc 1 Y).filter Nat.Prime)
          (fun p : ℕ => (1 - (ψ (p : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ))
    have htail_le : ∑' p : Nat.Primes, (if (p : ℕ) ≤ Y then (0 : ℝ) else 2 * ((p : ℕ) : ℝ) ^ (-σ)) ≤ 40 := by
      have hrew : (fun p : Nat.Primes => if (p : ℕ) ≤ Y then (0 : ℝ) else 2 * ((p : ℕ) : ℝ) ^ (-σ)) =
          fun p : Nat.Primes => 2 * (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) := by
        ext p; split_ifs <;> ring
      rw [hrew, tsum_mul_left]
      linarith [tsum_primes_gt_rpow_le hY]
    linarith [htsum_le, hhead_eq, hψ_dist, htail_le]
  have htsum_all := tsum_primes_rpow_ge hσ
  have h1_sub : 1 / (σ - 1) = Real.log (Y : ℝ) := by
    dsimp [σ]; rw [add_sub_cancel_left, one_div_one_div]
  rw [h1_sub] at htsum_all
  rw [Summable.tsum_sub hsum_all hsum_f] at hdiff_le
  have hexp_eq : Real.exp (-(D + 50)) * Real.log (Y : ℝ) = Real.exp (Real.log (Real.log (Y : ℝ)) - (D + 50)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith), mul_comm]
  rw [hexp_eq]
  exact (Real.exp_le_exp.mpr (by linarith)).trans heul

theorem prove_R1_H2_R1_H1 : OMA.R_Erdos67_erdos_67_R1_H2_R1.H1 := by
  intro Q δ M hQ hδ0 hδ1 hM
  let cQ : ℝ := Real.exp (-(M + 50))
  have hcQ_pos : 0 < cQ := Real.exp_pos _
  let K : ℕ := max 3 ⌈16 / (cQ * δ)⌉₊
  have hK3 : 3 ≤ K := le_max_left _ _
  have hK_ge : 16 / (cQ * δ) ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
  let qMax : ℕ := ⌊Q ^ 2⌋₊
  have hL_all : ∀ qstar ∈ Icc 1 qMax,
      ∃ C_q T_q : ℝ, 1 ≤ T_q ∧ 0 ≤ C_q ∧
        ∀ (ψ : DirichletCharacter ℂ qstar) (σ T : ℝ), 1 < σ → T_q ≤ |T| →
          ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod qstar) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
            (2 / (K : ℝ)) * Real.log |T| + C_q := by
    intro qstar hqstar
    have : NeZero qstar := ⟨by have := (mem_Icc.mp hqstar).1; omega⟩
    have hper : ∀ ψ : DirichletCharacter ℂ qstar,
        ∃ C T₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ C ∧
          ∀ (σ T : ℝ), 1 < σ → T₀ ≤ |T| →
            ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod qstar) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
              (2 / (K : ℝ)) * Real.log |T| + C :=
      fun ψ => norm_dirichletL_le_div_K ψ K hK3
    choose Cψ Tψ hTψ hCψ hbdψ using hper
    refine ⟨∑ ψ : DirichletCharacter ℂ qstar, Cψ ψ,
      max 1 (∑ ψ : DirichletCharacter ℂ qstar, Tψ ψ),
      le_max_left _ _, sum_nonneg (fun ψ _ => hCψ ψ), ?_⟩
    intro ψ σ T hσ hT
    have hT1 : Tψ ψ ≤ |T| :=
      le_trans (single_le_sum (fun ψ' _ => by linarith [hTψ ψ']) (mem_univ ψ))
        (le_trans (le_max_right _ _) hT)
    have hC1 : Cψ ψ ≤ ∑ ψ' : DirichletCharacter ℂ qstar, Cψ ψ' :=
      single_le_sum (fun ψ' _ => hCψ ψ') (mem_univ ψ)
    exact (hbdψ ψ σ T hσ hT1).trans (by linarith)
  choose Cq Tq hTq hCq hbdq using hL_all
  let CL : ℝ := ∑ qstar ∈ Icc 1 qMax, if h : qstar ∈ Icc 1 qMax then Cq qstar h else 0
  let TL : ℝ := max 10 (∑ qstar ∈ Icc 1 qMax, if h : qstar ∈ Icc 1 qMax then Tq qstar h else 0)
  have hCL_nn : 0 ≤ CL := sum_nonneg fun qstar h => by simp only [h, ↓reduceDIte]; exact hCq qstar h
  have hTL_ge10 : 10 ≤ TL := le_max_left _ _
  let X₀R : ℝ := max (max Q 100) (max ((TL + 10) ^ (1 / δ))
    (Real.exp (100 * (CL + Real.log (2 * Q) + 10) / (cQ * δ) + 10 / δ)))
  refine ⟨⌈X₀R⌉₊, ?_⟩
  intro X hX_nat q q' χ χ' t t' hq1 hqQ hq'1 hq'Q hT_ge hT_le
  have hX : X₀R ≤ (X : ℝ) := (Nat.le_ceil X₀R).trans (by exact_mod_cast hX_nat)
  by_contra hle
  push Not at hle
  let Y : ℕ := ⌊(X : ℝ) ^ δ⌋₊
  have hX_ge100 : 100 ≤ (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hXδ_ge : TL + 10 ≤ (X : ℝ) ^ δ := by
    have h1 : (TL + 10) ^ (1 / δ) ≤ (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
    have hTL_pos : 0 < TL + 10 := by linarith
    calc TL + 10 = ((TL + 10) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul hTL_pos.le, one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ (X : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h1 hδ0.le
  have hY_ge3 : 3 ≤ Y := Nat.le_floor (by norm_num; linarith [hXδ_ge, hTL_ge10])
  have hY_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ δ ≤ (Y : ℝ) := by linarith [Nat.lt_floor_add_one ((X : ℝ) ^ δ)]
  let T : ℝ := t' - t
  let qstar : ℕ := q * q'
  have hqstar1 : 1 ≤ qstar := Nat.mul_pos (by omega) (by omega)
  have hqstar_le : qstar ≤ qMax := by
    refine Nat.le_floor ?_
    have : (qstar : ℝ) = (q : ℝ) * (q' : ℝ) := by dsimp [qstar]; push_cast; rfl
    rw [this]; nlinarith
  have hqstar_mem : qstar ∈ Icc 1 qMax := mem_Icc.mpr ⟨hqstar1, hqstar_le⟩
  have : NeZero qstar := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  let ψ : DirichletCharacter ℂ qstar :=
    DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ *
    star (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) χ')
  have hψ_val : ∀ p ∈ (Icc 1 Y).filter Nat.Prime,
      ψ (p : ZMod qstar) = χ (p : ZMod q) * star (χ' (p : ZMod q')) := by
    intro p hp
    have hp_p := (mem_filter.mp hp).2
    by_cases hdvd : p ∣ q * q'
    · have hnu : ¬ IsUnit (p : ZMod (q * q')) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        exact hp_p.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
      have hlhs : ψ (p : ZMod qstar) = 0 := MulChar.map_nonunit ψ hnu
      rw [hlhs]
      rcases hp_p.dvd_mul.mp hdvd with h1 | h2
      · have hnu1 : ¬ IsUnit (p : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hc
          exact hp_p.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h1)
        rw [MulChar.map_nonunit χ hnu1, zero_mul]
      · have hnu2 : ¬ IsUnit (p : ZMod q') := by
          rw [ZMod.isUnit_iff_coprime]
          intro hc
          exact hp_p.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2)
        rw [MulChar.map_nonunit χ' hnu2, star_zero, mul_zero]
    · have hcop_s : Nat.Coprime p (q * q') := hp_p.coprime_iff_not_dvd.mpr hdvd
      have hcopZ : IsCoprime (p : ℤ) (q * q' : ℕ) := by exact_mod_cast hcop_s
      have h1 : DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ (p : ZMod (q * q')) = χ (p : ZMod q) := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (Nat.dvd_mul_right q q') hcopZ
      have h2 : DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) χ' (p : ZMod (q * q')) = χ' (p : ZMod q') := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ' (Nat.dvd_mul_left q' q) hcopZ
      change (DirichletCharacter.changeLevel (Nat.dvd_mul_right q q') χ (p : ZMod (q * q'))) *
        star (DirichletCharacter.changeLevel (Nat.dvd_mul_left q' q) χ' (p : ZMod (q * q'))) = _
      rw [h1, h2]
  have hψ_dist : ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
      (1 - (ψ (p : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) ≤ M := by
    have heq : ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
        (1 - (ψ (p : ZMod qstar) * Complex.exp (-Complex.I * (T : ℂ) * Real.log (p : ℝ))).re) / (p : ℝ) =
      ∑ p ∈ (Icc 1 Y).filter Nat.Prime,
        (1 - (χ (p : ZMod q) * star (χ' (p : ZMod q')) *
          Complex.exp (-Complex.I * (t' - t) * Real.log (p : ℝ))).re) / (p : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      rw [hψ_val p hp]
      dsimp only [T]
      push_cast
      rfl
    rw [heq]
    exact hle
  have hL_lb := dirichletL_lower_of_pretentious hY_ge3 ψ hψ_dist
  let σ : ℝ := 1 + 1 / Real.log (Y : ℝ)
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have h3 : Real.exp 1 ≤ (Y : ℝ) := by
      linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY_ge3]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hσ : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / Real.log (Y : ℝ) by positivity]
  have hT_ge_Tq : Tq qstar hqstar_mem ≤ |T| := by
    have h1 : Tq qstar hqstar_mem ≤ ∑ q' ∈ Icc 1 qMax, if h : q' ∈ Icc 1 qMax then Tq q' h else 0 := by
      have := single_le_sum (f := fun q' => if h : q' ∈ Icc 1 qMax then Tq q' h else 0)
        (fun q' hq' => by simp only [hq', ↓reduceDIte]; linarith [hTq q' hq']) hqstar_mem
      simpa only [hqstar_mem, ↓reduceDIte] using this
    have h2 : Tq qstar hqstar_mem ≤ TL := h1.trans (le_max_right _ _)
    linarith [hXδ_ge, hT_ge]
  have hL_ub : ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod qstar) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖ ≤
      (2 / (K : ℝ)) * Real.log |T| + CL := by
    have h1 := hbdq qstar hqstar_mem ψ σ T hσ hT_ge_Tq
    have hCq_le : Cq qstar hqstar_mem ≤ CL := by
      have := single_le_sum (f := fun q' => if h : q' ∈ Icc 1 qMax then Cq q' h else 0)
        (fun q' hq' => by simp only [hq', ↓reduceDIte]; exact hCq q' hq') hqstar_mem
      simpa only [hqstar_mem, ↓reduceDIte] using this
    exact h1.trans (by linarith)
  have hlogX_ge : 100 * (CL + Real.log (2 * Q) + 10) / (cQ * δ) + 10 / δ ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (100 * (CL + Real.log (2 * Q) + 10) / (cQ * δ) + 10 / δ) ≤ (X : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogY_lb : (δ / 2) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 : Real.log ((1 / 2 : ℝ) * (X : ℝ) ^ δ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by positivity) hY_ge_half
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX_pos] at h1
    have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
    have hδlogX : 10 ≤ δ * Real.log (X : ℝ) := by
      have h10 : 10 / δ ≤ Real.log (X : ℝ) := by
        have : 0 ≤ 100 * (CL + Real.log (2 * Q) + 10) / (cQ * δ) := by
          have : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith); positivity
        linarith
      rwa [div_le_iff₀ hδ0, mul_comm] at h10
    linarith
  have hlogT_ub : Real.log |T| ≤ Real.log (2 * Q) + Real.log (X : ℝ) := by
    calc Real.log |T| ≤ Real.log (2 * Q * (X : ℝ)) := Real.log_le_log (by linarith) hT_le
      _ = Real.log (2 * Q) + Real.log (X : ℝ) := Real.log_mul (by positivity) hX_pos.ne'
  have h2K : 2 / (K : ℝ) ≤ (cQ * δ) / 8 := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [div_le_iff₀ hKpos]
    have h1 : 16 ≤ (K : ℝ) * (cQ * δ) := (div_le_iff₀ (by positivity)).mp hK_ge
    linarith
  have hlog2Q_nn : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
  have h2K_le1 : 2 / (K : ℝ) ≤ 1 := by
    have hK3R : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
    rw [div_le_one (by linarith)]; linarith
  have hcontra1 : (cQ * δ / 2) * Real.log (X : ℝ) ≤ (cQ * δ / 8) * Real.log (X : ℝ) + Real.log (2 * Q) + CL := by
    have h1 : (cQ * δ / 2) * Real.log (X : ℝ) ≤ cQ * Real.log (Y : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogY_lb hcQ_pos.le; linarith
    have h2 : (2 / (K : ℝ)) * Real.log |T| ≤ (cQ * δ / 8) * Real.log (X : ℝ) + Real.log (2 * Q) := by
      calc (2 / (K : ℝ)) * Real.log |T|
          ≤ (2 / (K : ℝ)) * (Real.log (2 * Q) + Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogT_ub (by positivity)
        _ = (2 / (K : ℝ)) * Real.log (2 * Q) + (2 / (K : ℝ)) * Real.log (X : ℝ) := by ring
        _ ≤ 1 * Real.log (2 * Q) + (cQ * δ / 8) * Real.log (X : ℝ) := by
            have ha := mul_le_mul_of_nonneg_right h2K_le1 hlog2Q_nn
            have hb := mul_le_mul_of_nonneg_right h2K hlogX_nn
            linarith
        _ = (cQ * δ / 8) * Real.log (X : ℝ) + Real.log (2 * Q) := by ring
    have hlb' : cQ * Real.log (Y : ℝ) ≤
        ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod qstar) * ((n : ℂ) ^ (-(σ + Complex.I * T)))‖ := hL_lb
    linarith [h1, hlb', hL_ub, h2]
  have hcontra2 : 100 * (CL + Real.log (2 * Q) + 10) ≤ (cQ * δ) * Real.log (X : ℝ) := by
    have h1 : 100 * (CL + Real.log (2 * Q) + 10) / (cQ * δ) ≤ Real.log (X : ℝ) := by
      linarith [hlogX_ge, show (0 : ℝ) ≤ 10 / δ by positivity]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  linarith
end

end E67H2

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R1_H2_R1.H1 :=
  E67H2.prove_R1_H2_R1_H1
