import OMAStatements.S_mo_363828
import Mathlib

open OMA.S_mo_363828

private lemma choose_half_succ (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * Ring.choose (1 / 2 : ℝ) (k + 1) =
      Ring.choose (1 / 2 : ℝ) k * ((1 / 2 : ℝ) - k) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) (k + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, h0] at h1
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul] at h1
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hfac
  linarith

private lemma abs_choose_half_le_one (k : ℕ) : |Ring.choose (1 / 2 : ℝ) k| ≤ 1 := by
  induction k with
  | zero =>
    rw [Ring.choose_zero_right]
    norm_num
  | succ k ih =>
    have hrec := choose_half_succ k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 : |((k + 1 : ℕ) : ℝ)| * |Ring.choose (1 / 2 : ℝ) (k + 1)| =
        |Ring.choose (1 / 2 : ℝ) k| * |(1 / 2 : ℝ) - k| := by
      rw [← abs_mul, ← abs_mul, hrec]
    rw [abs_of_pos hk_pos] at h1
    have hbound : |(1 / 2 : ℝ) - k| ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have h2 : ((k + 1 : ℕ) : ℝ) * |Ring.choose (1 / 2 : ℝ) (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * 1 := by
      calc ((k + 1 : ℕ) : ℝ) * |Ring.choose (1 / 2 : ℝ) (k + 1)|
          = |Ring.choose (1 / 2 : ℝ) k| * |(1 / 2 : ℝ) - k| := h1
        _ ≤ 1 * ((k + 1 : ℕ) : ℝ) :=
            mul_le_mul ih hbound (abs_nonneg _) (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * 1 := by ring
    exact le_of_mul_le_mul_left h2 hk_pos

private lemma sum_antidiagonal_choose_half (k : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      Ring.choose (1 / 2 : ℝ) p.1 * Ring.choose (1 / 2 : ℝ) p.2 =
      if k = 0 then 1 else if k = 1 then 1 else 0 := by
  have hmul : PowerSeries.binomialSeries ℝ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) =
      PowerSeries.binomialSeries ℝ (1 / 2 : ℝ) * PowerSeries.binomialSeries ℝ (1 / 2 : ℝ) :=
    PowerSeries.binomialSeries_add (1 / 2 : ℝ) (1 / 2 : ℝ)
  have hcoeff := congrArg (PowerSeries.coeff k) hmul
  rw [PowerSeries.coeff_mul] at hcoeff
  simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at hcoeff
  rw [← hcoeff]
  have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  rw [h1, Ring.choose_natCast]
  rcases k with _ | _ | k
  · simp
  · simp
  · simp [Nat.choose_eq_zero_of_lt]

private lemma exists_left_inv_one_sub_of_mem_jacobson {A : Type*} [Ring A] {a : A}
    (ha : a ∈ Ring.jacobson A) (b : A) : ∃ u : A, u * (1 - b * a) = 1 := by
  have htop : Ideal.span ({1 - b * a} : Set A) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({1 - b * a} : Set A)) hne
    have h1 : 1 - b * a ∈ M := hle (Ideal.subset_span (Set.mem_singleton _))
    have hba : b * a ∈ M :=
      Ring.jacobson_le_of_isMaximal M (Ideal.mul_mem_left (Ring.jacobson A) b ha)
    have hone : (1 : A) ∈ M := by
      have := M.add_mem h1 hba
      simpa using this
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M hone isUnit_one)
  have h1 : (1 : A) ∈ Ideal.span ({1 - b * a} : Set A) := by
    rw [htop]
    trivial
  rcases Submodule.mem_span_singleton.mp h1 with ⟨u, hu⟩
  exact ⟨u, hu⟩

private lemma isUnit_one_sub_mul_of_mem_jacobson {A : Type*} [Ring A] {a : A}
    (ha : a ∈ Ring.jacobson A) (b : A) : IsUnit (1 - b * a) := by
  obtain ⟨u, hu⟩ := exists_left_inv_one_sub_of_mem_jacobson ha b
  have hu_eq : u = 1 - (-u * b) * a := by
    have : u * (1 - b * a) = u - u * b * a := by noncomm_ring
    rw [this] at hu
    calc u = (u - u * b * a) + u * b * a := by abel
      _ = 1 + u * b * a := by rw [hu]
      _ = 1 - (-u * b) * a := by noncomm_ring
  obtain ⟨v, hv⟩ := exists_left_inv_one_sub_of_mem_jacobson ha (-u * b)
  rw [← hu_eq] at hv
  have hv_eq : v = 1 - b * a := by
    calc v = v * 1 := (mul_one v).symm
      _ = v * (u * (1 - b * a)) := by rw [hu]
      _ = (v * u) * (1 - b * a) := (mul_assoc _ _ _).symm
      _ = 1 * (1 - b * a) := by rw [hv]
      _ = 1 - b * a := one_mul _
  rw [hv_eq] at hv
  exact ⟨⟨1 - b * a, u, hv, hu⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_363828.main := by
  intro A _ _ _ _ _ _ hJ
  obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  refine ⟨x, hx0, fun n => ?_⟩
  let y : A := star x * x
  let a : A := -((n : A) * y)
  have hyJ : y ∈ Ring.jacobson A := Ideal.mul_mem_left (Ring.jacobson A) (star x) hxJ
  have haJ : a ∈ Ring.jacobson A := by
    change -(↑n * y) ∈ Ring.jacobson A
    rw [← neg_mul]
    exact Ideal.mul_mem_left (Ring.jacobson A) (-(n : A)) hyJ
  have ha_star : star a = a := by
    simp only [a, y, star_neg, star_mul, star_star, star_natCast]
    rw [Nat.cast_comm]
  have hspec : ∀ z ∈ spectrum ℂ a, z = 0 := by
    intro z hz
    by_contra hz0
    rw [spectrum.mem_iff] at hz
    apply hz
    have hmul : algebraMap ℂ A z - a = algebraMap ℂ A z * (1 - algebraMap ℂ A z⁻¹ * a) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz0, map_one, one_mul]
    rw [hmul]
    have hu1 : IsUnit (algebraMap ℂ A z) := (IsUnit.mk0 z hz0).map (algebraMap ℂ A)
    have hu2 : IsUnit (1 - algebraMap ℂ A z⁻¹ * a) :=
      isUnit_one_sub_mul_of_mem_jacobson haJ (algebraMap ℂ A z⁻¹)
    exact hu1.mul hu2
  have hrad : spectralRadius ℂ a = 0 := by
    rw [spectralRadius]
    simp only [ENNReal.iSup_eq_zero]
    intro z hz
    simp [hspec z hz]
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  rw [hrad] at htend
  have hev_lt : ∀ᶠ k : ℕ in Filter.atTop,
      ENNReal.ofReal (‖a ^ k‖ ^ (1 / (k : ℝ))) < ENNReal.ofReal (1 / 2 : ℝ) :=
    htend.eventually (gt_mem_nhds (by positivity))
  have hev_norm : ∀ᶠ k : ℕ in Filter.atTop, ‖a ^ k‖ ≤ (1 / 2 : ℝ) ^ k := by
    filter_upwards [hev_lt, Filter.eventually_ge_atTop 1] with k hk hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hlt : ‖a ^ k‖ ^ (1 / (k : ℝ)) < 1 / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hk
    have hpow : (‖a ^ k‖ ^ (1 / (k : ℝ))) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hlt.le k
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne',
      Real.rpow_one] at hpow
    exact hpow
  let f : ℕ → A := fun k => ((Ring.choose (1 / 2 : ℝ) k : ℝ) : ℂ) • a ^ k
  have hf_norm : Summable (fun k => ‖f k‖) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun k => (1 / 2 : ℝ) ^ k)
      summable_geometric_two ?_
    filter_upwards [hev_norm] with k hk
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖f k‖ = ‖((Ring.choose (1 / 2 : ℝ) k : ℝ) : ℂ)‖ * ‖a ^ k‖ := norm_smul _ _
      _ = |Ring.choose (1 / 2 : ℝ) k| * ‖a ^ k‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * (1 / 2 : ℝ) ^ k :=
          mul_le_mul (abs_choose_half_le_one k) hk (norm_nonneg _) zero_le_one
      _ = (1 / 2 : ℝ) ^ k := one_mul _
  let w : A := ∑' k, f k
  have hw_star : star w = w := by
    change star (∑' k, f k) = ∑' k, f k
    rw [tsum_star]
    congr 1
    ext k
    simp only [f, star_smul, Complex.star_def, Complex.conj_ofReal, star_pow, ha_star]
  have hw_sq : w * w = 1 + a := by
    change (∑' k, f k) * (∑' k, f k) = 1 + a
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hf_norm]
    have hterm : ∀ k : ℕ,
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p.1 * f p.2 =
          if k = 0 then (1 : A) else if k = 1 then a else 0 := by
      intro k
      have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p.1 * f p.2 =
          ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            Ring.choose (1 / 2 : ℝ) p.1 * Ring.choose (1 / 2 : ℝ) p.2 : ℝ) : ℂ) • a ^ k := by
        rw [Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        simp only [f, smul_mul_smul_comm, ← pow_add, hp', Complex.ofReal_mul]
      rw [h1, sum_antidiagonal_choose_half k]
      rcases k with _ | _ | k
      · simp
      · simp
      · simp
    simp_rw [hterm]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  refine ⟨1, fun _ => w, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hw_star, hw_sq, a, y,
    sub_eq_add_neg]
