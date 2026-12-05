import OMAStatements.S_mo_224014

open OMA.S_mo_224014

private lemma count_coeff (n d : ℕ) : PowerSeries.coeff d (F n) = (partitions n d : ℂ) := by
  cases n with
  | zero => simp [F, partitions, PowerSeries.coeff_one]
  | succ n =>
    let A : PowerSeries ℂ := 1 - PowerSeries.X^(n+1)
    have hc : PowerSeries.constantCoeff A ≠ 0 := by simp [A]
    have hm : F (n+1) * A = F n := by
      simp only [F, Finset.prod_range_succ]
      rw [mul_assoc, PowerSeries.inv_mul_cancel A hc, mul_one]
    have h := congrArg (PowerSeries.coeff d) hm
    change PowerSeries.coeff d (F (n+1) * (1-PowerSeries.X^(n+1))) = _ at h
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', count_coeff n d] at h
    rw [partitions, Nat.cast_add]
    by_cases hd : n+1 ≤ d
    · rw [if_pos hd, count_coeff (n+1) (d-(n+1))] at h
      rw [if_pos hd]; linear_combination h
    · rw [if_neg hd, sub_zero] at h
      simpa [hd] using h
termination_by n+d

private lemma root_norm {ζ : ℂ} {k : ℕ} (h : ζ^(k+1) = 1) : ‖ζ‖ = 1 :=
  (isOfFinOrder_iff_pow_eq_one.mpr ⟨k+1, by omega, h⟩).norm_eq_one

private lemma clear_den (m : ℕ) (r z : ℂ) (hz : z ≠ 0) :
    den m (r/z) =
      (∏ j ∈ Finset.range m, (z^(j+1)-r^(j+1))) / z^(D m) := by
  rw [D, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib, den]
  apply Finset.prod_congr rfl
  intro i hi
  rw [div_pow]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_224014.main := by
  classical
  intro n m
  refine ⟨fun d => by simp [hadamard, count_coeff], ?_⟩
  intro hm r hr hr1
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd : 1 ≤ D m := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp [D, Finset.sum_range_succ]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [clear_den m r z hz, cleared]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
    rw [hk, Nat.add_sub_cancel_left, pow_add, pow_one]
    generalize den n (↑r*z) = a
    generalize (∏ j ∈ Finset.range m, (z^(j+1)-(r:ℂ)^(j+1))) = b
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, hz, field]
  · simp [cleared, den, hr', Finset.prod_ne_zero_iff]
  · intro z
    rw [cleared, mul_eq_zero]
    constructor
    · rintro (hi | hj)
      · obtain ⟨i, hi, h⟩ := Finset.prod_eq_zero_iff.mp hi
        have hζ : ((r : ℂ)*z)^(i+1) = 1 := (sub_eq_zero.mp h).symm
        refine Or.inr ⟨i, Finset.mem_range.mp hi, r*z, hζ, ?_, ?_⟩
        · field_simp
        · have hn := root_norm hζ
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hn
          apply (eq_div_iff hr.ne').mpr; linarith
      · obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.mp hj
        have hζ : (z/(r:ℂ))^(j+1) = 1 := by rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hr')]; exact sub_eq_zero.mp h
        refine Or.inl ⟨j, Finset.mem_range.mp hj, z/r, hζ, ?_, ?_⟩
        · field_simp
        · have hn := root_norm hζ
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_eq_one_iff_eq hr.ne'] at hn
          exact hn
    · rintro (⟨j, hj, ζ, hζ, rfl, _⟩ | ⟨i, hi, ζ, hζ, rfl, _⟩)
      · exact Or.inr (Finset.prod_eq_zero_iff.mpr ⟨j, Finset.mem_range.mpr hj, by simp [mul_pow,hζ]⟩)
      · apply Or.inl
        apply Finset.prod_eq_zero_iff.mpr
        exact ⟨i, Finset.mem_range.mpr hi, by rw [show (r : ℂ) * (ζ / r) = ζ by field_simp, hζ, sub_self]⟩
