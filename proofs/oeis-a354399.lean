import OMAStatements.S_oeis_a354399

namespace A354399
open OMA.S_oeis_a354399 PowerSeries Finset

/- The binomial convolution for factorial-scaled coefficients gives the divisibility of
   the coefficients of tanh. In the exponential recurrence, the term from the quadratic
   coefficient is odd after division by 2ⁿ, and every other term is even. -/

private noncomputable def seriesExp {K : Type*} [Field K] [Algebra ℚ K]
    (s : PowerSeries K) : PowerSeries K := (PowerSeries.exp K).subst s

private theorem coeff_seriesExp {K : Type*} [Field K] [Algebra ℚ K]
    {s : PowerSeries K} (hs : s.constantCoeff = 0) (n : ℕ) :
    coeff n (seriesExp s) =
      ∑ m ∈ range (n+1), coeff n (s^m) / (m.factorial : K) := by
  rw [seriesExp, coeff_subst' (HasSubst.of_constantCoeff_zero' hs),
    finsum_eq_finsetSum_of_support_subset (s := range (n+1))]
  · simp [div_eq_mul_inv, mul_comm]
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! h
    apply hm
    have hz : coeff n (s^m) = 0 :=
      coeff_of_lt_order n ((by exact_mod_cast (show n < m by omega) :
        (n : ℕ∞) < m).trans_le (le_order_pow_of_constantCoeff_eq_zero m hs))
    simp [hz]

private theorem derivative_seriesExp {K : Type*} [Field K] [Algebra ℚ K]
    {s : PowerSeries K} (hs : s.constantCoeff = 0) :
    derivative K (seriesExp s) = derivative K s * seriesExp s := by
  rw [seriesExp, derivative_subst (HasSubst.of_constantCoeff_zero' hs), derivative_exp, mul_comm]

private theorem constantCoeff_seriesExp {K : Type*} [Field K] [Algebra ℚ K]
    {s : PowerSeries K} (hs : s.constantCoeff = 0) :
    (seriesExp s).constantCoeff = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_seriesExp hs]
  simp

private noncomputable def tanhS : PowerSeries ℚ := sinhS * coshS⁻¹

private theorem constantCoeff_coshS : coshS.constantCoeff = 1 := by
  norm_num [← coeff_zero_eq_constantCoeff, coshS]

private theorem constantCoeff_tanhS : tanhS.constantCoeff = 0 := by
  rw [tanhS, map_mul, ← coeff_zero_eq_constantCoeff_apply]
  simp [sinhS]

private theorem constantCoeff_g : g.constantCoeff = 0 := by
  simp [g]

private theorem derivative_sinhS : derivative ℚ sinhS = coshS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS, coshS, coeff_mk, Nat.odd_add_one, Nat.not_odd_iff_even]
  split_ifs with h
  · rw [Nat.factorial_succ]
    push_cast
    field_simp
  · simp

private theorem derivative_coshS : derivative ℚ coshS = sinhS := by
  ext n
  rw [coeff_derivative]
  simp only [sinhS, coshS, coeff_mk, Nat.even_add_one, Nat.not_even_iff_odd]
  split_ifs with h
  · rw [Nat.factorial_succ]
    push_cast
    field_simp
  · simp

private theorem derivative_tanhS : derivative ℚ tanhS = 1 - tanhS ^ 2 := by
  have hc : coshS * coshS⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_coshS]; norm_num)
  rw [tanhS, Derivation.leibniz, derivative_sinhS, derivative_inv', derivative_coshS]
  calc
    _ = coshS * coshS⁻¹ - (sinhS * coshS⁻¹)^2 := by
      simp only [smul_eq_mul]
      ring
    _ = _ := by rw [hc]

private noncomputable def egfCoeff (s : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n s

private theorem egfCoeff_derivative (s : PowerSeries ℚ) (n : ℕ) :
    egfCoeff (derivative ℚ s) n = egfCoeff s (n+1) := by
  simp only [egfCoeff, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  ring

private theorem egfCoeff_mul (s t : PowerSeries ℚ) (n : ℕ) :
    egfCoeff (s*t) n =
      ∑ j ∈ range (n+1), (n.choose j : ℚ) * egfCoeff s j * egfCoeff t (n-j) := by
  simp only [egfCoeff, coeff_mul, Finset.mul_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have h := congrArg (fun x : ℕ => (x : ℚ))
    (Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  push_cast at h
  rw [← h]
  ring

private theorem egfCoeff_tanhS_even (n : ℕ) (hn : Even n) : egfCoeff tanhS n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [egfCoeff, coeff_zero_eq_constantCoeff, constantCoeff_tanhS]
    | succ n =>
      have ho : Odd n := by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using hn
      rw [← egfCoeff_derivative, derivative_tanhS]
      have h : egfCoeff (1 - tanhS ^ 2) n = egfCoeff (1 : PowerSeries ℚ) n -
          egfCoeff (tanhS ^ 2) n := by simp [egfCoeff, mul_sub]
      rw [h, pow_two, egfCoeff_mul]
      have hn0 : n ≠ 0 := by intro e; simp [e] at ho
      simp only [egfCoeff, coeff_one, if_neg hn0, mul_zero, zero_sub, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      by_cases he : Even j
      · have hh := ih j (Nat.lt_succ_of_le hj') he
        simp [egfCoeff] at hh
        simp [hh]
      · have hk : Even (n-j) := by
          rw [Nat.not_even_iff_odd, Nat.odd_iff] at he
          rw [Nat.even_iff]
          have := Nat.odd_iff.mp ho
          omega
        have hh := ih (n-j) (by omega) hk
        simp [egfCoeff] at hh
        simp [hh]

private theorem tanhS_odd_rec (n : ℕ) (hn : 0 < n) :
    egfCoeff tanhS (2*n+1) =
      -∑ j ∈ range (2*n+1), ((2*n).choose j : ℚ) *
        egfCoeff tanhS j * egfCoeff tanhS (2*n-j) := by
  have hn' : 2*n ≠ 0 := by omega
  rw [← egfCoeff_derivative, derivative_tanhS]
  change ((2*n).factorial : ℚ) * coeff (2*n) (1 - tanhS ^ 2) = _
  rw [map_sub, coeff_one, if_neg hn', zero_sub, mul_neg]
  change -egfCoeff (tanhS ^ 2) (2*n) = _
  rw [pow_two, egfCoeff_mul]

private theorem egfCoeff_tanhS_one : egfCoeff tanhS 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, ← egfCoeff_derivative, derivative_tanhS]
  simp [egfCoeff, coeff_zero_eq_constantCoeff, constantCoeff_tanhS]

private theorem pow_dvd_choose_of_odd {m n j : ℕ}
    (hm : 0 < m) (hj : Odd j) (hn : 2^m ∣ n) : 2^m ∣ n.choose j := by
  obtain ⟨j, rfl⟩ := hj
  have h := Nat.add_one_mul_choose_eq (n-1) (2*j)
  by_cases hn0 : n = 0
  · rw [hn0, Nat.choose_eq_zero_of_lt (by omega)]
    exact dvd_zero _
  have h' : (n-1)+1 = n := by omega
  rw [h'] at h
  have hc : Nat.Coprime (2^m) (2*j+1) :=
    (Nat.coprime_pow_left_iff hm ..).2 (Nat.coprime_two_left.2 ⟨j, by omega⟩)
  apply hc.dvd_mul_right.mp
  rw [← h]
  exact dvd_mul_of_dvd_left hn _

private theorem sum_eq_mul_int {s : Finset ℕ} {r : ℚ} {f : ℕ → ℚ}
    (h : ∀ i ∈ s, ∃ z : ℤ, f i = r * (z : ℚ)) :
    ∃ z : ℤ, ∑ i ∈ s, f i = r * (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨z, hz⟩ := h j (mem_insert_self _ _)
    obtain ⟨w, hw⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    exact ⟨z+w, by rw [sum_insert hj, hz, hw, Int.cast_add, mul_add]⟩

private theorem tanh_term {n j m : ℕ} (hj : j ≤ 2*n) (hm : 0 < m)
    (ih : ∀ k < n, ∃ z : ℤ, egfCoeff tanhS (2*k+1) = (2:ℚ)^k * (z:ℚ))
    (hn : 0 < n) (hd : 2^m ∣ 2*n) :
    ∃ z : ℤ, ((2*n).choose j : ℚ) * egfCoeff tanhS j *
      egfCoeff tanhS (2*n-j) = (2:ℚ)^(n-1+m) * (z:ℚ) := by
  rcases Nat.even_or_odd j with he | ho
  · exact ⟨0, by simp [egfCoeff_tanhS_even _ he]⟩
  obtain ⟨a, ha⟩ := ho
  let b := n-1-a
  have hj' : j = 2*a+1 := by omega
  have hk : 2*n-j = 2*b+1 := by dsimp [b]; omega
  have hab : a+b = n-1 := by dsimp [b]; omega
  obtain ⟨x, hx⟩ := ih a (by omega)
  obtain ⟨y, hy⟩ := ih b (by omega)
  obtain ⟨c, hc⟩ := pow_dvd_choose_of_odd hm (show Odd j from ⟨a, ha⟩) hd
  refine ⟨(c:ℤ)*x*y, ?_⟩
  rw [hk, show egfCoeff tanhS j = _ from hj'.symm ▸ hx, hy, hc]
  push_cast
  rw [← hab, pow_add, pow_add]
  ring

private theorem tanh_odd_div (n : ℕ) :
    ∃ z : ℤ, egfCoeff tanhS (2*n+1) = (2:ℚ)^n * (z:ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨1, by subst n; simpa using egfCoeff_tanhS_one⟩
    rw [tanhS_odd_rec n (by omega)]
    have hd : 2^1 ∣ 2*n := by simp
    obtain ⟨z, hz⟩ := sum_eq_mul_int (fun j hj =>
      tanh_term (Nat.lt_succ_iff.mp (mem_range.mp hj)) Nat.one_pos ih (by omega) hd)
    exact ⟨-z, by rw [hz, show n-1+1=n by omega, Int.cast_neg, mul_neg]⟩

private theorem tanh_odd_div_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    ∃ z : ℤ, egfCoeff tanhS (2*n+1) = (2:ℚ)^(n+1) * (z:ℚ) := by
  rw [tanhS_odd_rec n hn]
  have hd : 2^2 ∣ 2*n := by obtain ⟨u, hu⟩ := he; exact ⟨u, by omega⟩
  obtain ⟨z, hz⟩ := sum_eq_mul_int (fun j hj =>
    tanh_term (Nat.lt_succ_iff.mp (mem_range.mp hj)) (by decide : 0 < 2)
      (fun k _ => tanh_odd_div k) hn hd)
  exact ⟨-z, by rw [hz, show n-1+2=n+1 by omega, Int.cast_neg, mul_neg]⟩

private theorem egfCoeff_g_succ (n : ℕ) :
    egfCoeff g (n+1) = (n+1 : ℚ) * egfCoeff tanhS n := by
  change _ * coeff (n+1) (X * tanhS) = _
  rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul']
  simp [egfCoeff, Nat.factorial_succ, mul_assoc]

private theorem egfCoeff_g_two : egfCoeff g 2 = 2 := by
  rw [show (2 : ℕ) = 1+1 by rfl, egfCoeff_g_succ, egfCoeff_tanhS_one]
  norm_num

private theorem egfCoeff_g_even_div {n : ℕ} (hn : 0 < n) :
    ∃ z : ℤ, egfCoeff g (2*n+2) = (2:ℚ)^(n+2) * (z:ℚ) := by
  rw [show 2*n+2 = (2*n+1)+1 by omega, egfCoeff_g_succ]
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨z, hz⟩ := tanh_odd_div_even hn he
    refine ⟨(n+1 : ℤ)*z, ?_⟩
    rw [hz, pow_succ _ (n+1)]
    push_cast
    ring
  · obtain ⟨u, hu⟩ := ho
    obtain ⟨z, hz⟩ := tanh_odd_div n
    refine ⟨(u+1 : ℤ)*z, ?_⟩
    rw [hz, pow_add, show n=2*u+1 by omega]
    push_cast
    ring

private theorem A009273_eq_egf (n : ℕ) :
    A009273 n = egfCoeff (seriesExp g) (2*n) := by
  rw [egfCoeff, coeff_seriesExp constantCoeff_g]
  rfl

private theorem A009273_odd (n : ℕ) :
    ∃ z : ℤ, Odd z ∧ A009273 n = (2:ℚ)^n * (z:ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨1, odd_one, ?_⟩
      simp [A009273_eq_egf, egfCoeff, coeff_zero_eq_constantCoeff,
        constantCoeff_seriesExp constantCoeff_g]
    | succ n =>
      rw [A009273_eq_egf, show 2*(n+1)=(2*n+1)+1 by omega, ← egfCoeff_derivative,
        derivative_seriesExp constantCoeff_g, egfCoeff_mul]
      simp only [egfCoeff_derivative]
      let f (i : ℕ) := ((2*n+1).choose i : ℚ) * egfCoeff g (i+1) *
        egfCoeff (seriesExp g) (2*n+1-i)
      change ∃ z : ℤ, Odd z ∧ ∑ i ∈ range (2*n+1+1), f i = (2:ℚ)^(n+1) * (z:ℚ)
      have hr : 1 ∈ range (2*n+1+1) := mem_range.mpr (by omega)
      have ht (i : ℕ) (hi : i ∈ (range (2*n+1+1)).erase 1) :
          ∃ z : ℤ, f i = (2:ℚ)^(n+2) * (z:ℚ) := by
        have hi' := mem_erase.mp hi
        have hi'' := mem_range.mp hi'.2
        rcases Nat.even_or_odd i with he | ho
        · exact ⟨0, by simp [f, egfCoeff_g_succ, egfCoeff_tanhS_even _ he]⟩
        obtain ⟨j, hj⟩ := ho
        have hji : i = 2*j+1 := by omega
        obtain ⟨z, hz⟩ := egfCoeff_g_even_div (n := j) (by omega)
        obtain ⟨w, _, hw⟩ := ih (n-j) (by omega)
        refine ⟨(((2*n+1).choose i : ℕ) : ℤ)*z*w, ?_⟩
        have he : 2*n+1-i = 2*(n-j) := by omega
        dsimp [f]
        rw [he, ← A009273_eq_egf, hw, show i+1=2*j+2 by omega, hz]
        push_cast
        rw [← show (j+2)+(n-j) = n+2 by omega, pow_add]
        ring
      obtain ⟨z, hz⟩ := sum_eq_mul_int ht
      obtain ⟨w, hwo, hw⟩ := ih n (by omega)
      have hf : f 1 = (2:ℚ)^(n+1) * (((2*n+1 : ℤ)*w : ℤ) : ℚ) := by
        dsimp [f]
        rw [Nat.choose_one_right, egfCoeff_g_two,
          ← A009273_eq_egf, hw, pow_succ]
        push_cast
        ring
      refine ⟨(2*n+1 : ℤ)*w+2*z, ?_, ?_⟩
      · apply Odd.add_even ((show Odd (2*n+1 : ℤ) from ⟨n, by ring⟩).mul hwo)
        exact ⟨z, by ring⟩
      · rw [← Finset.sum_erase_add _ _ hr, hz, hf, pow_succ (2:ℚ) (n+1)]
        push_cast
        ring

private theorem A009273_ne_zero (n : ℕ) : A009273 n ≠ 0 := by
  obtain ⟨z, hz, he⟩ := A009273_odd n
  rw [he]
  refine mul_ne_zero (by positivity) ?_
  have h : z ≠ 0 := by obtain ⟨k, hk⟩ := hz; omega
  exact_mod_cast h


/- After rescaling the even powers, the exponent is 2z C′(z)/C(z), where C is the
   rescaled cosine series. Factoring C(z) as (1 − z)D(z) isolates the exponent
   −2z/(1 − z). -/
section Generating

open Filter Topology

private theorem series_eq_of_derivative {K : Type*} [Field K] [CharZero K]
    {f h s : PowerSeries K} (hf : derivative K f = s*f)
    (hh : derivative K h = s*h) (hz : f.constantCoeff = h.constantCoeff) : f = h := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using hz
    | succ n =>
      apply mul_right_cancel₀ (show (n+1 : K) ≠ 0 by
        rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr n.succ_ne_zero)
      rw [← coeff_derivative, ← coeff_derivative, hf, hh, coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih (n-j) (by omega)]

private theorem seriesExp_add {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    {f h : PowerSeries K} (hf : f.constantCoeff = 0) (hh : h.constantCoeff = 0) :
    seriesExp (f+h) = seriesExp f * seriesExp h := by
  have ha : (f+h).constantCoeff = 0 := by simp [hf, hh]
  apply series_eq_of_derivative (derivative_seriesExp ha)
  · rw [Derivation.leibniz, derivative_seriesExp hf, derivative_seriesExp hh, map_add]
    simp only [smul_eq_mul]
    ring
  · simp [constantCoeff_seriesExp, hf, hh, ha]

private theorem map_series_inv {K L : Type*} [Field K] [Field L]
    (φ : PowerSeries K →+* PowerSeries L) {s : PowerSeries K}
    (hs : s.constantCoeff ≠ 0) (hφ : (φ s).constantCoeff ≠ 0) :
    φ s⁻¹ = (φ s)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one hφ).mpr
  rw [← map_mul, PowerSeries.inv_mul_cancel _ hs, map_one]

private noncomputable def euler {K : Type*} [Field K] (s : PowerSeries K) : PowerSeries K :=
  X * derivative K s

private theorem coeff_euler {K : Type*} [Field K] (s : PowerSeries K) (n : ℕ) :
    coeff n (euler s) = (n:K) * coeff n s := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private theorem constantCoeff_euler {K : Type*} [Field K] (s : PowerSeries K) :
    (euler s).constantCoeff = 0 := by simp [euler]

private theorem euler_mul {K : Type*} [Field K] (f h : PowerSeries K) :
    euler (f*h) = euler f*h + f*euler h := by
  rw [euler, Derivation.leibniz]
  simp only [euler, smul_eq_mul]
  ring

private noncomputable def coshEven : PowerSeries ℚ :=
  PowerSeries.mk (fun n => 1 / ((2*n).factorial : ℚ))

private theorem coshEven_const : coshEven.constantCoeff = 1 := by
  norm_num [coshEven, ← coeff_zero_eq_constantCoeff]

private theorem expand_coshEven :
    expand 2 (by decide) coshEven = coshS := by
  ext m
  rcases Nat.even_or_odd m with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [show m=2*j by omega, coeff_expand_mul]
    simp [coshEven, coshS]
  · have hm : ¬ 2 ∣ m := by simp [Nat.two_dvd_ne_zero]; omega
    rw [coeff_expand_of_not_dvd _ _ _ hm]
    simp [coshS, show ¬ Even m by rw [Nat.even_iff]; omega]

private theorem expand_euler_coshEven :
    expand 2 (by decide) (C (2 : ℚ) * euler coshEven) = X * sinhS := by
  ext m
  have h : X * sinhS = euler coshS := by rw [euler, derivative_coshS]
  rw [h, coeff_euler]
  rcases Nat.even_or_odd m with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [show m=2*j by omega, coeff_expand_mul, coeff_C_mul, coeff_euler,
      ← expand_coshEven, coeff_expand_mul]
    push_cast
    ring
  · have hm : ¬ 2 ∣ m := by simp [Nat.two_dvd_ne_zero]; omega
    rw [coeff_expand_of_not_dvd _ _ _ hm, ← expand_coshEven, coeff_expand_of_not_dvd _ _ _ hm,
      mul_zero]

private noncomputable def logarithmicDerivative {K : Type*} [Field K]
    (s : PowerSeries K) : PowerSeries K := C (2 : K) * euler s * s⁻¹

private theorem constantCoeff_logarithmicDerivative {K : Type*} [Field K] (s : PowerSeries K) :
    (logarithmicDerivative s).constantCoeff = 0 := by
  simp [logarithmicDerivative, constantCoeff_euler]

private theorem expand_logarithmicDerivative :
    expand 2 (by decide) (logarithmicDerivative coshEven) = g := by
  rw [logarithmicDerivative, map_mul, expand_euler_coshEven,
    map_inv_of_expand, expand_coshEven, g, mul_assoc]
where
  map_inv_of_expand :
      expand 2 (by decide) coshEven⁻¹ = (expand 2 (by decide) coshEven)⁻¹ :=
    map_series_inv (expand 2 (by decide)).toRingHom
      (by rw [coshEven_const]; norm_num)
      (by change (expand 2 (by decide) coshEven).constantCoeff ≠ 0
          rw [expand_coshEven, constantCoeff_coshS]; norm_num)

private noncomputable def lambda : ℝ := (Real.pi / 2)^2

private theorem lambda_nonneg : 0 ≤ lambda := sq_nonneg _

private noncomputable def normalizeSeries : PowerSeries ℚ →+* PowerSeries ℝ :=
  (rescale (-lambda)).comp (PowerSeries.map (Rat.castHom ℝ))

private theorem coeff_normalizeSeries (s : PowerSeries ℚ) (n : ℕ) :
    coeff n (normalizeSeries s) = (-lambda)^n * ((coeff n s : ℚ) : ℝ) := by
  rw [normalizeSeries, RingHom.comp_apply, coeff_rescale, coeff_map]
  rfl

private theorem constantCoeff_normalizeSeries (s : PowerSeries ℚ) :
    (normalizeSeries s).constantCoeff = (s.constantCoeff : ℝ) := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_normalizeSeries, pow_zero, one_mul]

private theorem normalizeSeries_exp {s : PowerSeries ℚ} (hs : s.constantCoeff = 0) :
    normalizeSeries (seriesExp s) = seriesExp (normalizeSeries s) := by
  ext n
  rw [coeff_normalizeSeries, coeff_seriesExp hs, coeff_seriesExp (by simp [constantCoeff_normalizeSeries, hs])]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← map_pow, coeff_normalizeSeries]
  ring

private theorem normalizeSeries_logarithmicDerivative :
    normalizeSeries (logarithmicDerivative coshEven) =
      logarithmicDerivative (normalizeSeries coshEven) := by
  have hc : (normalizeSeries coshEven).constantCoeff = 1 := by
    simp [constantCoeff_normalizeSeries, coshEven_const]
  have he (s : PowerSeries ℚ) : normalizeSeries (euler s) = euler (normalizeSeries s) := by
    ext n
    simp [coeff_normalizeSeries, coeff_euler, mul_left_comm]
  have htwo : normalizeSeries (C (2 : ℚ)) = C (2 : ℝ) := by
    exact map_natCast normalizeSeries 2
  rw [logarithmicDerivative, map_mul, map_mul, htwo, he, map_series_inv normalizeSeries
    (by rw [coshEven_const]; norm_num) (by rw [hc]; norm_num), logarithmicDerivative]

private noncomputable def normalizedCos : PowerSeries ℝ := normalizeSeries coshEven

private noncomputable def normalizedExp : PowerSeries ℝ :=
  seriesExp (logarithmicDerivative normalizedCos)

private theorem coeff_normalizedCos (n : ℕ) :
    coeff n normalizedCos = (-lambda)^n / ((2*n).factorial : ℝ) := by
  simp [normalizedCos, coeff_normalizeSeries, coshEven, div_eq_mul_inv]

private theorem normalizedCos_const : normalizedCos.constantCoeff = 1 := by
  simp [normalizedCos, constantCoeff_normalizeSeries, coshEven_const]

private theorem coeff_normalizedExp (n : ℕ) :
    coeff n normalizedExp = (-lambda)^n * (A009273 n : ℝ) / ((2*n).factorial : ℝ) := by
  have he : expand 2 (by decide) (seriesExp (logarithmicDerivative coshEven)) = seriesExp g := by
    have h := PowerSeries.expand_subst 2 (by decide) (HasSubst.of_constantCoeff_zero'
      (constantCoeff_logarithmicDerivative coshEven)) (PowerSeries.exp ℚ)
    change expand 2 (by decide) (seriesExp (logarithmicDerivative coshEven)) =
      (PowerSeries.exp ℚ).subst (expand 2 (by decide) (logarithmicDerivative coshEven)) at h
    rwa [expand_logarithmicDerivative] at h
  have h := congrArg (coeff (2*n)) he
  rw [coeff_expand_mul] at h
  rw [normalizedExp, normalizedCos, ← normalizeSeries_logarithmicDerivative,
    ← normalizeSeries_exp (constantCoeff_logarithmicDerivative _),
    coeff_normalizeSeries, h, A009273_eq_egf, egfCoeff]
  push_cast
  field_simp

private noncomputable def regularCos : PowerSeries ℝ :=
  PowerSeries.mk (fun n => ∑ j ∈ range (n+1), coeff j normalizedCos)

private theorem regularCos_const : regularCos.constantCoeff = 1 := by
  simp [regularCos, ← coeff_zero_eq_constantCoeff_apply, coeff_normalizedCos]

private theorem normalizedCos_factor : normalizedCos = (1-X) * regularCos := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [coeff_zero_X_mul, regularCos]
  | succ n =>
    rw [coeff_succ_X_mul, regularCos, coeff_mk, coeff_mk, Finset.sum_range_succ, add_sub_cancel_left]

private noncomputable def modelExponent : PowerSeries ℝ := logarithmicDerivative (1-X)
private noncomputable def remainderExponent : PowerSeries ℝ := logarithmicDerivative regularCos
private noncomputable def modelSeries : PowerSeries ℝ := seriesExp modelExponent
private noncomputable def remainderSeries : PowerSeries ℝ := seriesExp remainderExponent

private theorem normalizedExp_factor : normalizedExp = modelSeries * remainderSeries := by
  have h1 : (1-X : PowerSeries ℝ).constantCoeff ≠ 0 := by simp
  have h2 : regularCos.constantCoeff ≠ 0 := by simp [regularCos_const]
  have hm := PowerSeries.mul_inv_cancel _ h1
  have hd := PowerSeries.mul_inv_cancel _ h2
  have hh : logarithmicDerivative normalizedCos = modelExponent + remainderExponent := by
    rw [normalizedCos_factor, logarithmicDerivative, euler_mul, modelExponent,
      remainderExponent, logarithmicDerivative, logarithmicDerivative]
    have hi : ((1-X)*regularCos)⁻¹ = (1-X)⁻¹ * regularCos⁻¹ := by
      symm
      apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [regularCos_const])).2
      rw [mul_mul_mul_comm, PowerSeries.inv_mul_cancel _ h1, PowerSeries.inv_mul_cancel _ h2,
        one_mul]
    rw [hi, mul_add, add_mul, show C (2:ℝ) * (euler (1-X)*regularCos) *
        ((1-X)⁻¹ * regularCos⁻¹) =
        C (2:ℝ) * euler (1-X) * (1-X)⁻¹ * (regularCos * regularCos⁻¹) by ring,
      hd, mul_one, show C (2:ℝ) * ((1-X)*euler regularCos) *
        ((1-X)⁻¹ * regularCos⁻¹) =
        C (2:ℝ) * euler regularCos * regularCos⁻¹ * ((1-X) * (1-X)⁻¹) by ring,
      hm, mul_one]
  rw [normalizedExp, hh]
  exact seriesExp_add (f := modelExponent) (h := remainderExponent)
    (constantCoeff_logarithmicDerivative _) (constantCoeff_logarithmicDerivative _)

end Generating

/- Since C(1) = 0, the coefficients of D are the negatives of the tails of C.
   Their geometric bounds give absolute convergence of the remaining exponential
   on a disk of radius greater than one. Its value at one is positive. -/
section Remainder

open Filter Topology

private theorem lambda_bound : lambda ≤ 5/2 := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi / 2)
    (show Real.pi / 2 ≤ (63/40:ℝ) by linarith [Real.pi_lt_d2]) 2
  unfold lambda
  norm_num at h
  linarith

private theorem norm_coeff_normalizedCos (n : ℕ) :
    ‖coeff n normalizedCos‖ = lambda^n / ((2*n).factorial : ℝ) := by
  rw [coeff_normalizedCos, norm_div, norm_pow, norm_neg, Real.norm_of_nonneg lambda_nonneg,
    Real.norm_of_nonneg (by positivity)]

private theorem hasSum_normalizedCos : HasSum (fun n => coeff n normalizedCos) 0 := by
  rw [← Real.cos_pi_div_two]
  convert Real.hasSum_cos (Real.pi / 2) using 1
  funext n
  rw [coeff_normalizedCos, lambda, neg_pow, ← pow_mul]

private theorem norm_coeff_normalizedCos_succ (n : ℕ) :
    ‖coeff (n+1) normalizedCos‖ =
      lambda * ‖coeff n normalizedCos‖ / ((2*(n:ℝ)+2)*(2*n+1)) := by
  rw [norm_coeff_normalizedCos, norm_coeff_normalizedCos,
    show 2*(n+1)=(2*n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

private theorem norm_coeff_normalizedCos_bound (n : ℕ) :
    ‖coeff (n+2) normalizedCos‖ ≤ (1/3:ℝ)*(1/12)^n := by
  induction n with
  | zero =>
    rw [norm_coeff_normalizedCos]
    norm_num
    nlinarith [mul_nonneg lambda_nonneg (sub_nonneg.mpr lambda_bound)]
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega, norm_coeff_normalizedCos_succ, pow_succ]
    have hn : (0:ℝ) ≤ n := by positivity
    have hden : 30 ≤ (2*((n+2:ℕ):ℝ)+2)*(2*(n+2:ℕ)+1) := by
      push_cast
      nlinarith [sq_nonneg (n:ℝ)]
    calc
      _ ≤ ((5/2:ℝ) * ‖coeff (n+2) normalizedCos‖) / 30 := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hden |>.trans' 
        gcongr
        exact lambda_bound
      _ ≤ _ := by
        calc
          _ ≤ ((5/2:ℝ)*((1/3)*(1/12)^n))/30 := by gcongr
          _ = _ := by ring

private theorem norm_coeff_regularCos_bound (n : ℕ) :
    ‖coeff (n+1) regularCos‖ ≤ (3/8:ℝ)*(1/12)^n := by
  have hg (j : ℕ) : ‖coeff (j+(n+2)) normalizedCos‖ ≤
      ((1/3:ℝ)*(1/12)^n)*(1/12)^j := by
    have h := norm_coeff_normalizedCos_bound (n+j)
    rw [pow_add, ← mul_assoc] at h
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  have hgeo := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/12)
    (by norm_num : (1/12:ℝ) < 1))).mul_left ((1/3:ℝ)*(1/12)^n)
  have hnorm := hgeo.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg
  have h := hasSum_normalizedCos.summable.sum_add_tsum_nat_add (n+2)
  rw [hasSum_normalizedCos.tsum_eq] at h
  have hd : coeff (n+1) regularCos = -∑' j, coeff (j+(n+2)) normalizedCos := by
    rw [regularCos, coeff_mk, eq_neg_iff_add_eq_zero]
    exact h
  rw [hd, norm_neg]
  calc
    _ ≤ ∑' j, ‖coeff (j+(n+2)) normalizedCos‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := hnorm.tsum_le_tsum hg hgeo.summable
    _ = (4/11:ℝ)*(1/12)^n := by rw [hgeo.tsum_eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem norm_coeff_regularCos_rescale_two (n : ℕ) :
    ‖coeff (n+1) (rescale (2:ℝ) regularCos)‖ ≤ (3/4:ℝ)*(1/6)^n := by
  rw [coeff_rescale, norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ (2:ℝ)^(n+1)*((3/8:ℝ)*(1/12)^n) := by gcongr; exact norm_coeff_regularCos_bound n
    _ = _ := by rw [pow_succ, show (1/6:ℝ)=2*(1/12) by norm_num, mul_pow]; ring

private theorem coeff_mul_range {K : Type*} [Semiring K] (f h : PowerSeries K) (n : ℕ) :
    coeff n (f*h) = ∑ j ∈ range (n+1), coeff j f * coeff (n-j) h := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem norm_coeff_inv_le_one {s : PowerSeries ℝ} (h0 : s.constantCoeff = 1)
    (h : ∀ n : ℕ, ∑ j ∈ range n, ‖coeff (j+1) s‖ ≤ 1) :
    ∀ n, ‖coeff n s⁻¹‖ ≤ 1 := by
  let t := PowerSeries.mk (fun n => coeff (n+1) s)
  have hst : s = 1 + X*t := by
    have hh := sub_const_eq_X_mul_shift s
    rw [h0, map_one] at hh
    exact (sub_eq_iff_eq_add'.mp hh)
  have hu := PowerSeries.mul_inv_cancel s (by rw [h0]; norm_num)
  have he : s⁻¹ + X*(t*s⁻¹) = 1 := calc
    _ = (1+X*t)*s⁻¹ := by ring
    _ = _ := by rw [← hst, hu]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, h0]
    | succ n =>
      have hh := congrArg (coeff (n+1)) he
      simp only [map_add, coeff_succ_X_mul, coeff_one, Nat.add_one_ne_zero, if_false] at hh
      rw [eq_neg_of_add_eq_zero_left hh, norm_neg, coeff_mul_range]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj => ?_)).trans (h (n+1)))
      rw [coeff_mk, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (ih _ (by omega))

private theorem norm_coeff_regularCos_inv_two (n : ℕ) :
    ‖coeff n (rescale (2:ℝ) regularCos⁻¹)‖ ≤ 1 := by
  rw [map_series_inv (rescale (2:ℝ))
    (by rw [regularCos_const]; norm_num) (by
      simp [← coeff_zero_eq_constantCoeff_apply, regularCos, coeff_normalizedCos])]
  apply norm_coeff_inv_le_one
  · simp [← coeff_zero_eq_constantCoeff_apply, regularCos, coeff_normalizedCos]
  · intro j
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/6)
      (by norm_num : (1/6:ℝ) < 1)).mul_left (3/4)
    calc
      _ ≤ ∑ i ∈ range j, (3/4:ℝ)*(1/6)^i :=
        Finset.sum_le_sum (fun i _ => norm_coeff_regularCos_rescale_two i)
      _ ≤ ∑' i : ℕ, (3/4:ℝ)*(1/6)^i := hg.summable.sum_le_tsum _ (fun _ _ => by positivity)
      _ = 9/10 := by rw [hg.tsum_eq]; norm_num
      _ ≤ _ := by norm_num

private theorem norm_coeff_rescale_three_halves (s : PowerSeries ℝ) (n : ℕ) :
    ‖coeff n (rescale (3/2:ℝ) s)‖ = (3/4:ℝ)^n * ‖coeff n (rescale (2:ℝ) s)‖ := by
  simp only [coeff_rescale, norm_mul, norm_pow]
  norm_num
  rw [← mul_assoc, ← mul_pow]
  norm_num

private theorem summable_regularCos_inv :
    Summable (fun n => ‖coeff n (rescale (3/2:ℝ) regularCos⁻¹)‖) := by
  apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3/4:ℝ) < 1)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [norm_coeff_rescale_three_halves]
  exact mul_le_of_le_one_right (by positivity) (norm_coeff_regularCos_inv_two n)

private theorem summable_regularCos_euler :
    Summable (fun n => ‖coeff n (rescale (3/2:ℝ) (C (2:ℝ)*euler regularCos))‖) := by
  apply (summable_nat_add_iff 1).mp
  have hs := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (by norm_num : ‖(1/6:ℝ)‖ < 1)
  apply (hs.mul_left (3/2:ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [norm_coeff_rescale_three_halves, coeff_rescale, coeff_C_mul, coeff_euler]
  have h (m : ℕ) : ‖(2:ℝ)^m * (2*(m:ℝ)*coeff m regularCos)‖ =
      2*(m:ℝ) * ‖coeff m (rescale (2:ℝ) regularCos)‖ := by
    simp only [coeff_rescale, norm_mul, norm_pow]
    simp only [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2),
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ m)]
    ring
  rw [← mul_assoc, ← mul_assoc, show (2:ℝ) ^ (n + 1) * 2 * (↑(n+1) : ℝ) *
      coeff (n+1) regularCos = (2:ℝ) ^ (n + 1) * (2 * (↑(n+1) : ℝ) * coeff (n+1) regularCos)
    by ring, h, Nat.choose_one_right]
  push_cast
  calc
    _ ≤ 2*(n+1:ℝ)*‖coeff (n+1) (rescale (2:ℝ) regularCos)‖ := by
      apply mul_le_of_le_one_left (by positivity)
      exact pow_le_one₀ (by norm_num) (by norm_num)
    _ ≤ 2*(n+1:ℝ)*((3/4:ℝ)*(1/6)^n) := by gcongr; exact norm_coeff_regularCos_rescale_two n
    _ = _ := by ring

private theorem summable_norm_coeff_mul {s t : PowerSeries ℝ}
    (hs : Summable fun n => ‖coeff n s‖) (ht : Summable fun n => ‖coeff n t‖) :
    Summable fun n => ‖coeff n (s*t)‖ := by
  simpa only [coeff_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hs ht

private theorem summable_remainderExponent :
    Summable (fun n => ‖coeff n (rescale (3/2:ℝ) remainderExponent)‖) := by
  rw [remainderExponent, logarithmicDerivative, map_mul]
  exact summable_norm_coeff_mul summable_regularCos_euler summable_regularCos_inv

private theorem sum_coeff_mul {s t : PowerSeries ℝ}
    (hs : Summable fun n => ‖coeff n s‖) (ht : Summable fun n => ‖coeff n t‖) :
    (∑' n, coeff n (s*t)) = (∑' n, coeff n s) * (∑' n, coeff n t) := by
  simp_rw [coeff_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs ht).symm

set_option maxHeartbeats 800000 in
private theorem sum_norm_coeff_mul_le {s t : PowerSeries ℝ}
    (hs : Summable fun n => ‖coeff n s‖) (ht : Summable fun n => ‖coeff n t‖) :
    (∑' n, ‖coeff n (s*t)‖) ≤ (∑' n, ‖coeff n s‖) * (∑' n, ‖coeff n t‖) := by
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => ‖coeff n s‖) (g := fun n => ‖coeff n t‖)
    (by simpa only [norm_norm] using hs) (by simpa only [norm_norm] using ht)
  rw [h]
  apply (summable_norm_coeff_mul hs ht).tsum_le_tsum
  · intro n
    rw [coeff_mul]
    refine (norm_sum_le _ (fun j : ℕ × ℕ => coeff j.1 s * coeff j.2 t)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j hj
    exact norm_mul _ _
  · have hh : Summable (fun j : ℕ × ℕ => ‖coeff j.1 s‖ * ‖coeff j.2 t‖) :=
      hs.mul_of_nonneg ht (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun n => ‖coeff n s‖) (g := fun n => ‖coeff n t‖) hh

private theorem summable_norm_coeff_one : Summable (fun n => ‖coeff n (1 : PowerSeries ℝ)‖) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp [coeff_one, show n ≠ 0 by simpa using hn]

private theorem sum_norm_coeff_one : (∑' n, ‖coeff n (1 : PowerSeries ℝ)‖) = 1 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [coeff_one, hn]

private theorem sum_coeff_one : (∑' n, coeff n (1 : PowerSeries ℝ)) = 1 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [coeff_one, hn]

private theorem summable_norm_coeff_pow {s : PowerSeries ℝ}
    (hs : Summable fun n => ‖coeff n s‖) :
    ∀ m : ℕ, Summable (fun n => ‖coeff n (s^m)‖) ∧
      (∑' n, ‖coeff n (s^m)‖) ≤ (∑' n, ‖coeff n s‖)^m := by
  intro m
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, sum_norm_coeff_one]
    exact ⟨summable_norm_coeff_one, le_rfl⟩
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ⟨summable_norm_coeff_mul ih.1 hs,
      (sum_norm_coeff_mul_le ih.1 hs).trans (mul_le_mul_of_nonneg_right ih.2
        (tsum_nonneg (fun _ => norm_nonneg _)))⟩

private theorem sum_coeff_pow {s : PowerSeries ℝ}
    (hs : Summable fun n => ‖coeff n s‖) (m : ℕ) :
    (∑' n, coeff n (s^m)) = (∑' n, coeff n s)^m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, sum_coeff_one]
  | succ m ih => rw [pow_succ, sum_coeff_mul (summable_norm_coeff_pow hs m).1 hs, ih, pow_succ]

private theorem summable_seriesExp_and_sum {s : PowerSeries ℝ}
    (h0 : s.constantCoeff = 0) (hs : Summable fun n => ‖coeff n s‖) :
    (Summable fun n => ‖coeff n (seriesExp s)‖) ∧
      (∑' n, coeff n (seriesExp s)) = Real.exp (∑' n, coeff n s) := by
  let F (m n : ℕ) := coeff n (s^m) / (m.factorial:ℝ)
  have habs : Summable (Function.uncurry (fun m n => ‖F m n‖)) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    have hf (m : ℕ) : Summable (fun n => ‖F m n‖) := by
      simpa [F, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)] using
        ((summable_norm_coeff_pow hs m).1.div_const (m.factorial:ℝ))
    refine ⟨hf, ?_⟩
    refine (NormedSpace.expSeries_div_hasSum_exp (∑' n, ‖coeff n s‖)).summable.of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) (fun m => ?_)
    simp only [F, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _), tsum_div_const]
    exact div_le_div_of_nonneg_right (summable_norm_coeff_pow hs m).2 (by positivity)
  have hz {n m : ℕ} (hm : m ∉ range (n+1)) : F m n = 0 := by
    have hlt : n < m := by simpa using hm
    have hlt' : (n : ℕ∞) < m := by exact_mod_cast hlt
    simp [F, coeff_of_lt_order n (hlt'.trans_le (le_order_pow_of_constantCoeff_eq_zero m h0))]
  have hf (n : ℕ) : coeff n (seriesExp s) = ∑' m, F m n := by
    rw [coeff_seriesExp h0, tsum_eq_sum (s := range (n+1)) (fun _ => hz)]
  constructor
  · apply habs.prod_symm.prod.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [hf]
    exact norm_tsum_le_tsum_norm
      (summable_of_ne_finset_zero (s := range (n+1)) (fun m hm => by simp [hz hm]))
  · calc
      _ = ∑' n, ∑' m, F m n := tsum_congr hf
      _ = ∑' m, ∑' n, F m n := habs.of_norm.tsum_comm
      _ = ∑' m : ℕ, (∑' n, coeff n s)^m / (m.factorial:ℝ) := by
        apply tsum_congr
        intro m
        dsimp [F]
        rw [tsum_div_const, sum_coeff_pow hs]
      _ = _ := by rw [(NormedSpace.expSeries_div_hasSum_exp _).tsum_eq, Real.exp_eq_exp_ℝ]

private theorem seriesExp_rescale (r : ℝ) {s : PowerSeries ℝ} (hs : s.constantCoeff = 0) :
    rescale r (seriesExp s) = seriesExp (rescale r s) := by
  have h : (rescale r s).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hs]
  ext n
  rw [coeff_rescale, coeff_seriesExp hs, coeff_seriesExp h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← map_pow, coeff_rescale, mul_div_assoc]

private noncomputable def remainderCoeff (n : ℕ) : ℝ := coeff n remainderSeries

private theorem summable_remainderCoeff_weighted :
    Summable (fun n => ‖remainderCoeff n‖ * (3/2:ℝ)^n) := by
  have h := (summable_seriesExp_and_sum
    (s := rescale (3/2:ℝ) remainderExponent) (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply]
      exact constantCoeff_logarithmicDerivative regularCos) summable_remainderExponent).1
  have hz : remainderExponent.constantCoeff = 0 := constantCoeff_logarithmicDerivative regularCos
  rw [← seriesExp_rescale _ hz] at h
  simpa [remainderCoeff, remainderSeries, coeff_rescale, norm_mul, norm_pow,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2), mul_comm] using h

private theorem summable_remainderCoeff_poly (k : ℕ) :
    Summable (fun n => ‖remainderCoeff n‖ * (n:ℝ)^k) := by
  let M := ∑' n, ‖remainderCoeff n‖ * (3/2:ℝ)^n
  have hmain (n : ℕ) : ‖remainderCoeff n‖ * (3/2:ℝ)^n ≤ M :=
    summable_remainderCoeff_weighted.le_tsum n (fun _ _ => by positivity)
  refine ((summable_pow_mul_geometric_of_norm_lt_one k
    (by norm_num : ‖(2/3:ℝ)‖ < 1)).mul_left M).of_nonneg_of_le (fun _ => by positivity) ?_
  intro n
  calc
    _ = (‖remainderCoeff n‖ * (3/2:ℝ)^n) * ((n:ℝ)^k * (2/3:ℝ)^n) := by
      rw [mul_mul_mul_comm, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (hmain n) (by positivity)

private theorem remainderCoeff_sum_pos : 0 < ∑' n, remainderCoeff n := by
  have hs : Summable (fun n => ‖coeff n remainderExponent‖) := by
    apply summable_remainderExponent.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [coeff_rescale, norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  change 0 < ∑' n, coeff n (seriesExp remainderExponent)
  have h0 : remainderExponent.constantCoeff = 0 := constantCoeff_logarithmicDerivative regularCos
  rw [(summable_seriesExp_and_sum h0 hs).2]
  exact Real.exp_pos _

end Remainder

/- If bₙ is the coefficient of exp(−2z/(1 − z)) and uₙ = n bₙ, then
   uₙ₊₂ − 2uₙ₊₁ + uₙ = −2bₙ₊₁. The energy
   uₙ₊₁ uₙ + (n + 1)(uₙ₊₁ − uₙ)²/2 increases by (uₙ₊₂ − uₙ₊₁)²/2. -/
section Model

open Filter Topology

private noncomputable def difference (s : PowerSeries ℝ) : PowerSeries ℝ := (1-X)*s

private theorem coeff_difference_zero (s : PowerSeries ℝ) :
    coeff 0 (difference s) = coeff 0 s := by simp [difference, sub_mul]

private theorem coeff_difference_succ (s : PowerSeries ℝ) (n : ℕ) :
    coeff (n+1) (difference s) = coeff (n+1) s - coeff n s := by
  simp [difference, sub_mul, coeff_succ_X_mul]

private theorem modelODE :
    difference (difference (derivative ℝ modelSeries)) = C (-2:ℝ) * modelSeries := by
  let q : PowerSeries ℝ := 1-X
  have hq : q.constantCoeff ≠ 0 := by simp [q]
  have hqi := PowerSeries.mul_inv_cancel q hq
  have hd : derivative ℝ q = -1 := by simp [q]
  have he : euler q = -X := by simp [euler, hd]
  have hm : derivative ℝ modelExponent =
      - C (2:ℝ) * (q⁻¹ + X*q⁻¹^2) := by
    change derivative ℝ (C (2:ℝ)*euler q*q⁻¹) = _
    rw [he, Derivation.leibniz, Derivation.leibniz, derivative_C, derivative_inv', hd,
      map_neg, derivative_X]
    simp only [smul_eq_mul]
    ring
  have hcancel : q^2*(q⁻¹+X*q⁻¹^2) = 1 := calc
    _ = q*(q*q⁻¹) + X*(q*q⁻¹)^2 := by ring
    _ = q+X := by simp [hqi]
    _ = _ := by simp [q]
  have hz : modelExponent.constantCoeff = 0 := constantCoeff_logarithmicDerivative _
  unfold difference
  rw [show (1-X : PowerSeries ℝ) = q from rfl, modelSeries, derivative_seriesExp hz, hm]
  calc
    _ = - C (2:ℝ) * (q^2*(q⁻¹+X*q⁻¹^2)) * seriesExp modelExponent := by ring
    _ = _ := by rw [hcancel, mul_one, map_neg]

private noncomputable def modelCoeff (n : ℕ) : ℝ := coeff n modelSeries
private noncomputable def modelMoment (n : ℕ) : ℝ := coeff n (euler modelSeries)
private noncomputable def modelDelta (n : ℕ) : ℝ := coeff n (difference (euler modelSeries))
private noncomputable def modelDiff (n : ℕ) : ℝ := modelMoment (n+1) - modelMoment n

private theorem modelCoeff_zero : modelCoeff 0 = 1 := by
  exact (coeff_zero_eq_constantCoeff_apply _).trans
    (constantCoeff_seriesExp (constantCoeff_logarithmicDerivative _))

private theorem modelMoment_eq (n : ℕ) : modelMoment n = n * modelCoeff n :=
  coeff_euler _ _

private theorem modelMoment_zero : modelMoment 0 = 0 := by simp [modelMoment_eq]

private theorem modelDelta_zero : modelDelta 0 = 0 := by
  rw [modelDelta, coeff_difference_zero]
  exact modelMoment_zero

private theorem modelDelta_succ (n : ℕ) : modelDelta (n+1) = modelDiff n :=
  coeff_difference_succ _ _

private theorem coeff_difference_euler_succ (s : PowerSeries ℝ) (n : ℕ) :
    coeff (n+1) (difference (difference (euler s))) =
      coeff n (difference (difference (derivative ℝ s))) := by
  unfold difference euler
  rw [show (1-X : PowerSeries ℝ) * ((1-X)*(X*derivative ℝ s)) =
      X * ((1-X)*((1-X)*derivative ℝ s)) by ring, coeff_succ_X_mul]

private theorem modelDelta_rec (n : ℕ) :
    modelDelta (n+1) - modelDelta n = -2 * modelCoeff n := by
  change coeff (n+1) (difference (euler modelSeries)) -
    coeff n (difference (euler modelSeries)) = _
  rw [← coeff_difference_succ, coeff_difference_euler_succ, modelODE, coeff_C_mul]
  rfl

private theorem modelMoment_one : modelMoment 1 = -2 := by
  have h := modelDelta_rec 0
  rw [modelDelta_succ, modelDelta_zero, modelCoeff_zero, modelDiff, modelMoment_zero] at h
  linarith

private theorem modelDiff_rec (n : ℕ) :
    modelDiff (n+1) - modelDiff n = -2 * modelCoeff (n+1) := by
  simpa only [modelDelta_succ] using modelDelta_rec (n+1)

private noncomputable def energy (n : ℕ) : ℝ :=
  modelMoment (n+1) * modelMoment n + ((n:ℝ)+1)/2 * (modelDiff n)^2

private theorem energy_rec (n : ℕ) : energy (n+1) = energy n + (modelDiff (n+1))^2 / 2 := by
  have he := modelDiff_rec n
  have hz : ((n:ℝ)+1) * (modelDiff (n+1) - modelDiff n) =
      -2 * modelMoment (n+1) := by
    rw [he, modelMoment_eq, Nat.cast_add, Nat.cast_one]
    ring
  have ha : modelMoment (n+2) = modelMoment (n+1) + modelDiff (n+1) := by
    unfold modelDiff
    ring
  have hb : modelMoment n = modelMoment (n+1) - modelDiff n := by
    unfold modelDiff
    ring
  unfold energy
  rw [ha, hb, Nat.cast_add, Nat.cast_one]
  linear_combination ((modelDiff (n+1) + modelDiff n) / 2) * hz

private theorem energy_zero : energy 0 = 2 := by
  norm_num [energy, modelDiff, modelMoment_zero, modelMoment_one]

private theorem energy_monotone : Monotone energy := by
  apply monotone_nat_of_le_succ
  intro n
  rw [energy_rec]
  linarith [sq_nonneg (modelDiff (n+1))]

private theorem two_le_energy (n : ℕ) : 2 ≤ energy n :=
  energy_zero ▸ energy_monotone (Nat.zero_le n)

private noncomputable def amplitude (n : ℕ) : ℝ := Real.sqrt (energy n)
private noncomputable def rootIndex (n : ℕ) : ℝ := Real.sqrt ((n:ℝ)+1)

private theorem amplitude_sq (n : ℕ) : (amplitude n)^2 = energy n :=
  Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 2).trans (two_le_energy n))

private theorem one_le_amplitude (n : ℕ) : 1 ≤ amplitude n := by
  apply Real.le_sqrt_of_sq_le
  norm_num
  linarith [two_le_energy n]

private theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by linarith [one_le_amplitude n]

private theorem amplitude_monotone : Monotone amplitude :=
  Real.sqrt_monotone.comp energy_monotone

private theorem rootIndex_sq (n : ℕ) : (rootIndex n)^2 = (n:ℝ)+1 :=
  Real.sq_sqrt (by positivity)

private theorem one_le_rootIndex (n : ℕ) : 1 ≤ rootIndex n := by
  apply Real.le_sqrt_of_sq_le
  norm_num

private theorem rootIndex_pos (n : ℕ) : 0 < rootIndex n := by linarith [one_le_rootIndex n]

private theorem rootIndex_monotone : Monotone rootIndex := by
  intro a b hab
  unfold rootIndex
  gcongr

private theorem rootIndex_ratio {n j : ℕ} (hj : j ≤ n) :
    rootIndex n ≤ ((j:ℝ)+1)*rootIndex (n-j) := by
  have hcast : ((n-j:ℕ):ℝ)+(j:ℝ) = n := by exact_mod_cast Nat.sub_add_cancel hj
  apply (sq_le_sq₀ (rootIndex_pos _).le (mul_nonneg (by positivity) (rootIndex_pos _).le)).mp
  rw [mul_pow, rootIndex_sq, rootIndex_sq, ← hcast]
  have hjr : 0 ≤ (j:ℝ) := by positivity
  have hnr : 0 ≤ ((n-j:ℕ):ℝ) := by positivity
  calc
    _ ≤ ((j:ℝ)+1)*(((n-j:ℕ):ℝ)+1) := by nlinarith
    _ ≤ _ := by gcongr; nlinarith

private theorem rootIndex_tendsto : Tendsto rootIndex atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private theorem energy_decompose (n : ℕ) :
    energy n = (modelMoment (n+1)-modelDiff n/2)^2 +
      (((n:ℝ)+1)/2-1/4)*(modelDiff n)^2 := by
  rw [energy, modelDiff]
  ring

private theorem modelDiff_bound {m n : ℕ} (hmn : m ≤ n) :
    ‖modelDiff m‖ ≤ 2*amplitude n / rootIndex m := by
  apply (le_div_iff₀ (rootIndex_pos _)).2
  have ha := amplitude_pos n
  have hE := energy_monotone hmn
  rw [← amplitude_sq n, energy_decompose] at hE
  have h (x : ℝ) : (1/4:ℝ)*((m:ℝ)+1)*x^2 ≤ (((m:ℝ)+1)/2-1/4)*x^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
    linarith [Nat.cast_nonneg (α := ℝ) m]
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (rootIndex_pos m).le)
    (by positivity)).mp
  rw [mul_pow, ← norm_pow, Real.norm_of_nonneg (sq_nonneg _), rootIndex_sq]
  nlinarith only [hE, h (modelDiff m), sq_nonneg (modelMoment (m+1)-modelDiff m/2)]

private theorem modelMoment_bound {m n : ℕ} (hmn : m ≤ n+1) :
    ‖modelMoment m‖ ≤ 2*amplitude n := by
  cases m with
  | zero => simp [modelMoment_zero, (amplitude_pos n).le]
  | succ m =>
    have hmn' : m ≤ n := by omega
    have hE := energy_monotone hmn'
    rw [energy_decompose, ← amplitude_sq n] at hE
    have hsq : (modelMoment (m+1)-modelDiff m/2)^2 ≤ (amplitude n)^2 :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (sq_nonneg _))) hE
    have h1 : ‖modelMoment (m+1)-modelDiff m/2‖ ≤ amplitude n := by
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (amplitude_pos _).le, sq_abs]
      exact hsq
    have h2 : ‖modelDiff m/2‖ ≤ amplitude n := by
      rw [norm_div, show ‖(2:ℝ)‖=2 by norm_num]
      apply (div_le_iff₀ (by norm_num)).2
      refine (modelDiff_bound hmn').trans ?_
      calc
        _ ≤ 2*amplitude n := div_le_self (by positivity [amplitude_pos n]) (one_le_rootIndex m)
        _ = _ := by ring
    calc
      _ = ‖(modelMoment (m+1)-modelDiff m/2) + modelDiff m/2‖ := by ring_nf
      _ ≤ ‖modelMoment (m+1)-modelDiff m/2‖ + ‖modelDiff m/2‖ := norm_add_le _ _
      _ ≤ _ := by linarith

private theorem modelCoeff_bound {m n : ℕ} (hmn : m ≤ n+1) :
    ‖modelCoeff m‖ ≤ 4*amplitude n / (rootIndex m)^2 := by
  rw [rootIndex_sq]
  cases m with
  | zero =>
    simp [modelCoeff_zero]
    linarith [one_le_amplitude n]
  | succ m =>
    have hm : (0:ℝ) < (m+1:ℕ) := by positivity
    have h := modelMoment_bound hmn
    rw [modelMoment_eq, norm_mul, Real.norm_of_nonneg hm.le] at h
    apply (le_div_iff₀ (by positivity)).2
    have hh : ((m+1:ℕ):ℝ)+1 ≤ 2*((m+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]
    nlinarith only [h, mul_le_mul_of_nonneg_right hh (norm_nonneg (modelCoeff (m+1)))]

private theorem modelFirstDifference_bound {m n : ℕ} (hmn : m ≤ n+1) :
    ‖coeff m (difference modelSeries)‖ ≤ 200*amplitude n / (rootIndex m)^3 := by
  cases m with
  | zero =>
    rw [coeff_difference_zero, show coeff 0 modelSeries = 1 from modelCoeff_zero, rootIndex]
    norm_num
    linarith [one_le_amplitude n]
  | succ m =>
    rw [coeff_difference_succ]
    change ‖modelCoeff (m+1) - modelCoeff m‖ ≤ _
    cases m with
    | zero =>
      have h1 : modelCoeff 1 = -2 := by simpa [modelMoment_eq] using modelMoment_one
      rw [h1, modelCoeff_zero, rootIndex]
      norm_num
      apply (le_div_iff₀ (by positivity)).2
      have h : Real.sqrt (2:ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h 3
      linarith [one_le_amplitude n]
    | succ m =>
      have hm : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
      have hs : (0:ℝ) < ((m+1+1:ℕ):ℝ) := by positivity
      have he : modelCoeff (m+1+1) - modelCoeff (m+1) =
          modelDiff (m+1)/((m+1+1:ℕ):ℝ) -
          modelMoment (m+1)/(((m+1+1:ℕ):ℝ)*((m+1:ℕ):ℝ)) := by
        unfold modelDiff
        simp only [modelMoment_eq, Nat.cast_add, Nat.cast_one]
        push_cast at hm hs
        field_simp
        ring
      rw [he]
      have hdiff := modelDiff_bound (show m+1 ≤ n by omega)
      have hmoment := modelMoment_bound (show m+1 ≤ n+1 by omega)
      have hr : rootIndex (m+1+1) ≤ 2*rootIndex (m+1) := by
        simpa [one_add_one_eq_two] using rootIndex_ratio (n := m+1+1) (j := 1) (by omega)
      have hrn : rootIndex (m+1+1) ≤ 4*((m+1:ℕ):ℝ) := by
        have hrr : rootIndex (m+1) ≤ 2*((m+1:ℕ):ℝ) := by
          apply (sq_le_sq₀ (rootIndex_pos _).le (by positivity)).mp
          rw [rootIndex_sq]
          norm_num
          nlinarith [Nat.cast_nonneg (α:=ℝ) m, sq_nonneg (m:ℝ)]
        linarith
      have hsq : rootIndex (m+1+1)^2 ≤ 2*((m+1+1:ℕ):ℝ) := by
        rw [rootIndex_sq]
        push_cast
        linarith [Nat.cast_nonneg (α:=ℝ) m]
      apply (le_div_iff₀ (by unfold rootIndex; positivity)).2
      have hroot := rootIndex_pos (m+1)
      have hA : ‖modelDiff (m+1)/((m+1+1:ℕ):ℝ)‖ * rootIndex (m+1+1)^3 ≤
          8*amplitude n := by
        rw [norm_div, Real.norm_of_nonneg hs.le]
        have hmul := (le_div_iff₀ (rootIndex_pos _)).1 hdiff
        rw [show rootIndex (m+1+1)^3 = rootIndex (m+1+1) *
          rootIndex (m+1+1)^2 by ring]
        calc
          _ ≤ (‖modelDiff (m+1)‖ / ((m+1+1:ℕ):ℝ)) *
              (2*rootIndex (m+1) * (2*((m+1+1:ℕ):ℝ))) := by gcongr
          _ = 4*(‖modelDiff (m+1)‖ * rootIndex (m+1)) := by field_simp; ring
          _ ≤ _ := by linarith
      have hB : ‖modelMoment (m+1)/(((m+1+1:ℕ):ℝ)*((m+1:ℕ):ℝ))‖ *
          rootIndex (m+1+1)^3 ≤ 16*amplitude n := by
        rw [norm_div, Real.norm_of_nonneg (mul_nonneg hs.le hm.le),
          show rootIndex (m+1+1)^3 = rootIndex (m+1+1) *
            rootIndex (m+1+1)^2 by ring]
        calc
          _ ≤ (‖modelMoment (m+1)‖/(((m+1+1:ℕ):ℝ)*((m+1:ℕ):ℝ))) *
            (4*((m+1:ℕ):ℝ) * (2*((m+1+1:ℕ):ℝ))) := by gcongr
          _ = 8*‖modelMoment (m+1)‖ := by field_simp; ring
          _ ≤ _ := by linarith
      calc
        _ ≤ (_ + _) * rootIndex (m+1+1)^3 :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by unfold rootIndex; positivity)
        _ ≤ _ := by rw [add_mul]; linarith [amplitude_pos n]

private theorem modelSecondDifference_bound {m n : ℕ} (hmn : m ≤ n+1) :
    ‖coeff m (difference (difference modelSeries))‖ ≤ 1800*amplitude n / (rootIndex m)^3 := by
  cases m with
  | zero =>
    rw [coeff_difference_zero]
    refine (modelFirstDifference_bound hmn).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [amplitude_pos n]) (by unfold rootIndex; positivity)
  | succ m =>
    rw [coeff_difference_succ]
    have h1 := (le_div_iff₀ (by unfold rootIndex; positivity)).1 (modelFirstDifference_bound hmn)
    have h2 := (le_div_iff₀ (by unfold rootIndex; positivity)).1
      (modelFirstDifference_bound (show m ≤ n+1 by omega))
    have hr : rootIndex (m+1) ≤ 2*rootIndex m := by
      simpa [one_add_one_eq_two] using rootIndex_ratio (n := m+1) (j := 1) (by omega)
    have hr3 := pow_le_pow_left₀ (rootIndex_pos _).le hr 3
    rw [mul_pow] at hr3
    apply (le_div_iff₀ (by unfold rootIndex; positivity)).2
    calc
      _ ≤ (‖coeff (m+1) (difference modelSeries)‖ + ‖coeff m (difference modelSeries)‖) *
          (rootIndex (m+1))^3 :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by unfold rootIndex; positivity)
      _ ≤ _ := by
        rw [add_mul]
        nlinarith only [h1, h2, mul_le_mul_of_nonneg_left hr3
          (norm_nonneg (coeff m (difference modelSeries)))]

end Model

/- Convolution with the remaining exponential multiplies the leading terms of the
   normalized moments and first differences by its value at one. Its contribution
   to the second-difference equation is smaller than the leading term. -/
section Transfer

open Filter Topology

private noncomputable def convolution (h f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), h j * f (n-j)

private theorem div_root_shift {a : ℝ} (ha : 0 ≤ a) {n k j : ℕ}
    (hk : n ≤ k) (hj : j ≤ k) (p : ℕ) :
    a / rootIndex (k-j)^p ≤ (a / rootIndex n^p) * ((j:ℝ)+1)^p := by
  have h := (rootIndex_monotone hk).trans (rootIndex_ratio hj)
  have hp := pow_le_pow_left₀ (rootIndex_pos _).le h p
  rw [mul_pow] at hp
  have hn := rootIndex_pos n
  have hjr := rootIndex_pos (k-j)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (a / rootIndex (k-j)^p) * (((j:ℝ)+1)^p * rootIndex (k-j)^p) := by gcongr
    _ = _ := by field_simp [ne_of_gt (rootIndex_pos (k-j))]

private theorem convolution_bound (h f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hh : Summable (fun j => ‖h j‖ * ((j:ℝ)+1)^p))
    (hf : ∀ n m, m ≤ n+1 → ‖f m‖ ≤ C*amplitude n / rootIndex m^p) (n : ℕ) :
    ‖convolution h f (n+1)‖ ≤ (C*amplitude n / rootIndex n^p) *
      (∑' j, ‖h j‖ * ((j:ℝ)+1)^p) := by
  have ha := amplitude_pos n
  have hr := rootIndex_pos n
  unfold convolution
  calc
    _ ≤ ∑ j ∈ range (n+1+1), ‖h j * f (n+1-j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n+1+1), (C*amplitude n / rootIndex n^p) *
        (‖h j‖ * ((j:ℝ)+1)^p) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ n+1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [norm_mul, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (hf n _ (by omega)).trans (div_root_shift (by positivity [amplitude_pos n])
        (by omega) hj' p)
    _ = (C*amplitude n / rootIndex n^p) *
        (∑ j ∈ range (n+1+1), ‖h j‖ * ((j:ℝ)+1)^p) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh.sum_le_tsum _ (fun _ _ => by positivity))
      (by positivity [amplitude_pos n, rootIndex_pos n])

private theorem norm_sub_shift (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hf : ∀ n m, m ≤ n → ‖f (m+1)-f m‖ ≤ C*amplitude n / rootIndex m^p) (n j : ℕ) :
    ‖f (n+1-j)-f (n+1)‖ ≤ (C*amplitude n / rootIndex n^p) * ((j:ℝ)+1)^(p+1) := by
  let L := C*amplitude n / rootIndex n^p
  have hL : 0 ≤ L := by unfold L; positivity [amplitude_pos n, rootIndex_pos n]
  have hstep (j : ℕ) :
      ‖f (n+1-(j+1))-f (n+1-j)‖ ≤ L * ((j:ℝ)+1)^p := by
    by_cases hj : j ≤ n
    · rw [show n+1-(j+1)=n-j by omega, show n+1-j=(n-j)+1 by omega, norm_sub_rev]
      exact (hf n _ (by omega)).trans (div_root_shift (by positivity [amplitude_pos n]) le_rfl hj p)
    · rw [show n+1-(j+1)=0 by omega, show n+1-j=0 by omega, sub_self, norm_zero]
      positivity
  change _ ≤ L * ((j:ℝ)+1)^(p+1)
  induction j with
  | zero => simpa using hL
  | succ j ih =>
    calc
      _ ≤ ‖f (n+1-(j+1))-f (n+1-j)‖ + ‖f (n+1-j)-f (n+1)‖ := by
        rw [← sub_add_sub_cancel (f (n+1-(j+1))) (f (n+1-j)) (f (n+1))]
        exact norm_add_le _ _
      _ ≤ L*((j:ℝ)+1)^p + L*((j:ℝ)+1)^(p+1) := add_le_add (hstep j) ih
      _ = L*((j:ℝ)+2)*((j:ℝ)+1)^p := by rw [pow_succ]; ring
      _ ≤ L*((j:ℝ)+2)*((j:ℝ)+2)^p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith : (j:ℝ)+1 ≤ (j:ℝ)+2) p) (by positivity)
      _ = _ := by rw [Nat.cast_succ, show (j:ℝ)+1+1=(j:ℝ)+2 by ring, pow_succ]; ring

private theorem convolution_error_bound (h f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hh : Summable (fun j => ‖h j‖ * ((j:ℝ)+1)^(p+1)))
    (hf : ∀ n m, m ≤ n → ‖f (m+1)-f m‖ ≤ C*amplitude n / rootIndex m^p)
    (hz : f 0 = 0) (n : ℕ) :
    ‖convolution h f (n+1) - (∑' j, h j)*f (n+1)‖ ≤ (C*amplitude n / rootIndex n^p) *
      (∑' j, ‖h j‖ * ((j:ℝ)+1)^(p+1)) := by
  let L := C*amplitude n / rootIndex n^p
  let F (j : ℕ) := h j * (f (n+1-j)-f (n+1))
  have hL : 0 ≤ L := by unfold L; positivity [amplitude_pos n, rootIndex_pos n]
  have hb (j : ℕ) : ‖F j‖ ≤ L * (‖h j‖ * ((j:ℝ)+1)^(p+1)) := by
    change ‖h j * (f (n+1-j)-f (n+1))‖ ≤ _
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (norm_sub_shift f hC p hf n j) (norm_nonneg _)
  have hF := (hh.mul_left L).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hh0 : Summable (fun j => ‖h j‖) := by
    refine hh.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
  have hzero (j : ℕ) (hj : j ∉ range (n+1+1)) : h j * f (n+1-j) = 0 := by
    simp only [mem_range, not_lt] at hj
    rw [show n+1-j=0 by omega, hz, mul_zero]
  have he : (∑' j, F j) = convolution h f (n+1) - (∑' j, h j)*f (n+1) := by
    simp only [F, mul_sub]
    rw [(summable_of_ne_finset_zero hzero).tsum_sub (hh0.of_norm.mul_right _),
      tsum_eq_sum hzero, tsum_mul_right]
    rfl
  change _ ≤ L * _
  rw [← he]
  exact (norm_tsum_le_tsum_norm hF).trans ((hF.tsum_le_tsum hb (hh.mul_left L)).trans_eq tsum_mul_left)

private theorem summable_remainderCoeff_shifted_poly (p : ℕ) :
    Summable (fun n => ‖remainderCoeff n‖ * ((n:ℝ)+1)^p) := by
  apply (summable_nat_add_iff 1).mp
  have h := ((summable_nat_add_iff 1).mpr (summable_remainderCoeff_poly p)).mul_left (2^p:ℝ)
  refine h.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
  push_cast
  rw [mul_left_comm, ← mul_pow]
  gcongr
  linarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem summable_euler_remainderCoeff (p : ℕ) :
    Summable (fun n => ‖coeff n (euler remainderSeries)‖ * ((n:ℝ)+1)^p) := by
  refine (summable_remainderCoeff_shifted_poly (p+1)).of_nonneg_of_le
    (fun _ => by positivity) (fun n => ?_)
  rw [coeff_euler, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), pow_succ,
    ← mul_assoc, mul_comm (n:ℝ), mul_assoc]
  change ‖remainderCoeff n‖ * ((n:ℝ)*((n:ℝ)+1)^p) ≤ _
  rw [mul_right_comm _ (((n:ℝ)+1)^p) ((n:ℝ)+1), mul_assoc]
  gcongr
  linarith

private theorem summable_derivative_remainderCoeff (p : ℕ) :
    Summable (fun n => ‖coeff n (derivative ℝ remainderSeries)‖ * ((n:ℝ)+1)^p) := by
  refine ((summable_nat_add_iff 1).mpr
    (summable_remainderCoeff_shifted_poly (p+1))).of_nonneg_of_le
    (fun _ => by positivity) (fun n => ?_)
  rw [coeff_derivative, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1), pow_succ]
  push_cast
  change ‖remainderCoeff (n+1)‖ * ((n:ℝ)+1)*((n:ℝ)+1)^p ≤ _
  rw [mul_assoc, mul_comm ((n:ℝ)+1)]
  gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

private noncomputable def sourceCoeff (n : ℕ) : ℝ := coeff n normalizedExp
private noncomputable def sourceMoment (n : ℕ) : ℝ := coeff n (euler normalizedExp)
private noncomputable def sourceDelta (n : ℕ) : ℝ := coeff n (difference (euler normalizedExp))
private noncomputable def sourceDiff (n : ℕ) : ℝ := sourceMoment (n+1) - sourceMoment n

private theorem sourceMoment_eq (n : ℕ) : sourceMoment n = n * sourceCoeff n :=
  coeff_euler _ _

private theorem sourceDelta_succ (n : ℕ) : sourceDelta (n+1) = sourceDiff n :=
  coeff_difference_succ _ _

private theorem sourceMoment_conv (n : ℕ) :
    sourceMoment n = convolution remainderCoeff modelMoment n +
      convolution (fun j => coeff j (euler remainderSeries)) modelCoeff n := by
  have h : euler normalizedExp =
      remainderSeries * euler modelSeries + euler remainderSeries * modelSeries := by
    rw [normalizedExp_factor, euler_mul]
    ring
  simp only [sourceMoment, h, map_add, coeff_mul_range]
  rfl

private theorem sourceDelta_conv (n : ℕ) :
    sourceDelta n = convolution remainderCoeff modelDelta n +
      convolution (fun j => coeff j (euler remainderSeries)) (fun j => coeff j (difference modelSeries)) n := by
  have h : difference (euler normalizedExp) = remainderSeries * difference (euler modelSeries) +
      euler remainderSeries * difference modelSeries := by
    rw [normalizedExp_factor, euler_mul]
    unfold difference
    ring
  simp only [sourceDelta, h, map_add, coeff_mul_range]
  rfl

private theorem sourceODE :
    difference (difference (derivative ℝ normalizedExp)) + C (2:ℝ)*normalizedExp =
      derivative ℝ remainderSeries * difference (difference modelSeries) := by
  have h := modelODE
  rw [map_neg] at h
  rw [normalizedExp_factor, Derivation.leibniz]
  simp only [difference, smul_eq_mul] at h ⊢
  linear_combination remainderSeries * h

private noncomputable def sourceResidual (n : ℕ) : ℝ :=
  sourceDiff (n+1) - sourceDiff n + 2*sourceCoeff (n+1)

private theorem sourceResidual_conv (n : ℕ) :
    sourceResidual n = convolution (fun j => coeff j (derivative ℝ remainderSeries))
      (fun j => coeff j (difference (difference modelSeries))) (n+1) := by
  have h := congrArg (coeff (n+1)) sourceODE
  rw [map_add, ← coeff_difference_euler_succ, coeff_difference_succ, coeff_C_mul, coeff_mul_range] at h
  change sourceDelta ((n+1)+1) - sourceDelta (n+1) + 2*sourceCoeff (n+1) = _ at h
  rw [sourceDelta_succ, sourceDelta_succ] at h
  exact h

private theorem tendsto_normalized_of_bound {f : ℕ → ℝ} {p q : ℕ} (hpq : p < q) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ n, ‖f n‖ ≤ K*amplitude n / rootIndex n^q) :
    Tendsto (fun n => f n * rootIndex n^p / amplitude n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (rootIndex_tendsto.const_div_atTop K)
  filter_upwards with n
  have hr := rootIndex_pos n
  have ha := amplitude_pos n
  rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ha.le]
  calc
    _ ≤ (K*amplitude n / rootIndex n^q)*rootIndex n^p / amplitude n := by gcongr; exact h n
    _ ≤ (K*amplitude n / rootIndex n^(p+1))*rootIndex n^p / amplitude n := by
      have hden := pow_le_pow_right₀ (one_le_rootIndex n) hpq
      have hh := div_le_div_of_nonneg_left (show 0 ≤ K*amplitude n by positivity)
        (pow_pos hr (p+1)) hden
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (pow_nonneg hr.le _)) ha.le
    _ = _ := by rw [pow_succ]; field_simp

private theorem sourceMoment_approx :
    Tendsto (fun n => (sourceMoment (n+1) - (∑' j, remainderCoeff j)*modelMoment (n+1)) /
      amplitude n) atTop (𝓝 0) := by
  let h := remainderCoeff
  let g (j : ℕ) := coeff j (euler remainderSeries)
  have h1 := tendsto_normalized_of_bound (f := fun n =>
    convolution h modelMoment (n+1) - (∑' j, h j)*modelMoment (n+1)) (p := 0) (q := 1)
    (by decide)
    (K := 2 * ∑' j, ‖h j‖ * ((j:ℝ)+1)^2) (by positivity) (fun n => by
      have he := convolution_error_bound h modelMoment (C := 2) (by norm_num) 1
        (summable_remainderCoeff_shifted_poly 2)
        (fun i m hm => by simpa only [modelDiff, pow_one] using modelDiff_bound hm)
        modelMoment_zero n
      simp only [pow_one] at he ⊢
      refine he.trans_eq ?_
      ring)
  have h2 := tendsto_normalized_of_bound (f := fun n => convolution g modelCoeff (n+1))
    (p := 0) (q := 2) (by decide)
    (K := 4 * ∑' j, ‖g j‖ * ((j:ℝ)+1)^2) (by positivity) (fun n => by
      refine (convolution_bound g modelCoeff (C := 4) (by norm_num) 2
        (summable_euler_remainderCoeff 2) (fun i m hm => modelCoeff_bound hm) n).trans_eq ?_
      ring)
  apply (by simpa only [add_zero] using h1.add h2 : Tendsto _ _ (𝓝 (0:ℝ))).congr'
  filter_upwards with n
  rw [sourceMoment_conv, pow_zero]
  change (convolution h modelMoment (n+1) - _)*1 / amplitude n +
    convolution g modelCoeff (n+1)*1 / amplitude n = _
  ring

private theorem sourceDiff_approx :
    Tendsto (fun n => (sourceDiff n - (∑' j, remainderCoeff j)*modelDiff n) *
      rootIndex n / amplitude n) atTop (𝓝 0) := by
  let h := remainderCoeff
  let g (j : ℕ) := coeff j (euler remainderSeries)
  have h1 := tendsto_normalized_of_bound (f := fun n =>
    convolution h modelDelta (n+1) - (∑' j, h j)*modelDelta (n+1)) (p := 1) (q := 2)
    (by decide)
    (K := 8 * ∑' j, ‖h j‖ * ((j:ℝ)+1)^3) (by positivity) (fun n => by
      have he := convolution_error_bound h modelDelta (C := 8) (by norm_num) 2
        (summable_remainderCoeff_shifted_poly 3) (fun i m hm => by
          rw [modelDelta_rec, norm_mul, show ‖(-2:ℝ)‖=2 by norm_num]
          have hb := modelCoeff_bound (show m ≤ i+1 by omega)
          exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
        modelDelta_zero n
      refine he.trans_eq ?_
      ring)
  have h2 := tendsto_normalized_of_bound (f := fun n =>
      convolution g (fun j => coeff j (difference modelSeries)) (n+1))
    (p := 1) (q := 3) (by decide)
    (K := 200 * ∑' j, ‖g j‖ * ((j:ℝ)+1)^3) (by positivity) (fun n => by
      refine (convolution_bound g _ (C := 200) (by norm_num) 3
        (summable_euler_remainderCoeff 3) (fun i m hm => modelFirstDifference_bound hm) n).trans_eq ?_
      ring)
  apply (by simpa only [add_zero] using h1.add h2 : Tendsto _ _ (𝓝 (0:ℝ))).congr'
  filter_upwards with n
  rw [← sourceDelta_succ, sourceDelta_conv, pow_one, modelDelta_succ]
  ring

private theorem sourceResidual_small :
    Tendsto (fun n => sourceResidual n * rootIndex n^2 / amplitude n) atTop (𝓝 0) := by
  let g (j : ℕ) := coeff j (derivative ℝ remainderSeries)
  refine tendsto_normalized_of_bound (p := 2) (q := 3) (by decide)
    (K := 1800 * ∑' j, ‖g j‖ * ((j:ℝ)+1)^3) (by positivity) (fun n => ?_)
  rw [sourceResidual_conv]
  refine (convolution_bound g _ (C := 1800) (by norm_num) 3
    (summable_derivative_remainderCoeff 3) (fun i m hm => modelSecondDifference_bound hm) n).trans_eq ?_
  ring

end Transfer

/- The real coordinate of the complex state is the rescaled moment. Its imaginary
   coordinate is the negative first difference divided by qₙ = √(2/(n + 1)).
   The ratio of successive states is 1 + i qₙ + o(qₙ). -/
section Phase

open Filter Topology Complex

private noncomputable def mesh (n : ℕ) : ℝ := Real.sqrt 2 / rootIndex n

private theorem mesh_pos (n : ℕ) : 0 < mesh n :=
  div_pos (by positivity) (rootIndex_pos _)

private theorem mesh_sq (n : ℕ) : (mesh n)^2 = 2/((n:ℝ)+1) := by
  rw [mesh, div_pow, rootIndex_sq, Real.sq_sqrt (by norm_num)]

private theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) :=
  rootIndex_tendsto.const_div_atTop _

private theorem rootIndex_step (n : ℕ) :
    (rootIndex (n+1)-rootIndex n)*(rootIndex (n+1)+rootIndex n)=1 := by
  have h := rootIndex_sq (n+1)
  push_cast at h
  linear_combination h - rootIndex_sq n

private theorem rootIndex_step_pos (n : ℕ) : 0 < rootIndex (n+1)-rootIndex n := by
  have h := rootIndex_step n
  exact pos_of_mul_pos_left (h.symm ▸ zero_lt_one)
    (add_nonneg (rootIndex_pos _).le (rootIndex_pos _).le)

private noncomputable def meshCorrection (n : ℕ) : ℝ :=
  (mesh n / mesh (n+1) - 1) / mesh n

private theorem meshCorrection_tendsto : Tendsto meshCorrection atTop (𝓝 0) := by
  have ht := (rootIndex_tendsto.atTop_add_atTop
        (rootIndex_tendsto.comp (tendsto_add_atTop_nat 1))).const_mul_atTop
          (show 0 < Real.sqrt 2 by positivity)
  have he (n : ℕ) : meshCorrection n =
      1 / (Real.sqrt 2 * (rootIndex n + rootIndex (n+1))) := by
    have hc : Real.sqrt (2:ℝ) ≠ 0 := by positivity
    have ha := (rootIndex_pos n).ne'
    have hb := (rootIndex_pos (n+1)).ne'
    have hab : rootIndex n + rootIndex (n+1) ≠ 0 :=
      (add_pos (rootIndex_pos _) (rootIndex_pos _)).ne'
    rw [meshCorrection, mesh, mesh]
    field_simp [hc, ha, hb, hab]
    linear_combination rootIndex_step n
  exact (ht.const_div_atTop 1).congr (fun n => (he n).symm)

private theorem sourceCoeff_ne_zero (n : ℕ) : sourceCoeff n ≠ 0 := by
  rw [sourceCoeff, coeff_normalizedExp]
  have hp : 0 < lambda := by unfold lambda; positivity [Real.pi_pos]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hp.ne'))
    (by exact_mod_cast A009273_ne_zero n)) (by positivity)

private noncomputable def vector (x y : ℝ) : ℂ := (x:ℂ) - (y:ℂ)*I

private noncomputable def modelState (n : ℕ) : ℂ :=
  vector (modelMoment (n+1)) (modelDiff n / mesh n)

private noncomputable def sourceState (n : ℕ) : ℂ :=
  vector (sourceMoment (n+1)) (sourceDiff n / mesh n)

private theorem sourceState_ne_zero (n : ℕ) : sourceState n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [sourceState, vector, sourceMoment_eq, sourceCoeff_ne_zero] at hre
  linarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem norm_modelState_ge (n : ℕ) : amplitude n ≤ 2 * ‖modelState n‖ := by
  let x := modelMoment (n+1)
  let d := modelDiff n
  let y := d/mesh n
  have hn : (0:ℝ) ≤ n := by positivity
  have hy : y^2 = ((n:ℝ)+1)/2 * d^2 := by
    change (d/mesh n)^2 = _
    rw [div_pow, mesh_sq]
    field_simp
  have hz : modelMoment n = x-d := by simp [x, d, modelDiff]
  have hE : energy n = x^2-x*d+y^2 := by
    rw [energy, hz, hy]
    change x * (x-d) + ((n:ℝ)+1)/2 * d^2 = _
    ring
  have hnorm : ‖modelState n‖^2 = x^2+y^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [modelState, vector, x, d, y, pow_two]
  have hd : d^2 ≤ 2*y^2 := by
    rw [hy]
    nlinarith only [mul_nonneg hn (sq_nonneg d)]
  apply (sq_le_sq₀ (amplitude_pos n).le (by positivity)).mp
  rw [amplitude_sq, mul_pow, hnorm, hE]
  nlinarith only [hd, sq_nonneg (x+d/2), sq_nonneg x, sq_nonneg y]

private noncomputable def remainderMass : ℝ := ∑' j, remainderCoeff j

private theorem remainderMass_pos : 0 < remainderMass := remainderCoeff_sum_pos

private theorem state_approx :
    Tendsto (fun n => (sourceState n - (remainderMass:ℂ)*modelState n) / (amplitude n:ℂ))
      atTop (𝓝 0) := by
  have hre := (Complex.continuous_ofReal.tendsto 0).comp sourceMoment_approx
  have himReal := sourceDiff_approx.div_const (Real.sqrt 2)
  rw [zero_div] at himReal
  have him := (Complex.continuous_ofReal.tendsto 0).comp himReal
  have h := hre.sub (him.mul_const I)
  simp only [ofReal_zero, zero_mul, sub_zero] at h
  refine h.congr (fun n => ?_)
  dsimp only [Function.comp_apply]
  apply Complex.ext <;>
    simp only [sourceState, modelState, vector, div_ofReal_re, div_ofReal_im, sub_re,
      sub_im, re_ofReal_mul, im_ofReal_mul, mul_I_re, mul_I_im, ofReal_re, ofReal_im,
      neg_zero, sub_zero, zero_sub]
  · rfl
  · have hc : Real.sqrt (2:ℝ) ≠ 0 := by positivity
    rw [mesh]
    field_simp [hc, (rootIndex_pos n).ne', (amplitude_pos n).ne']
    unfold remainderMass
    ring

private theorem eventually_sourceState_lower :
    ∀ᶠ n in atTop, (remainderMass/4)*amplitude n ≤ ‖sourceState n‖ := by
  have hR := remainderMass_pos
  have h0 : 0 < remainderMass/4 := by positivity
  have ht : Tendsto (fun n => ‖(sourceState n - (remainderMass:ℂ)*modelState n) /
      (amplitude n:ℂ)‖) atTop (𝓝 0) := by simpa only [norm_zero] using state_approx.norm
  filter_upwards [(tendsto_order.mp ht).2 _ h0] with n hn
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (amplitude_pos n).le,
    div_lt_iff₀ (amplitude_pos n)] at hn
  have htri := norm_sub_le (sourceState n) (sourceState n - (remainderMass:ℂ)*modelState n)
  rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] at htri
  nlinarith only [hn, htri, mul_le_mul_of_nonneg_left (norm_modelState_ge n) hR.le]

private theorem residual_div_state_tendsto :
    Tendsto (fun n => ((sourceResidual n:ℂ)/(mesh n:ℂ)^2) / sourceState n)
      atTop (𝓝 0) := by
  let k := remainderMass/4
  have hk : 0 < k := by unfold k; positivity [remainderMass_pos]
  have h := sourceResidual_small.norm.div_const (2*k)
  simp only [norm_zero, zero_div] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_sourceState_lower] with n hn
  have ha := amplitude_pos n
  have hr := rootIndex_pos n
  have hq := mesh_pos n
  rw [norm_div, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hq.le, norm_div, norm_mul, norm_pow,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ha.le, mesh_sq, ← rootIndex_sq]
  change ‖sourceResidual n‖ / (2 / rootIndex n^2) / ‖sourceState n‖ ≤
    ‖sourceResidual n‖ * rootIndex n^2 / amplitude n / (2*k)
  calc
    _ ≤ ‖sourceResidual n‖ / (2/rootIndex n^2) / (k*amplitude n) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hk ha) hn
    _ = _ := by field_simp

private theorem sourceDiff_step (n : ℕ) :
    sourceDiff (n+1) = sourceDiff n - mesh n^2*sourceMoment (n+1) + sourceResidual n := by
  rw [sourceResidual, mesh_sq, sourceMoment_eq, Nat.cast_add, Nat.cast_one]
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  field_simp
  ring

private noncomputable def stepRatio (n : ℕ) : ℂ := sourceState (n+1) / sourceState n

private theorem stepRatio_firstOrder :
    Tendsto (fun n => (stepRatio n-1)/(mesh n:ℂ)) atTop (𝓝 I) := by
  let Q (n : ℕ) : ℂ := (mesh n:ℂ)
  let T (n : ℕ) : ℂ := (meshCorrection n:ℂ)
  let U (n : ℕ) : ℂ := (sourceMoment (n+1):ℂ) / sourceState n
  let V (n : ℕ) : ℂ := ((sourceDiff n/mesh n:ℝ):ℂ) / sourceState n
  let E (n : ℕ) : ℂ := ((sourceResidual n:ℂ)/Q n^2) / sourceState n
  have hQ : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q, Function.comp_def, ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp mesh_tendsto
  have hT : Tendsto T atTop (𝓝 0) := by
    simpa only [T, Function.comp_def, ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp meshCorrection_tendsto
  have hE : Tendsto E atTop (𝓝 0) := residual_div_state_tendsto
  have hU : IsBoundedUnder (· ≤ ·) atTop (norm ∘ U) := by
    refine ⟨1, eventually_map.mpr (Eventually.of_forall (fun n => ?_))⟩
    change ‖(sourceMoment (n+1):ℂ)/sourceState n‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_one (norm_pos_iff.mpr (sourceState_ne_zero n))]
    have h := Complex.abs_re_le_norm (sourceState n)
    simpa [sourceState, vector] using h
  have hV : IsBoundedUnder (· ≤ ·) atTop (norm ∘ V) := by
    refine ⟨1, eventually_map.mpr (Eventually.of_forall (fun n => ?_))⟩
    change ‖((sourceDiff n/mesh n:ℝ):ℂ)/sourceState n‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_one (norm_pos_iff.mpr (sourceState_ne_zero n))]
    have h := Complex.abs_im_le_norm (sourceState n)
    simpa [sourceState, vector] using h
  have hQU : Tendsto (fun n => Q n * U n) atTop (𝓝 0) :=
    NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hQ hU
  have hTV : Tendsto (fun n => T n * V n) atTop (𝓝 0) :=
    NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hT hV
  have hQE := hQ.mul hE
  have hTQU := hT.mul hQU
  have hTQE := hT.mul hQE
  have h := (tendsto_const_nhds (x := I) (f := atTop (α := ℕ))).sub hQU |>.add hQE
  have h' := (hE.add ((hTV.sub hTQU).add hTQE)).mul_const I
  have h'' := h.sub h'
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at h''
  refine h''.congr (fun n => ?_)
  have hx : sourceMoment (n+1+1) = sourceMoment (n+1) + sourceDiff (n+1) := by
    rw [sourceDiff]
    ring
  have hD := sourceDiff_step n
  have hq (j : ℕ) : (mesh j:ℂ) ≠ 0 := by exact_mod_cast (mesh_pos j).ne'
  simp only [Q, T, E, U, V, stepRatio]
  have hs : sourceState (n+1) = vector (sourceMoment (n+1) + sourceDiff (n+1))
      (sourceDiff (n+1)/mesh (n+1)) := by rw [sourceState, hx]
  have hs' : sourceState n = vector (sourceMoment (n+1)) (sourceDiff n/mesh n) := rfl
  rw [hs, hD]
  simp only [vector, meshCorrection, ofReal_sub, ofReal_add, ofReal_mul, ofReal_div,
    ofReal_one, ofReal_pow]
  field_simp [hq n, hq (n+1), sourceState_ne_zero n]
  rw [hs']
  simp only [vector, ofReal_div]
  field_simp [hq n, hq (n+1)]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem stepRatio_tendsto : Tendsto stepRatio atTop (𝓝 1) := by
  have hq : Tendsto (fun n => (mesh n:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp mesh_tendsto
  have ht := (stepRatio_firstOrder.mul hq).add_const 1
  simp only [mul_zero, zero_add] at ht
  refine ht.congr (fun n => ?_)
  have h : (mesh n:ℂ) ≠ 0 := by exact_mod_cast (mesh_pos n).ne'
  simp [h]

private theorem stepRatio_eventually_ne_one : ∀ᶠ n in atTop, stepRatio n ≠ 1 := by
  have ht := (Complex.continuous_im.tendsto I).comp stepRatio_firstOrder
  have h : Tendsto (fun n => ((stepRatio n-1)/(mesh n:ℂ)).im) atTop (𝓝 1) := ht
  filter_upwards [(tendsto_order.mp h).1 0 zero_lt_one] with n hn
  intro he
  simp [he] at hn

private theorem arg_stepRatio : Tendsto (fun n => (stepRatio n).arg / mesh n) atTop (𝓝 1) := by
  have hs : Tendsto stepRatio atTop (𝓝[({1}ᶜ : Set ℂ)] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨stepRatio_tendsto, by simpa using stepRatio_eventually_ne_one⟩
  have hl := (Complex.hasDerivAt_log Complex.one_mem_slitPlane).tendsto_slope.comp hs
  have hm := hl.mul stepRatio_firstOrder
  simp only [inv_one, one_mul] at hm
  have he : Tendsto (fun n => (stepRatio n).log/(mesh n:ℂ)) atTop (𝓝 I) := by
    apply hm.congr'
    filter_upwards [stepRatio_eventually_ne_one] with n hn
    have hq : (mesh n:ℂ) ≠ 0 := by exact_mod_cast (mesh_pos n).ne'
    simp only [Function.comp_apply, slope, log_one, vsub_eq_sub, sub_zero, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hn, hq]
  simpa only [Function.comp_def, div_ofReal_im, log_im, I_im] using
    (Complex.continuous_im.tendsto I).comp he

end Phase

/- The lifted angle grows like √(8n). The integer part of its quotient by π plus
   1/2 increases by one exactly when the real coordinate changes sign. -/
section Counting

open Filter Topology Complex
open scoped Classical

private noncomputable def phase : ℕ → ℝ
  | 0 => (sourceState 0).arg
  | n+1 => phase n + (stepRatio n).arg

private theorem phase_direction (n : ℕ) :
    Complex.exp ((phase n:ℂ)*I) = sourceState n / (‖sourceState n‖:ℂ) := by
  have harg (z : ℂ) (hz : z ≠ 0) : Complex.exp ((z.arg:ℂ)*I) = z/(‖z‖:ℂ) := by
    apply (eq_div_iff (by exact_mod_cast norm_ne_zero_iff.mpr hz)).mpr
    rw [mul_comm, norm_mul_exp_arg_mul_I]
  induction n with
  | zero => exact harg _ (sourceState_ne_zero 0)
  | succ n ih =>
    rw [phase, ofReal_add, add_mul, Complex.exp_add, ih,
      harg (stepRatio n) (div_ne_zero (sourceState_ne_zero (n+1)) (sourceState_ne_zero n))]
    rw [stepRatio, norm_div, ofReal_div]
    have hn (m : ℕ) : (‖sourceState m‖:ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr (sourceState_ne_zero m)
    field_simp [sourceState_ne_zero n, hn n, hn (n+1)]

private theorem phase_cos (n : ℕ) :
    sourceMoment (n+1) = ‖sourceState n‖ * Real.cos (phase n) := by
  have h := congrArg Complex.re (phase_direction n)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, div_ofReal_re,
    sourceState, vector, sub_re, sub_zero] at h
  have hn := norm_ne_zero_iff.mpr (sourceState_ne_zero n)
  have hc := (eq_div_iff hn).mp h
  linarith

private theorem phase_step (n : ℕ) : phase (n+1) - phase n = (stepRatio n).arg := by
  rw [phase]
  ring

private theorem meshCorrection_eq (n : ℕ) :
    meshCorrection n = (rootIndex (n+1)-rootIndex n)/Real.sqrt 2 := by
  have hc : Real.sqrt (2:ℝ) ≠ 0 := by positivity
  rw [meshCorrection, mesh, mesh]
  field_simp [(rootIndex_pos n).ne', (rootIndex_pos (n+1)).ne', hc]

private theorem phase_step_ratio :
    Tendsto (fun n => (phase (n+1)-phase n)/(rootIndex (n+1)-rootIndex n)) atTop
      (𝓝 (2*Real.sqrt 2)) := by
  have h := (mesh_tendsto.mul meshCorrection_tendsto).const_add 2 |>.const_mul (Real.sqrt 2)
  have ht := arg_stepRatio.mul h
  simp only [mul_zero, add_zero, one_mul, mul_comm (Real.sqrt 2) 2] at ht
  refine ht.congr (fun n => ?_)
  rw [phase_step, meshCorrection_eq, mesh]
  have hc : Real.sqrt (2:ℝ) ≠ 0 := by positivity
  have hr := rootIndex_step_pos n
  have hn := rootIndex_pos n
  field_simp [hc, hr.ne', hn.ne']
  linear_combination ((stepRatio n).arg) * rootIndex_step n

private theorem tendsto_ratio_of_step {v w : ℕ → ℝ} {L : ℝ} (hw : Tendsto w atTop atTop)
    (hstep : ∀ n, 0 < w (n+1)-w n)
    (h : Tendsto (fun n => (v (n+1)-v n)/(w (n+1)-w n)) atTop (𝓝 L)) :
    Tendsto (fun n => v n/w n) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ε/2) (by positivity))
  let d (n : ℕ) := v n-L*w n
  have hinc (n : ℕ) (hn : N ≤ n) : |d (n+1)-d n| ≤ (ε/2)*(w (n+1)-w n) := by
    have hh := (hN n hn).le
    rw [Real.dist_eq] at hh
    have he : d (n+1)-d n = ((v (n+1)-v n)/(w (n+1)-w n)-L)*(w (n+1)-w n) := by
      dsimp [d]
      field_simp [(hstep n).ne']
      ring
    rw [he, abs_mul, abs_of_pos (hstep n)]
    exact mul_le_mul_of_nonneg_right hh (hstep n).le
  have hb (n : ℕ) (hn : N ≤ n) : |d n| ≤ |d N|+(ε/2)*(w n-w N) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have he : d (n+1) = d (n+1)-d n+d n := by ring
      rw [he]
      exact (abs_add_le ..).trans (by linarith [hinc n hn])
  let D := |d N|-(ε/2)*w N
  have ht : Tendsto (fun n => D/w n) atTop (𝓝 0) := hw.const_div_atTop _
  filter_upwards [eventually_ge_atTop N, (tendsto_atTop.mp hw 1),
    (tendsto_order.mp ht).2 (ε/2) (by positivity)] with n hn hwp hDn
  have hwpos : 0 < w n := zero_lt_one.trans_le hwp
  rw [Real.dist_eq, show v n/w n-L=d n/w n by dsimp [d]; field_simp,
    abs_div, abs_of_pos hwpos, div_lt_iff₀ hwpos]
  have hh := (div_lt_iff₀ hwpos).mp hDn
  dsimp [D] at hh
  linarith [hb n hn]

private theorem phase_growth : Tendsto (fun n => phase n/rootIndex n) atTop
    (𝓝 (2*Real.sqrt 2)) :=
  tendsto_ratio_of_step rootIndex_tendsto rootIndex_step_pos phase_step_ratio

private theorem eventually_phase_step :
    ∀ᶠ n in atTop, 0 < phase (n+1)-phase n ∧ phase (n+1)-phase n < Real.pi := by
  have h := arg_stepRatio.mul mesh_tendsto
  simp only [mul_zero] at h
  have h' : Tendsto (fun n => (stepRatio n).arg) atTop (𝓝 0) :=
    h.congr (fun n => div_mul_cancel₀ _ (mesh_pos n).ne')
  filter_upwards [(tendsto_order.mp arg_stepRatio).1 0 zero_lt_one,
    (tendsto_order.mp h').2 Real.pi Real.pi_pos] with n hs he
  rw [phase_step]
  exact ⟨(div_pos_iff_of_pos_right (mesh_pos n)).mp hs, he⟩

private noncomputable def phaseIndex (n : ℕ) : ℤ := ⌊phase n/Real.pi + 1/2⌋

private theorem phaseIndex_sandwich (n : ℕ) :
    phase n/Real.pi - 1/2 ≤ (phaseIndex n:ℝ) ∧ (phaseIndex n:ℝ) ≤ phase n/Real.pi + 1/2 := by
  constructor
  · have h := Int.lt_floor_add_one (phase n/Real.pi+1/2)
    change phase n/Real.pi+1/2 < (phaseIndex n:ℝ)+1 at h
    linarith
  · exact Int.floor_le _

private theorem phaseIndex_growth : Tendsto (fun n => (phaseIndex n:ℝ)/rootIndex n) atTop
    (𝓝 (2*Real.sqrt 2/Real.pi)) := by
  have ht : Tendsto (fun n => (phase n/Real.pi)/rootIndex n) atTop (𝓝 (2*Real.sqrt 2/Real.pi)) :=
    (phase_growth.div_const _).congr (fun n => by rw [div_right_comm])
  have hz := rootIndex_tendsto.const_div_atTop (1/2:ℝ)
  have h1 := ht.sub hz
  have h2 := ht.add hz
  rw [sub_zero] at h1
  rw [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
  · intro n
    dsimp only
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (phaseIndex_sandwich n).1 (rootIndex_pos n).le
  · intro n
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (phaseIndex_sandwich n).2 (rootIndex_pos n).le

private theorem phaseIndex_step (n : ℕ) (h0 : 0 ≤ phase (n+1)-phase n)
    (h1 : phase (n+1)-phase n < Real.pi) :
    phaseIndex n ≤ phaseIndex (n+1) ∧ phaseIndex (n+1) ≤ phaseIndex n+1 := by
  constructor
  · apply Int.floor_mono
    exact add_le_add (div_le_div_of_nonneg_right (sub_nonneg.mp h0) Real.pi_pos.le) le_rfl
  · have h := Int.lt_floor_add_one (phase n/Real.pi+1/2)
    change phase n/Real.pi+1/2 < (phaseIndex n:ℝ)+1 at h
    have he : (phase (n+1)-phase n)/Real.pi < 1 := (div_lt_one Real.pi_pos).2 h1
    rw [sub_div] at he
    have hh := (phaseIndex_sandwich (n+1)).2
    have hlt : (phaseIndex (n+1):ℝ) < ((phaseIndex n+2:ℤ):ℝ) := by push_cast; linarith
    have hz : phaseIndex (n+1) < phaseIndex n+2 := by exact_mod_cast hlt
    omega

private theorem sourceMoment_succ_ne_zero (n : ℕ) : sourceMoment (n+1) ≠ 0 := by
  rw [sourceMoment_eq]
  exact mul_ne_zero (by positivity) (sourceCoeff_ne_zero _)

private noncomputable def positiveRadius (n : ℕ) : ℝ :=
  ‖sourceState n‖ * Real.cos (phase n-(phaseIndex n:ℝ)*Real.pi)

private theorem phase_factor_sign (n : ℕ) :
    sourceMoment (n+1) = (-1:ℝ)^(phaseIndex n) * positiveRadius n := by
  rw [phase_cos, positiveRadius]
  conv_lhs => rw [show phase n = phase n-(phaseIndex n:ℝ)*Real.pi+(phaseIndex n:ℝ)*Real.pi by ring]
  rw [Real.cos_add_int_mul_pi]
  ring

private theorem positiveRadius_pos (n : ℕ) : 0 < positiveRadius n := by
  apply mul_pos (norm_pos_iff.mpr (sourceState_ne_zero n))
  let x := phase n-(phaseIndex n:ℝ)*Real.pi
  change 0 < Real.cos x
  have hp := Real.pi_pos
  have hl := (le_div_iff₀ hp).mp (show (phaseIndex n:ℝ)-1/2 ≤ phase n/Real.pi by
    linarith [(phaseIndex_sandwich n).2])
  have hh := Int.lt_floor_add_one (phase n/Real.pi+1/2)
  change phase n/Real.pi+1/2 < (phaseIndex n:ℝ)+1 at hh
  have hu := (div_lt_iff₀ hp).mp (show phase n/Real.pi < (phaseIndex n:ℝ)+1/2 by linarith)
  have hle : -(Real.pi/2) ≤ x := by dsimp [x]; linarith
  have hne : x ≠ -(Real.pi/2) := by
    intro he
    have hz : Real.cos x = 0 := by rw [he, Real.cos_neg, Real.cos_pi_div_two]
    have hs := phase_factor_sign n
    change sourceMoment (n+1) = (-1:ℝ)^(phaseIndex n)*(‖sourceState n‖*Real.cos x) at hs
    rw [hz, mul_zero, mul_zero] at hs
    exact sourceMoment_succ_ne_zero n hs
  exact Real.cos_pos_of_mem_Ioo ⟨lt_of_le_of_ne hle hne.symm, by dsimp [x]; linarith⟩

private theorem P_crossing (n : ℕ) :
    P n ↔ sourceCoeff n * sourceCoeff (n+1) < 0 := by
  have hsign : P n ↔ 0 < A009273 n * A009273 (n+1) := by
    unfold P
    rcases lt_or_gt_of_ne (A009273_ne_zero n) with a|a <;>
      rcases lt_or_gt_of_ne (A009273_ne_zero (n+1)) with b|b
    · simp [sign_eq_neg_one_iff.mpr a, sign_eq_neg_one_iff.mpr b, mul_pos_of_neg_of_neg a b]
    · simp [sign_eq_neg_one_iff.mpr a, sign_eq_one_iff.mpr b,
        not_lt_of_ge (mul_neg_of_neg_of_pos a b).le]
    · simp [sign_eq_one_iff.mpr a, sign_eq_neg_one_iff.mpr b,
        not_lt_of_ge (mul_neg_of_pos_of_neg a b).le]
    · simp [sign_eq_one_iff.mpr a, sign_eq_one_iff.mpr b, mul_pos a b]
  let q (j : ℕ) := lambda^j / ((2*j).factorial:ℝ)
  have hq (j : ℕ) : 0 < q j := by unfold q lambda; positivity [Real.pi_pos]
  have he (j : ℕ) : sourceCoeff j = (-1:ℝ)^j * (A009273 j:ℝ)*q j := by
    rw [sourceCoeff, coeff_normalizedExp, neg_pow]
    unfold q
    ring
  have hprod : sourceCoeff n*sourceCoeff (n+1) =
      -((A009273 n:ℝ)*(A009273 (n+1):ℝ)*(q n*q (n+1))) := by
    rw [he, he, pow_succ (-1:ℝ)]
    rcases neg_one_pow_eq_or (R:=ℝ) n with h|h <;> rw [h] <;> ring
  rw [hprod, neg_lt_zero, mul_pos_iff_of_pos_right (mul_pos (hq n) (hq _)), hsign]
  exact_mod_cast Iff.rfl

private theorem P_crossing_moments (n : ℕ) :
    P (n+1) ↔ sourceMoment (n+1)*sourceMoment (n+1+1) < 0 := by
  rw [P_crossing, sourceMoment_eq, sourceMoment_eq, mul_mul_mul_comm]
  have h : (0:ℝ) < ((n+1:ℕ):ℝ)*((n+1+1:ℕ):ℝ) := by positivity
  exact ⟨mul_neg_of_pos_of_neg h, fun hneg => neg_of_mul_neg_right hneg h.le⟩

private theorem phaseIndex_count_step (n : ℕ) (h0 : 0 ≤ phase (n+1)-phase n)
    (h1 : phase (n+1)-phase n < Real.pi) :
    ((Nat.count P (n+2) : ℕ) : ℤ) - (Nat.count P (n+1):ℤ) =
      phaseIndex (n+1)-phaseIndex n := by
  classical
  have ⟨hl,hu⟩ := phaseIndex_step n h0 h1
  have hp := P_crossing_moments n
  rw [phase_factor_sign, phase_factor_sign] at hp
  have hz : (-1:ℝ)^(phaseIndex n) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rcases eq_or_lt_of_le hl with he|hlt
  · have hn : ¬ P (n+1) := by
      rw [hp, ← he, mul_mul_mul_comm, ← pow_two]
      exact not_lt.mpr (mul_nonneg (sq_nonneg _) (mul_pos (positiveRadius_pos _) (positiveRadius_pos _)).le)
    rw [show n+2=n+1+1 by omega, Nat.count_succ, if_neg hn, add_zero, he, sub_self, sub_self]
  · have he : phaseIndex (n+1)=phaseIndex n+1 := by omega
    have hs : P (n+1) := by
      rw [hp, he, zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0), zpow_one, mul_mul_mul_comm,
        show (-1:ℝ)^(phaseIndex n)*((-1:ℝ)^(phaseIndex n)*(-1)) =
          -((-1:ℝ)^(phaseIndex n))^2 by ring]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hz))
        (mul_pos (positiveRadius_pos _) (positiveRadius_pos _))
    rw [show n+2=n+1+1 by omega, Nat.count_succ, if_pos hs, Nat.cast_add, Nat.cast_one, he]
    ring

private theorem count_growth :
    Tendsto (fun n => (Nat.count P (n+1):ℝ)/rootIndex n) atTop
      (𝓝 (2*Real.sqrt 2/Real.pi)) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_phase_step
  let D : ℤ := (Nat.count P (N+1):ℤ)-phaseIndex N
  have hc (n : ℕ) (hn : N ≤ n) : (Nat.count P (n+1):ℤ) = phaseIndex n+D := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [D]; ring
    | succ n hn ih =>
      have hs := phaseIndex_count_step n (hN n hn).1.le (hN n hn).2
      lia
  have h := phaseIndex_growth.add (rootIndex_tendsto.const_div_atTop (D:ℝ))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hr : (Nat.count P (n+1):ℝ) = (phaseIndex n:ℝ)+(D:ℝ) := by exact_mod_cast hc n hn
  rw [← add_div, hr]

private theorem count_unbounded : (Set.ofPred P).Infinite := by
  classical
  intro hf
  have ht := rootIndex_tendsto.const_div_atTop (hf.toFinset.card:ℝ)
  have he := le_of_tendsto_of_tendsto' count_growth ht (fun n =>
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hf (n+1)) (rootIndex_pos n).le)
  exact (not_le_of_gt (by positivity [Real.pi_pos] : (0:ℝ)<2*Real.sqrt 2/Real.pi)) he

private theorem quadratic_growth :
    Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)^2) atTop (𝓝 (Real.pi^2/8)) := by
  classical
  have h := count_growth.comp (Nat.nth_strictMono count_unbounded).tendsto_atTop
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)/rootIndex (Nat.nth P n)) atTop
      (𝓝 (2*Real.sqrt 2/Real.pi)) := by
    apply h.congr
    intro n
    simp [Nat.count_nth_succ_of_infinite count_unbounded]
  have hp : (2*Real.sqrt 2/Real.pi:ℝ) ≠ 0 := by positivity [Real.pi_pos]
  have hx := (ht.inv₀ hp).pow 2
  have hlim : ((2*Real.sqrt 2/Real.pi:ℝ)⁻¹)^2 = Real.pi^2/8 := by
    rw [inv_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hlim] at hx
  have hmain : Tendsto (fun n : ℕ => ((Nat.nth P n:ℝ)+1)/((n:ℝ)+1)^2) atTop
      (𝓝 (Real.pi^2/8)) := by
    apply hx.congr
    intro n
    rw [inv_div, div_pow, rootIndex_sq]
  have hpow : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h := hmain.sub (hpow.const_div_atTop 1)
  rw [sub_zero] at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply h.congr
  intro n
  simp only [a, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [← sub_div, add_sub_cancel_right]

end Counting

end A354399

theorem OMA.solution : type_of% @OMA.S_oeis_a354399.main := A354399.quadratic_growth
