import OMAStatements.S_mo_89413
namespace OMA.P_mo_89413
open OMA.S_mo_89413 Set Filter Topology Real

lemma convexOn_tsum {ι : Type*} {s : Set ℝ} {f : ι → ℝ → ℝ} (hs : Convex ℝ s)
    (hf : ∀ i, ConvexOn ℝ s (f i)) (hsum : ∀ x ∈ s, Summable fun i => f i x) :
    ConvexOn ℝ s (fun x => ∑' i, f i x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := hs hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((hsum x hx).mul_left a).tsum_add ((hsum y hy).mul_left b)]
  exact (hsum _ hz).tsum_le_tsum (fun i => (hf i).2 hx hy ha hb hab)
    (((hsum x hx).mul_left a).add ((hsum y hy).mul_left b))

lemma convex_pow_sub (m j : ℕ) (r : ℝ)
    (h : ∀ x ∈ Ioo (0 : ℝ) r, ((m : ℝ) + 2 + j) * (m + 1 + j) * x ^ j ≤ ((m : ℝ) + 2) * (m + 1)) :
    ConvexOn ℝ (Icc (0 : ℝ) r) (fun x => x ^ (m + 2) - x ^ (m + 2 + j)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 r)
    (f' := fun x => ((m : ℝ) + 2) * x ^ (m + 1) - (m + 2 + j) * x ^ (m + 1 + j))
    (f'' := fun x => ((m : ℝ) + 2) * ((m + 1) * x ^ m) - (m + 2 + j) * ((m + 1 + j) * x ^ (m + j)))
    (by fun_prop) ?_ ?_ ?_
  · intro x _
    refine HasDerivAt.hasDerivWithinAt ?_
    have h1 := (hasDerivAt_pow (m + 2) x).sub (hasDerivAt_pow (m + 2 + j) x)
    convert h1 using 1
    · rfl
    · have e : m + 2 + j - 1 = m + 1 + j := by omega
      have e0 : m + 2 - 1 = m + 1 := rfl
      rw [e0, e]; push_cast; ring
  · intro x _
    refine HasDerivAt.hasDerivWithinAt ?_
    have h1 := ((hasDerivAt_pow (m + 1) x).const_mul ((m : ℝ) + 2)).sub
      ((hasDerivAt_pow (m + 1 + j) x).const_mul ((m : ℝ) + 2 + j))
    convert h1 using 1
    · rfl
    · have e : m + 1 + j - 1 = m + j := by omega
      have e0 : m + 1 - 1 = m := rfl
      rw [e0, e]; push_cast; ring
  · intro x hx
    rw [interior_Icc] at hx
    have := h x hx
    have hx0 : 0 ≤ x ^ m := pow_nonneg hx.1.le m
    have : ((m : ℝ) + 2) * ((m + 1) * x ^ m) - (m + 2 + j) * ((m + 1 + j) * x ^ (m + j))
        = x ^ m * (((m : ℝ) + 2) * (m + 1) - ((m : ℝ) + 2 + j) * (m + 1 + j) * x ^ j) := by
      rw [pow_add]; ring
    rw [this]
    exact mul_nonneg hx0 (by linarith)

lemma convex_term (k : ℕ) :
    ConvexOn ℝ (Icc (0 : ℝ) (69 / 100)) (fun x => x ^ ((2 * k) ^ 2) - x ^ ((2 * k + 1) ^ 2)) := by
  rcases k with _ | i
  · refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    norm_num
    nlinarith
  · have e1 : (2 * (i + 1)) ^ 2 = (4 * i ^ 2 + 8 * i + 2) + 2 := by ring
    have e2 : (2 * (i + 1) + 1) ^ 2 = (4 * i ^ 2 + 8 * i + 2) + 2 + (4 * i + 5) := by ring
    rw [e1, e2]
    apply convex_pow_sub
    intro x hx
    have hx5 : x ^ (4 * i + 5) ≤ 1 / 6 := by
      have h1 : x ^ (4 * i + 5) ≤ x ^ 5 :=
        pow_le_pow_of_le_one hx.1.le (by linarith [hx.2]) (by omega)
      have h2 : x ^ 5 ≤ (69 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hx.1.le hx.2.le 5
      have h3 : (69 / 100 : ℝ) ^ 5 ≤ 1 / 6 := by norm_num
      linarith
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    push_cast
    have hpos : (0 : ℝ) ≤ (4 * (i : ℝ) ^ 2 + 8 * i + 2 + 2 + (4 * i + 5)) *
        (4 * (i : ℝ) ^ 2 + 8 * i + 2 + 1 + (4 * i + 5)) := by positivity
    have key : (4 * (i : ℝ) ^ 2 + 8 * i + 2 + 2 + (4 * i + 5)) *
        (4 * (i : ℝ) ^ 2 + 8 * i + 2 + 1 + (4 * i + 5)) * (1 / 6) ≤
        (4 * (i : ℝ) ^ 2 + 8 * i + 2 + 2) * (4 * (i : ℝ) ^ 2 + 8 * i + 2 + 1) := by
      have : (0 : ℝ) ≤ 80 * (i:ℝ) ^ 4 + 288 * (i:ℝ) ^ 3 + 340 * (i:ℝ) ^ 2 + 132 * i := by positivity
      nlinarith
    calc _ ≤ (4 * (i : ℝ) ^ 2 + 8 * i + 2 + 2 + (4 * i + 5)) *
        (4 * (i : ℝ) ^ 2 + 8 * i + 2 + 1 + (4 * i + 5)) * (1 / 6) :=
          mul_le_mul_of_nonneg_left hx5 hpos
      _ ≤ _ := key


/-! ### The small region `[0, 69/100]` -/

lemma summable_a {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun m : ℕ => (-1 : ℝ) ^ m * q ^ (m ^ 2) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1) fun m => ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (pow_nonneg h0 _)]
  exact pow_le_pow_of_le_one h0 h1.le (Nat.le_self_pow (by norm_num) m)

lemma summable_pairs {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun k : ℕ => q ^ ((2 * k) ^ 2) - q ^ ((2 * k + 1) ^ 2) := by
  have hs := summable_a h0 h1
  have he : Summable fun k : ℕ => (-1 : ℝ) ^ (2 * k) * q ^ ((2 * k) ^ 2) :=
    hs.comp_injective (i := fun k : ℕ => 2 * k) (fun a b (h : 2 * a = 2 * b) => by omega)
  have ho : Summable fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) * q ^ ((2 * k + 1) ^ 2) :=
    hs.comp_injective (i := fun k : ℕ => 2 * k + 1)
      (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  refine (he.add ho).congr fun k => ?_
  simp [pow_mul, pow_succ]
  ring

lemma theta_eq_pairs {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    theta q = 2 * (∑' k : ℕ, (q ^ ((2 * k) ^ 2) - q ^ ((2 * k + 1) ^ 2))) + (-1) := by
  have hs := summable_a h0 h1
  have he : Summable fun k : ℕ => (-1 : ℝ) ^ (2 * k) * q ^ ((2 * k) ^ 2) :=
    hs.comp_injective (i := fun k : ℕ => 2 * k) (fun a b (h : 2 * a = 2 * b) => by omega)
  have ho : Summable fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) * q ^ ((2 * k + 1) ^ 2) :=
    hs.comp_injective (i := fun k : ℕ => 2 * k + 1)
      (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  have h2 := tsum_even_add_odd (f := fun m : ℕ => (-1 : ℝ) ^ m * q ^ (m ^ 2)) he ho
  have h3 : ∑' m : ℕ, (-1 : ℝ) ^ m * q ^ (m ^ 2) =
      1 + ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
    rw [hs.tsum_eq_zero_add]; simp
  have h4 : ∑' k : ℕ, (q ^ ((2 * k) ^ 2) - q ^ ((2 * k + 1) ^ 2)) =
      ∑' k : ℕ, (-1 : ℝ) ^ (2 * k) * q ^ ((2 * k) ^ 2) +
      ∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) * q ^ ((2 * k + 1) ^ 2) := by
    rw [← he.tsum_add ho]
    refine tsum_congr fun k => ?_
    simp [pow_mul, pow_succ]
    ring
  unfold theta
  rw [h4, h2, h3]; ring

lemma convex_small : ConvexOn ℝ (Icc (0 : ℝ) (69 / 100)) theta := by
  have hc := ((convexOn_tsum (convex_Icc (0 : ℝ) (69 / 100)) convex_term
    (fun x hx => summable_pairs hx.1 (by linarith [hx.2]))).smul
      (by norm_num : (0 : ℝ) ≤ 2)).add_const (-1)
  refine hc.congr fun q hq => ?_
  simp [theta_eq_pairs hq.1 (by linarith [hq.2] : q < 1)]

/-! ### The large region `(1/2, 1)` -/

/-- One Gaussian summand of the transformed series, as a function of the nome. -/
noncomputable def g (d q : ℝ) : ℝ :=
  Real.exp ((Real.log π - Real.log (-Real.log q)) / 2 + d / Real.log q)

lemma theta_eq_kernel {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    theta q = HurwitzZeta.cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (-Real.log q / π) := by
  have ht : 0 < -Real.log q / π := div_pos (neg_pos.2 (Real.log_neg h0 h1)) Real.pi_pos
  have h := HurwitzZeta.hasSum_nat_cosKernel₀ (1 / 2) ht
  have hfun : (fun n : ℕ => 2 * Real.cos (2 * π * (1 / 2) * (n + 1)) *
      Real.exp (-π * (n + 1) ^ 2 * (-Real.log q / π))) =
      fun n : ℕ => 2 * ((-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)) := by
    funext n
    have c : Real.cos (2 * π * (1 / 2) * (n + 1)) = (-1) ^ (n + 1) := by
      rw [← Real.cos_nat_mul_pi (n + 1)]
      congr 1; push_cast; ring
    have e : Real.exp (-π * (n + 1) ^ 2 * (-Real.log q / π)) = q ^ ((n + 1) ^ 2) := by
      conv_rhs => rw [← Real.exp_log h0, ← Real.exp_nat_mul]
      congr 1; push_cast; field_simp
    rw [c, e]; ring
  rw [hfun] at h
  unfold theta
  rw [← tsum_mul_left, h.tsum_eq]; ring

lemma hasSum_g {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasSum (fun n : ℤ => g (π ^ 2 * ((n : ℝ) + 1 / 2) ^ 2) q) (theta q) := by
  have hL : 0 < -Real.log q := neg_pos.2 (Real.log_neg h0 h1)
  have ht : 0 < -Real.log q / π := div_pos hL Real.pi_pos
  have ht' : 0 < 1 / (-Real.log q / π) := one_div_pos.2 ht
  have hE := HurwitzZeta.hasSum_int_evenKernel (1 / 2) ht'
  have hF := HurwitzZeta.evenKernel_functional_equation ((1 / 2 : ℝ) : UnitAddCircle)
    (1 / (-Real.log q / π))
  have hr : 0 < (1 / (-Real.log q / π)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht' _
  have hcos : theta q = (1 / (-Real.log q / π)) ^ (1 / 2 : ℝ) *
      HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (1 / (-Real.log q / π)) := by
    rw [hF, one_div_one_div, ← theta_eq_kernel h0 h1, ← mul_assoc, mul_one_div_cancel hr.ne',
      one_mul]
  rw [hcos]
  have hfun : (fun n : ℤ => g (π ^ 2 * ((n : ℝ) + 1 / 2) ^ 2) q) = fun n : ℤ =>
      (1 / (-Real.log q / π)) ^ (1 / 2 : ℝ) *
        Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * (1 / (-Real.log q / π))) := by
    funext n
    unfold g
    rw [Real.exp_add, Real.rpow_def_of_pos ht']
    have e1 : (1 : ℝ) / (-Real.log q / π) = π / (-Real.log q) := by field_simp
    congr 2
    · rw [e1, Real.log_div Real.pi_pos.ne' hL.ne']; ring
    · have := Real.pi_pos.ne'
      have := (Real.log_neg h0 h1).ne
      field_simp
  rw [hfun]
  exact hE.mul_left _

lemma hasDerivAt_g (d : ℝ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (g d)
      (g d q * (-(Real.log q / 2 + d) / (q * Real.log q ^ 2))) q := by
  have hl : Real.log q ≠ 0 := (Real.log_neg h0 h1).ne
  have hℓ := Real.hasDerivAt_log h0.ne'
  have a1 := (hℓ.neg).log (neg_ne_zero.2 hl)
  have a2 := (hasDerivAt_const q d).div hℓ hl
  have a3 : HasDerivAt (g d) (g d q * ((0 - -q⁻¹ / (-Real.log q)) / 2 +
      (0 * Real.log q - d * q⁻¹) / Real.log q ^ 2)) q :=
    ((((hasDerivAt_const q (Real.log π)).sub a1).div_const 2).add a2).exp
  refine a3.congr_deriv ?_
  congr 1
  field_simp
  ring

lemma hasDerivAt_A (d : ℝ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    HasDerivAt (fun q : ℝ => -(Real.log q / 2 + d) / (q * Real.log q ^ 2))
      ((d ^ 2 + 3 * d * Real.log q + 3 * Real.log q ^ 2 / 4 + d * Real.log q ^ 2
        + Real.log q ^ 3 / 2) / (q ^ 2 * Real.log q ^ 4)
        - (-(Real.log q / 2 + d) / (q * Real.log q ^ 2)) ^ 2) q := by
  have hl : Real.log q ≠ 0 := (Real.log_neg h0 h1).ne
  have hℓ := Real.hasDerivAt_log h0.ne'
  have a0 : HasDerivAt (fun q : ℝ => q * Real.log q ^ 2)
      (1 * Real.log q ^ 2 + q * (2 * Real.log q ^ (2 - 1) * q⁻¹)) q :=
    (hasDerivAt_id q).mul (hℓ.pow 2)
  have a1 : HasDerivAt (fun q : ℝ => -(Real.log q / 2 + d) / (q * Real.log q ^ 2))
      ((-(q⁻¹ / 2) * (q * Real.log q ^ 2) - -(Real.log q / 2 + d) *
        (1 * Real.log q ^ 2 + q * (2 * Real.log q ^ (2 - 1) * q⁻¹))) /
        (q * Real.log q ^ 2) ^ 2) q :=
    (((hℓ.div_const 2).add_const d).neg).div a0 (mul_ne_zero h0.ne' (pow_ne_zero 2 hl))
  refine a1.congr_deriv ?_
  norm_num
  field_simp
  ring

lemma convex_g {d : ℝ} (hd : 9 / 4 ≤ d) : ConvexOn ℝ (Ioo (1 / 2 : ℝ) 1) (g d) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo _ _)
    (f' := fun q => g d q * (-(Real.log q / 2 + d) / (q * Real.log q ^ 2)))
    (f'' := fun q => g d q * ((d ^ 2 + 3 * d * Real.log q + 3 * Real.log q ^ 2 / 4
        + d * Real.log q ^ 2 + Real.log q ^ 3 / 2) / (q ^ 2 * Real.log q ^ 4))) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_g d (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (hasDerivAt_g d (by linarith [hx.1]) hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have h0 : 0 < x := by linarith [hx.1]
    have := (hasDerivAt_g d h0 hx.2).mul (hasDerivAt_A d h0 hx.2)
    refine HasDerivAt.hasDerivWithinAt ?_
    exact this.congr_deriv (by ring)
  · intro x hx
    rw [interior_Ioo] at hx
    have h0 : 0 < x := by linarith [hx.1]
    have hl0 : Real.log x < 0 := Real.log_neg h0 hx.2
    have hl1 : -(7 / 10) < Real.log x := by
      have h2 : Real.log (1 / 2) < Real.log x := Real.log_lt_log (by norm_num) hx.1
      have h3 : Real.log (1 / 2) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      have h4 := Real.log_two_lt_d9
      linarith
    refine mul_nonneg (Real.exp_pos _).le (div_nonneg ?_ (by positivity))
    have e1 : 0 ≤ d * (d + 3 * Real.log x) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ Real.log x ^ 2 * (3 / 4 + Real.log x / 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have e3 : 0 ≤ d * Real.log x ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith

lemma convex_large : ConvexOn ℝ (Ioo (1 / 2 : ℝ) 1) theta := by
  have hc := convexOn_tsum (ι := ℤ) (convex_Ioo (1 / 2 : ℝ) 1)
    (f := fun n q => g (π ^ 2 * ((n : ℝ) + 1 / 2) ^ 2) q)
    (fun n => convex_g (by
      have h3 : (3 : ℝ) < π := Real.pi_gt_three
      have h9 : (9 : ℝ) ≤ π ^ 2 := by nlinarith
      have hn : (1 : ℝ) / 4 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
        rcases le_or_gt 0 n with h | h
        · have : (0 : ℝ) ≤ n := by exact_mod_cast h
          nlinarith
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
          nlinarith
      nlinarith))
    (fun x hx => (hasSum_g (by linarith [hx.1]) hx.2).summable)
  refine hc.congr fun q hq => ?_
  exact (hasSum_g (by linarith [hq.1]) hq.2).tsum_eq

/-! ### Differentiability and gluing -/

lemma differentiableAt_theta {x : ℝ} (hx : |x| < 1) : DifferentiableAt ℝ theta x := by
  set ρ : ℝ := (|x| + 1) / 2 with hρ
  have hρ0 : 0 < ρ := by have := abs_nonneg x; rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hxρ : |x| < ρ := by rw [hρ]; linarith
  have hu0 : Summable fun n : ℕ => (n : ℝ) ^ 2 * ρ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 2
      (by rw [Real.norm_of_nonneg hρ0.le]; exact hρ1)
  have hu : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ρ ^ (n + 1) * ρ⁻¹ :=
    ((summable_nat_add_iff 1).2 hu0).mul_right _
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (y : ℝ) => (-1 : ℝ) ^ (n + 1) * y ^ ((n + 1) ^ 2))
    (g' := fun (n : ℕ) (y : ℝ) =>
      (-1 : ℝ) ^ (n + 1) * ((((n + 1) ^ 2 : ℕ) : ℝ) * y ^ ((n + 1) ^ 2 - 1)))
    (t := Ioo (-ρ) ρ) (y₀ := 0) (y := x) hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow ((n + 1) ^ 2) y).const_mul _)
    (fun n y hy => by
      have hy' : |y| ≤ ρ := (abs_lt.2 hy).le
      have hn : n ≤ (n + 1) ^ 2 - 1 := by
        have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      have e1 : |y| ^ ((n + 1) ^ 2 - 1) ≤ ρ ^ n :=
        (pow_le_pow_left₀ (abs_nonneg y) hy' _).trans (pow_le_pow_of_le_one hρ0.le hρ1.le hn)
      have e2 : ρ ^ (n + 1) * ρ⁻¹ = ρ ^ n := by
        rw [pow_succ, mul_inv_cancel_right₀ hρ0.ne']
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_pow,
        Real.norm_natCast, Real.norm_eq_abs, mul_assoc, e2]
      push_cast
      exact mul_le_mul_of_nonneg_left e1 (by positivity))
    ⟨by linarith, hρ0⟩ (by simp) (abs_lt.1 hxρ)
  have h : theta = fun q : ℝ => 1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
    funext q; rfl
  rw [h]
  exact (key.differentiableAt.const_mul 2).const_add 1

lemma convex_Ico_theta : ConvexOn ℝ (Ico (0 : ℝ) 1) theta := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ theta x := fun x hx =>
    differentiableAt_theta (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)
  have hcont : ContinuousOn theta (Ico (0 : ℝ) 1) := fun x hx =>
    (differentiableAt_theta (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)).continuousAt.continuousWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ico 0 1) hcont
    (by rw [interior_Ico]; exact fun x hx => (hd x hx).differentiableWithinAt) ?_
  rw [interior_Ico]
  have mA : MonotoneOn (deriv theta) (Ioo 0 (69 / 100)) :=
    (convex_small.subset Ioo_subset_Icc_self (convex_Ioo _ _)).monotoneOn_deriv
      (fun x hx => hd x ⟨hx.1, by linarith [hx.2]⟩)
  have mB : MonotoneOn (deriv theta) (Ioo (1 / 2) 1) :=
    convex_large.monotoneOn_deriv (fun x hx => hd x ⟨by linarith [hx.1], hx.2⟩)
  intro x hx y hy hxy
  by_cases h1 : y < 69 / 100
  · exact mA ⟨hx.1, by linarith⟩ ⟨hy.1, h1⟩ hxy
  by_cases h2 : 1 / 2 < x
  · exact mB ⟨h2, hx.2⟩ ⟨by linarith, hy.2⟩ hxy
  have m : (3 / 5 : ℝ) ∈ Ioo (0 : ℝ) (69 / 100) := ⟨by norm_num, by norm_num⟩
  have m' : (3 / 5 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have i1 := mA ⟨hx.1, by linarith⟩ m (by linarith)
  have i2 := mB m' ⟨by linarith, hy.2⟩ (by linarith)
  linarith

/-! ### The endpoint `q = 1` -/

lemma theta_eq_even {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    theta q = (1 / (-Real.log q / π)) ^ (1 / 2 : ℝ) *
      HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (1 / (-Real.log q / π)) := by
  have hL : 0 < -Real.log q := neg_pos.2 (Real.log_neg h0 h1)
  have ht : 0 < -Real.log q / π := div_pos hL Real.pi_pos
  have ht' : 0 < 1 / (-Real.log q / π) := one_div_pos.2 ht
  have hF := HurwitzZeta.evenKernel_functional_equation ((1 / 2 : ℝ) : UnitAddCircle)
    (1 / (-Real.log q / π))
  have hr : 0 < (1 / (-Real.log q / π)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht' _
  rw [hF, one_div_one_div, ← theta_eq_kernel h0 h1, ← mul_assoc, mul_one_div_cancel hr.ne',
    one_mul]

lemma half_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (2 * n : ℝ) = 1 := by
    simp at hn
    linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

lemma tendsto_theta : Tendsto theta (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨p, hp, hO⟩ :=
    HurwitzZeta.isBigO_atTop_evenKernel_sub ((1 / 2 : ℝ) : UnitAddCircle)
  simp only [half_ne_zero, ↓reduceIte, sub_zero] at hO
  have hF : Tendsto (fun u : ℝ => u ^ (1 / 2 : ℝ) *
      HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) u) atTop (𝓝 0) := by
    have h1 : (fun u : ℝ => u ^ (1 / 2 : ℝ) *
        HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) u) =O[atTop]
        (fun u : ℝ => u ^ (1 / 2 : ℝ) * Real.exp (-p * u)) :=
      (Asymptotics.isBigO_refl _ _).mul hO
    exact h1.trans_tendsto (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ p hp)
  have hu : Tendsto (fun q : ℝ => π * (-Real.log q)⁻¹) (𝓝[<] 1) atTop := by
    refine Tendsto.const_mul_atTop Real.pi_pos (tendsto_inv_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ => -Real.log q) (𝓝 1) (𝓝 (-Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).neg.tendsto
      rw [Real.log_one, neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with q hq
      exact neg_pos.2 (Real.log_neg hq.1 hq.2)
  refine (hF.comp hu).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with q hq
  have e : π * (-Real.log q)⁻¹ = 1 / (-Real.log q / π) := by
    rw [one_div_div, div_eq_mul_inv]
  simp only [Function.comp_apply]
  rw [e, ← theta_eq_even hq.1 hq.2]
lemma endpoint {x b : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (ha : 0 < 1 - b) (hb : 0 < b) :
    theta ((1 - b) * x + b) ≤ (1 - b) * theta x := by
  have hI := convex_Ico_theta
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hw : (1 - b) * x + b < 1 := by nlinarith
  have hβ : Tendsto (fun z : ℝ => b * (1 - x) / (z - x)) (𝓝[<] 1) (𝓝 b) := by
    have : Tendsto (fun z : ℝ => b * (1 - x) / (z - x)) (𝓝 1) (𝓝 (b * (1 - x) / (1 - x))) :=
      tendsto_const_nhds.div (tendsto_id.sub_const x) hx1.ne'
    rw [mul_div_cancel_right₀ _ hx1.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z : ℝ => (1 - b * (1 - x) / (z - x)) * theta x +
      b * (1 - x) / (z - x) * theta z) (𝓝[<] 1) (𝓝 ((1 - b) * theta x + b * 0)) :=
    ((tendsto_const_nhds.sub hβ).mul_const _).add (hβ.mul tendsto_theta)
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hw] with z hz
  have hzx : 0 < z - x := by nlinarith [hz.1]
  have hβ0 : 0 ≤ b * (1 - x) / (z - x) := by positivity
  have hβ1 : b * (1 - x) / (z - x) ≤ 1 := by
    rw [div_le_one hzx]; nlinarith [hz.1]
  have := hI.2 hx (⟨by linarith [hx.1], hz.2⟩ : z ∈ Ico (0 : ℝ) 1) (sub_nonneg.2 hβ1) hβ0
    (by ring)
  simp only [smul_eq_mul] at this
  have e2 : (1 - b * (1 - x) / (z - x)) * x + b * (1 - x) / (z - x) * z = (1 - b) * x + b := by
    field_simp
    ring
  rwa [e2] at this

end OMA.P_mo_89413

theorem OMA.solution : type_of% @OMA.S_mo_89413.main := by
  have hI := OMA.P_mo_89413.convex_Ico_theta
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  obtain rfl : a = 1 - b := by linarith
  rcases eq_or_lt_of_le hx.2 with rfl | hx1 <;> rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp [OMA.S_mo_89413.thetaBar]
  · rcases eq_or_lt_of_le ha with ha0 | ha0
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0
      simp
    · have h := OMA.P_mo_89413.endpoint (x := y) (b := 1 - b) ⟨hy.1, hy1⟩ (by linarith) ha0
      have hlt : (1 - b) * 1 + b * y < 1 := by nlinarith
      have e : (1 - (1 - b)) * y + (1 - b) = (1 - b) * 1 + b * y := by ring
      rw [e] at h
      simp only [OMA.S_mo_89413.thetaBar, if_pos hlt, if_pos hy1, lt_irrefl, if_false]
      linarith
  · rcases eq_or_lt_of_le ha with ha0 | ha0
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0
      simp
    · have h := OMA.P_mo_89413.endpoint (x := x) (b := b) ⟨hx.1, hx1⟩ ha0 hb0
      have hlt : (1 - b) * x + b * 1 < 1 := by nlinarith
      have e : (1 - b) * x + b = (1 - b) * x + b * 1 := by ring
      rw [e] at h
      simp only [OMA.S_mo_89413.thetaBar, if_pos hlt, if_pos hx1, lt_irrefl, if_false]
      linarith
  · have hlt : (1 - b) * x + b * y < 1 := by
      nlinarith [mul_nonneg ha (sub_pos.2 hx1).le, mul_nonneg hb (sub_pos.2 hy1).le,
        mul_pos (sub_pos.2 hx1) (sub_pos.2 hy1)]
    have h := hI.2 ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ ha hb hab
    simp only [smul_eq_mul] at h
    simp only [OMA.S_mo_89413.thetaBar, if_pos hlt, if_pos hx1, if_pos hy1]
    exact h
