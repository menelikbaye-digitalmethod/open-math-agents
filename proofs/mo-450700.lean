import OMAStatements.S_mo_450700

-- Problem: An open problem of Hardy and Littlewood on $p$-integral means
-- Upstream: formal-conjectures statements/mo-450700.lean:0 (declaration OMA.S_mo_450700.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Estimates for shifted Cauchy kernels.

open Complex

namespace OMA.Mo450700

lemma norm_pow_sub_pow_le (u v : ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (n : ℕ) : ‖u ^ (n + 1) - v ^ (n + 1)‖ ≤ (n + 1 : ℝ) * ‖u - v‖ * R ^ n := by
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u ^ (n + 1 + 1) - v ^ (n + 1 + 1) =
      (u ^ (n + 1) - v ^ (n + 1)) * u + v ^ (n + 1) * (u - v) by
      simp only [pow_succ _ (n + 1)]; ring]
    calc
      _ ≤ ‖(u ^ (n + 1) - v ^ (n + 1)) * u‖ + ‖v ^ (n + 1) * (u - v)‖ := norm_add_le _ _
      _ ≤ ((n + 1 : ℝ) * ‖u - v‖ * R ^ n) * R + R ^ (n + 1) * ‖u - v‖ := by
        simp only [norm_mul, norm_pow]
        exact add_le_add (mul_le_mul ih hu (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv _) (norm_nonneg _))
      _ = _ := by push_cast; rw [pow_succ R n]; ring

lemma norm_inv_pow_sub_inv_pow_le (u v : ℂ) (d : ℝ) (hd : 0 < d)
    (hu : d ≤ ‖u‖) (hv : d ≤ ‖v‖) (n : ℕ) :
    ‖(u⁻¹) ^ (n + 1) - (v⁻¹) ^ (n + 1)‖ ≤
      (n + 1 : ℝ) * ‖u - v‖ / d ^ (n + 2) := by
  have hu₀ : u ≠ 0 := by simpa using (hd.trans_le hu).ne'
  have hv₀ : v ≠ 0 := by simpa using (hd.trans_le hv).ne'
  have h_inv : ‖u⁻¹ - v⁻¹‖ ≤ ‖u - v‖ / d ^ 2 := by
    rw [show u⁻¹ - v⁻¹ = (v - u) / (u * v) by field_simp, norm_div, norm_mul, norm_sub_rev v u]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (by rw [pow_two]; exact mul_le_mul hu hv hd.le (norm_nonneg _))
  calc
    _ ≤ (n + 1 : ℝ) * ‖u⁻¹ - v⁻¹‖ * (d⁻¹) ^ n :=
      norm_pow_sub_pow_le _ _ _ (by simpa only [norm_inv] using inv_anti₀ hd hu)
        (by simpa only [norm_inv] using inv_anti₀ hd hv) _
    _ ≤ (n + 1 : ℝ) * (‖u - v‖ / d ^ 2) * (d⁻¹) ^ n := by gcongr
    _ = _ := by simp [div_eq_mul_inv, pow_add, mul_assoc, mul_left_comm]

noncomputable def kernel (k : ℕ) (x : ℝ) (w : ℂ) : ℂ := I * ((w - x)⁻¹) ^ k

lemma kernel_norm (k : ℕ) (x : ℝ) (w : ℂ) : ‖kernel k x w‖ = ‖w - x‖⁻¹ ^ k := by
  simp [kernel, norm_inv]

lemma kernel_diff (n : ℕ) (d : ℝ) (hd : 0 < d) {x y : ℝ} {w z : ℂ}
    (hw : d ≤ ‖w - x‖) (hz : d ≤ ‖z - y‖) :
    ‖kernel (n + 1) x w - kernel (n + 1) y z‖ ≤
      (n + 1 : ℝ) * ‖(w - x) - (z - y)‖ / d ^ (n + 2) := by
  simp only [kernel, ← mul_sub, norm_mul, norm_I, one_mul]
  exact norm_inv_pow_sub_inv_pow_le _ _ d hd hw hz n

lemma kernel_conj (k : ℕ) (x : ℝ) (w : ℂ) : kernel k x (starRingEnd ℂ w) =
    -(starRingEnd ℂ (kernel k x w)) := by
  simp [kernel]

lemma norm_sub_conj (w : ℂ) : ‖w - starRingEnd ℂ w‖ = 2 * |w.im| := by
  rw [Complex.sub_conj, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

lemma abs_re_kernel_le (n : ℕ) (x : ℝ) {w : ℂ} (hw : w - x ≠ 0) :
    |(kernel (n + 1) x w).re| ≤ (n + 1 : ℝ) * |w.im| / ‖w - x‖ ^ (n + 2) := by
  have hn : 0 < ‖w - x‖ := norm_pos_iff.mpr hw
  have hc : ‖starRingEnd ℂ w - (x : ℂ)‖ = ‖w - x‖ := by
    simpa only [map_sub, Complex.conj_ofReal] using Complex.norm_conj (w - x)
  have h := kernel_diff n ‖w - x‖ hn (x := x) (y := x) (w := w) (z := starRingEnd ℂ w) le_rfl hc.ge
  rw [kernel_conj, sub_neg_eq_add, Complex.add_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    show w - (x : ℂ) - (starRingEnd ℂ w - (x : ℂ)) = w - starRingEnd ℂ w by ring,
    norm_sub_conj] at h
  rw [show (n + 1 : ℝ) * (2 * |w.im|) / ‖w - x‖ ^ (n + 2) =
    2 * ((n + 1 : ℝ) * |w.im| / ‖w - x‖ ^ (n + 2)) by ring] at h
  linarith

end OMA.Mo450700

-- Paired signed refinement.

open scoped BigOperators
open Set

namespace OMA.Mo450700

abbrev Digit (m : ℕ) := Option (Fin m × Bool)

def width (m : ℕ) : ℕ := 2 * m + 1

def slot {m : ℕ} : Digit m → ℕ
  | none => 0
  | some (i, false) => 2 * i.val + 1
  | some (i, true) => 2 * i.val + 2

noncomputable def digit {m : ℕ} (j : Digit m) : ℝ := (slot j : ℝ) / (width m : ℝ)

def weight {m : ℕ} : Digit m → ℂ
  | none => 1
  | some (_, false) => 1
  | some (_, true) => -1

lemma width_pos (m : ℕ) : 0 < width m := by simp [width]

lemma width_real_pos (m : ℕ) : 0 < (width m : ℝ) := by exact_mod_cast width_pos m

lemma card_digit (m : ℕ) : Fintype.card (Digit m) = width m := by
  simp [Digit, width, Nat.mul_comm]

lemma slot_lt {m : ℕ} (j : Digit m) : slot j < width m := by
  cases j with
  | none => exact width_pos m
  | some a =>
    rcases a with ⟨i, b⟩
    have hi := i.isLt
    cases b <;> simp only [slot, width] <;> omega

lemma slot_injective (m : ℕ) : Function.Injective (@slot m) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => rcases j with ⟨j, b⟩; cases b <;> simp only [slot] at h <;> omega
  | some i =>
    rcases i with ⟨i, b⟩
    cases j with
    | none => cases b <;> simp only [slot] at h <;> omega
    | some j =>
      rcases j with ⟨j, b'⟩
      cases b <;> cases b' <;> simp only [slot] at h
      · have hij : i = j := Fin.ext (by omega)
        simp [hij]
      · omega
      · omega
      · have hij : i = j := Fin.ext (by omega)
        simp [hij]

lemma digit_mem {m : ℕ} (j : Digit m) : digit j ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (by positivity) (width_real_pos m).le
  · rw [digit, div_le_one (width_real_pos m)]
    exact_mod_cast (slot_lt j).le

lemma digit_gap {m : ℕ} {i j : Digit m} (hij : i ≠ j) :
    (width m : ℝ)⁻¹ ≤ |digit i - digit j| := by
  have hslot : slot i ≠ slot j := fun h => hij (slot_injective m h)
  have hunit : (1 : ℝ) ≤ |(slot i : ℝ) - (slot j : ℝ)| := by
    rcases lt_or_gt_of_ne hslot with hij' | hij'
    · have h₁ : (slot i : ℝ) + 1 ≤ (slot j : ℝ) := by exact_mod_cast hij'
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h₁ : (slot j : ℝ) + 1 ≤ (slot i : ℝ) := by exact_mod_cast hij'
      rw [abs_of_nonneg (by linarith)]
      linarith
  simpa only [digit, ← sub_div, abs_div, abs_of_pos (width_real_pos m), one_div] using
    div_le_div_of_nonneg_right hunit (width_real_pos m).le

lemma norm_weight {m : ℕ} (j : Digit m) : ‖weight j‖ = 1 := by
  cases j with
  | none => simp [weight]
  | some j => rcases j with ⟨j, b⟩; cases b <;> simp [weight]

noncomputable def sample (m : ℕ) (h : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Digit m, weight j * g (x + h * digit j)

lemma sample_sub (m : ℕ) (h : ℝ) (g : ℝ → ℂ) (x : ℝ) : sample m h g x - g x =
    ∑ j : Fin m, (g (x + h * digit (some (j, false))) - g (x + h * digit (some (j, true)))) := by
  classical
  rw [sample, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, weight, digit, slot, Nat.cast_zero, zero_div,
    mul_zero, add_zero, one_mul, neg_one_mul, add_sub_cancel_left]
  simp only [sub_eq_add_neg, add_comm]

lemma norm_sample_sub_le (m : ℕ) {h L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) {g : ℝ → ℂ}
    {x : ℝ} (hg : ∀ a ∈ Icc x (x+h), ∀ b ∈ Icc x (x+h), ‖g a - g b‖ ≤ L * |a - b|) :
    ‖sample m h g x - g x‖ ≤ L * h := by
  rw [sample_sub]
  have hmem (j : Digit m) : x + h * digit j ∈ Icc x (x + h) := by
    have hj := digit_mem j
    constructor
    · linarith [mul_nonneg hh hj.1]
    · linarith [mul_le_mul_of_nonneg_left hj.2 hh]
  calc
    _ ≤ ∑ j : Fin m, ‖g (x + h * digit (some (j, false))) - g (x + h * digit (some (j, true)))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, L * (h / width m) := by
      apply Finset.sum_le_sum
      intro j _
      have hij : digit (some (j, false)) - digit (some (j, true)) = -(width m : ℝ)⁻¹ := by
        simp only [digit, slot, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp [(width_real_pos m).ne']
        ring
      have hdist : |x + h * digit (some (j, false)) - (x + h * digit (some (j, true)))| =
          h / width m := by
        rw [show x + h * digit (some (j, false)) - (x + h * digit (some (j, true))) =
          h * (digit (some (j, false)) - digit (some (j, true))) by ring,
          hij, abs_mul, abs_of_nonneg hh, abs_neg, abs_of_nonneg (by positivity), div_eq_mul_inv]
      rw [← hdist]
      exact hg _ (hmem _) _ (hmem _)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (m : ℝ) * (L * (h / ↑(width m))) = L * h * ((m : ℝ) / width m) by ring]
      nth_rw 2 [← mul_one (L * h)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL hh)
      rw [div_le_one (width_real_pos m)]
      simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith

noncomputable def approx (m : ℕ) (a : ℝ) : ℕ → ℝ → (ℝ → ℂ) → ℝ → ℂ
  | 0, _, g, x => g x
  | n+1, h, g, x => sample m h (approx m a n (h * a) g) x

lemma approx_diff (m : ℕ) (a : ℝ) (n : ℕ) (h : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    approx m a (n+1) h g x - approx m a n h g x =
      approx m a n h (fun y => sample m (h * a ^ n) g y - g y) x := by
  induction n generalizing h x with
  | zero => simp [approx]
  | succ n ih =>
    change sample m h (approx m a (n + 1) (h*a) g) x -
      sample m h (approx m a n (h*a) g) x =
      sample m h (approx m a n (h*a) (fun y => sample m (h*a^(n+1)) g y - g y)) x
    simp only [sample, ← Finset.sum_sub_distrib, ← mul_sub]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    rw [show h*a*a^n = h*a^(n+1) by rw [pow_succ]; ring]
    rfl

lemma approx_norm_le (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (n : ℕ) {h : ℝ} (hh : 0 ≤ h) {C : ℝ} {g : ℝ → ℂ} {x : ℝ}
    (hg : ∀ y ∈ Icc x (x+2*h), ‖g y‖ ≤ C) :
    ‖approx m a n h g x‖ ≤ (width m : ℝ)^n * C := by
  induction n generalizing h x with
  | zero => simpa [approx] using hg x ⟨le_rfl, by linarith⟩
  | succ n ih =>
    rw [approx, sample]
    calc
      _ ≤ ∑ j : Digit m, ‖weight j * approx m a n (h * a) g (x + h * digit j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Digit m, (width m : ℝ)^n * C := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul, norm_weight, one_mul]
        apply ih (mul_nonneg hh ha)
        intro y hy
        have hj := digit_mem j
        apply hg
        constructor
        · linarith [hy.1, mul_nonneg hh hj.1]
        · linarith [hy.2, mul_le_mul_of_nonneg_left hj.2 hh, mul_le_mul_of_nonneg_left ha' hh]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, card_digit, nsmul_eq_mul, pow_succ]
        ring

end OMA.Mo450700

-- Convergence and scaling of the refined kernels.

open Complex Filter Set
open scoped Topology BigOperators

namespace OMA.Mo450700

lemma approx_affine (m : ℕ) (a : ℝ) (n : ℕ) (h B D x : ℝ) (g : ℝ → ℂ) :
    approx m a n h (fun y => g (B + D*y)) x = approx m a n (D*h) g (B+D*x) := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    rw [approx, approx, sample, sample]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    rw [show D * (h*a) = D*h*a by ring,
      show B+D*(x+h*digit j) = B+D*x+(D*h)*digit j by ring]

lemma approx_mul (m : ℕ) (a : ℝ) (n : ℕ) (h x : ℝ) (c : ℂ) (g : ℝ → ℂ) :
    approx m a n h (fun y => c * g y) x = c * approx m a n h g x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    rw [approx, approx, sample, sample, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    ring

lemma kernel_scale (k : ℕ) (x h y : ℝ) (hh : h ≠ 0) (w : ℂ) :
    kernel k (x + h*y) w = (((h⁻¹) ^ k : ℝ) : ℂ) * kernel k y ((w - x) / h) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have he : w - ((x + h*y : ℝ) : ℂ) = (h : ℂ) * ((w - (x : ℂ)) / h - y) := by
    push_cast
    field_simp
    ring
  simp only [kernel, he, mul_inv_rev, mul_pow, Complex.ofReal_pow, Complex.ofReal_inv]
  ring

noncomputable def poly (m : ℕ) (a : ℝ) (k n : ℕ) (w : ℂ) : ℂ :=
  approx m a n 1 (fun x => kernel k x w) 0

lemma poly_zero (m : ℕ) (a : ℝ) (k : ℕ) (w : ℂ) : poly m a k 0 w = kernel k 0 w := rfl

lemma poly_succ (m : ℕ) {a : ℝ} (ha : a ≠ 0) (k n : ℕ) (w : ℂ) :
    poly m a k (n+1) w = ∑ j : Digit m,
      weight j * (((a⁻¹) ^ k : ℝ) : ℂ) * poly m a k n ((w - digit j) / a) := by
  rw [poly, approx, sample]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_mul, zero_add]
  have he := approx_affine m a n 1 (digit j) a 0 (fun x => kernel k x w)
  simp only [mul_one, mul_zero, add_zero] at he
  rw [← he]
  simp_rw [kernel_scale k (digit j) a _ ha, approx_mul, ← mul_assoc]
  rfl

lemma abs_re_weight {m : ℕ} (j : Digit m) (z : ℂ) : |(weight j * z).re| = |z.re| := by
  cases j with
  | none => simp [weight]
  | some j => rcases j with ⟨j, b⟩; cases b <;> simp [weight]

lemma abs_im_weight {m : ℕ} (j : Digit m) (z : ℂ) : |(weight j * z).im| = |z.im| := by
  cases j with
  | none => simp [weight]
  | some j => rcases j with ⟨j, b⟩; cases b <;> simp [weight]

lemma approx_kernel_differentiable (m : ℕ) (a : ℝ) (k n : ℕ) (h x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    DifferentiableOn ℂ (fun w => approx m a n h (fun y => kernel k y w) x)
      {w : ℂ | d < w.im} := by
  induction n generalizing h x with
  | zero =>
    intro w hw
    have hne : w - (x : ℂ) ≠ 0 := by
      intro h
      have hw' : 0 < w.im := hd.trans_lt hw
      have hz := congrArg Complex.im h
      simp at hz
      linarith
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.mul (differentiableAt_const I)
      (((differentiableAt_id.sub (differentiableAt_const (x : ℂ))).inv hne).pow _)
  | succ n ih =>
    change DifferentiableOn ℂ (fun w => ∑ j : Digit m, weight j *
      approx m a n (h*a) (fun y => kernel k y w) (x+h*digit j)) _
    exact DifferentiableOn.fun_sum (fun j _ => DifferentiableOn.mul (differentiableOn_const (weight j)) (ih _ _))

lemma poly_diff_le (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (k n : ℕ)
    {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : ∀ x ∈ Icc (0 : ℝ) 3, d ≤ ‖w - x‖) :
    ‖poly m a (k+1) (n+1) w - poly m a (k+1) n w‖ ≤
      ((k+1 : ℝ) / d ^ (k+2)) * ((width m : ℝ) * a) ^ n := by
  simp only [poly, approx_diff, one_mul]
  calc
    _ ≤ (width m : ℝ)^n * (((k+1 : ℝ) / d^(k+2)) * a^n) := by
      apply approx_norm_le m ha ha' n (by norm_num : (0 : ℝ) ≤ 1)
      intro y hy
      apply norm_sample_sub_le m (pow_nonneg ha _) (by positivity)
      intro v hv z hz
      have ha1 : a ^ n ≤ 1 := pow_le_one₀ ha (ha'.trans (by norm_num))
      have hv' : v ∈ Icc (0 : ℝ) 3 := ⟨hy.1.trans hv.1, by linarith [hy.2, hv.2]⟩
      have hz' : z ∈ Icc (0 : ℝ) 3 := ⟨hy.1.trans hz.1, by linarith [hy.2, hz.2]⟩
      have hh := kernel_diff k d hd (hw v hv') (hw z hz')
      rw [show w - (v : ℂ) - (w - (z : ℂ)) = ((z-v : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm z v] at hh
      convert hh using 1
      ring
    _ = _ := by rw [mul_pow]; ring

noncomputable def cluster (m : ℕ) (a : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  kernel k 0 w + ∑' n : ℕ, (poly m a k (n+1) w - poly m a k n w)

lemma summable_poly_diff_norm (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hra : (width m : ℝ)*a < 1) (k : ℕ) {d : ℝ} (hd : 0 < d) {w : ℂ}
    (hw : ∀ x ∈ Icc (0 : ℝ) 3, d ≤ ‖w - x‖) :
    Summable (fun n : ℕ => ‖poly m a (k+1) (n+1) w - poly m a (k+1) n w‖) :=
  ((summable_geometric_of_lt_one (mul_nonneg (width_real_pos m).le ha) hra).mul_left
    ((k+1 : ℝ) / d^(k+2))).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => poly_diff_le m ha ha' k n hd hw)

lemma tendsto_poly_cluster (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hra : (width m : ℝ)*a < 1) (k : ℕ) {w : ℂ} (hw : 0 < w.im) :
    Tendsto (fun n => poly m a (k+1) n w) atTop (𝓝 (cluster m a (k+1) w)) := by
  have hnorm := summable_poly_diff_norm m ha ha' hra k hw (w := w) (by
    intro x hx
    simpa [Complex.sub_im, abs_of_pos hw] using abs_im_le_norm (w - (x : ℂ)))
  have hs := hnorm.of_norm.hasSum.tendsto_sum_nat
  have h := (tendsto_const_nhds (x := kernel (k+1) 0 w)).add hs
  unfold cluster
  convert h using 1
  ext n
  rw [Finset.sum_range_sub (fun n => poly m a (k+1) n w), poly_zero]
  ring

lemma cluster_differentiable (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hra : (width m : ℝ)*a < 1) (k : ℕ) :
    DifferentiableOn ℂ (cluster m a (k+1)) {w : ℂ | 0 < w.im} := by
  intro w hw
  have hw' : 0 < w.im := hw
  let d := w.im / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hU : IsOpen {z : ℂ | d < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hwU : w ∈ {z : ℂ | d < z.im} := by change w.im / 2 < w.im; linarith
  apply DifferentiableAt.differentiableWithinAt
  refine DifferentiableOn.differentiableAt ?_ (hU.mem_nhds hwU)
  unfold cluster
  apply DifferentiableOn.add
  · exact approx_kernel_differentiable m a (k+1) 0 1 0 hd.le
  · apply Complex.differentiableOn_tsum_of_summable_norm
      (((summable_geometric_of_lt_one (mul_nonneg (width_real_pos m).le ha) hra)).mul_left
        ((k+1 : ℝ) / d^(k+2)))
    · intro n
      exact (approx_kernel_differentiable m a (k+1) (n+1) 1 0 hd.le).sub
        (approx_kernel_differentiable m a (k+1) n 1 0 hd.le)
    · exact hU
    · intro n z hz
      apply poly_diff_le m ha ha' k n hd
      intro x hx
      have hz' : d < z.im := hz
      have hi : 0 < z.im := hd.trans hz'
      exact hz'.le.trans (by simpa [Complex.sub_im, abs_of_pos hi] using abs_im_le_norm (z - (x : ℂ)))

lemma cluster_error (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hra : (width m : ℝ)*a ≤ 1/2) (k : ℕ) {d : ℝ} (hd : 0 < d) {w : ℂ}
    (hw : ∀ x ∈ Icc (0 : ℝ) 3, d ≤ ‖w - x‖) :
    ‖cluster m a (k+1) w - kernel (k+1) 0 w‖ ≤ (2 * (k+1 : ℝ)) / d^(k+2) := by
  rw [cluster, add_sub_cancel_left]
  have hra' : (width m : ℝ)*a < 1 := hra.trans_lt (by norm_num)
  have hgeom := summable_geometric_of_lt_one (mul_nonneg (width_real_pos m).le ha) hra'
  calc
    _ ≤ ∑' n : ℕ, ‖poly m a (k+1) (n+1) w - poly m a (k+1) n w‖ :=
      norm_tsum_le_tsum_norm (summable_poly_diff_norm m ha ha' hra' k hd hw)
    _ ≤ ∑' n : ℕ, ((k+1 : ℝ) / d^(k+2)) * ((width m : ℝ) * a) ^ n :=
      (summable_poly_diff_norm m ha ha' hra' k hd hw).tsum_le_tsum (fun n => poly_diff_le m ha ha' k n hd hw)
        (hgeom.mul_left _)
    _ = ((k+1 : ℝ) / d^(k+2)) * (1 - (width m : ℝ)*a)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg (width_real_pos m).le ha) hra']
    _ ≤ _ := by
      have hi : (1 - (width m : ℝ)*a)⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ (by linarith)]; linarith
      calc
        _ ≤ ((k+1 : ℝ) / d^(k+2)) * 2 := by gcongr
        _ = _ := by ring

lemma cluster_succ (m : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hra : (width m : ℝ)*a < 1) (k : ℕ) {w : ℂ} (hw : 0 < w.im) :
    cluster m a (k+1) w = ∑ j : Digit m,
      weight j * (((a⁻¹) ^ (k+1) : ℝ) : ℂ) * cluster m a (k+1) ((w - digit j) / a) := by
  have hsub (j : Digit m) : 0 < ((w - digit j) / (a : ℂ)).im := by
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos hw ha
  have h₁ := (tendsto_poly_cluster m ha.le ha' hra k hw).comp (tendsto_add_atTop_nat 1)
  have h₂ := tendsto_finsetSum Finset.univ (fun j _ =>
    (tendsto_poly_cluster m ha.le ha' hra k (hsub j)).const_mul
      (weight j * (((a⁻¹) ^ (k+1) : ℝ) : ℂ)))
  apply tendsto_nhds_unique h₁
  convert h₂ using 1
  ext n
  exact poly_succ m ha.ne' (k+1) n w

end OMA.Mo450700

-- Disjoint intervals at successive scales.

open Set MeasureTheory
open scoped BigOperators

namespace OMA.Mo450700

noncomputable def shift {m : ℕ} (a : ℝ) (j : Digit m) (s : ℝ) : ℝ := digit j + a*s

lemma shift_image_eq {m : ℕ} {a : ℝ} (ha : a ≠ 0) (j : Digit m) (S : Set ℝ) :
    shift a j '' S = (fun x => a⁻¹ * (x + -digit j)) ⁻¹' S := by
  ext x
  change (∃ y ∈ S, digit j + a*y = x) ↔ a⁻¹ * (x + -digit j) ∈ S
  constructor
  · rintro ⟨y, hy, rfl⟩
    convert hy using 1
    field_simp
    ring
  · intro hx
    refine ⟨_, hx, ?_⟩
    field_simp
    ring

lemma measurableSet_shift_image {m : ℕ} {a : ℝ} (ha : a ≠ 0) (j : Digit m)
    {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet (shift a j '' S) := by
  rw [shift_image_eq ha]
  exact hS.preimage (by fun_prop)

lemma volume_shift_image {m : ℕ} {a : ℝ} (ha : 0 < a) (j : Digit m) (S : Set ℝ) :
    volume (shift a j '' S) = ENNReal.ofReal a * volume S := by
  rw [shift_image_eq ha.ne']
  change volume ((fun x => x + -digit j) ⁻¹' ((fun x => a⁻¹*x) ⁻¹' S)) = _
  rw [measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha]

noncomputable def bands (m : ℕ) (a A : ℝ) : ℕ → Set ℝ
  | 0 => Ioc A (2*A)
  | n+1 => ⋃ j : Digit m, shift a j '' bands m a A n

lemma bands_measurable (m : ℕ) {a A : ℝ} (ha : a ≠ 0) (n : ℕ) :
    MeasurableSet (bands m a A n) := by
  induction n with
  | zero => exact measurableSet_Ioc
  | succ n ih => exact MeasurableSet.iUnion (fun j => measurableSet_shift_image ha j ih)

lemma shift_mem_Ioc {m : ℕ} {a A s : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hA : 2 ≤ A) (j : Digit m) (hs : s ∈ Ioc 0 (2*A)) : shift a j s ∈ Ioc 0 A := by
  have hj := digit_mem j
  constructor
  · exact add_pos_of_nonneg_of_pos hj.1 (mul_pos ha hs.1)
  · have h₁ := mul_le_mul_of_nonneg_left hs.2 ha.le
    have h₂ := mul_le_mul_of_nonneg_right ha' (by linarith : 0 ≤ 2*A)
    change digit j + a*s ≤ A
    linarith [hj.2]

lemma bands_subset (m : ℕ) {a A : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) (hA : 2 ≤ A)
    (n : ℕ) : bands m a A n ⊆ Ioc 0 (2*A) := by
  induction n with
  | zero => exact Ioc_subset_Ioc_left (by linarith)
  | succ n ih =>
    intro x hx
    rw [bands, mem_iUnion] at hx
    obtain ⟨j, s, hs, rfl⟩ := hx
    have h := shift_mem_Ioc ha ha' hA j (ih hs)
    exact ⟨h.1, by linarith [h.2]⟩

lemma bands_succ_subset (m : ℕ) {a A : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) (hA : 2 ≤ A)
    (n : ℕ) : bands m a A (n+1) ⊆ Ioc 0 A := by
  intro x hx
  rw [bands, mem_iUnion] at hx
  obtain ⟨j, s, hs, rfl⟩ := hx
  exact shift_mem_Ioc ha ha' hA j (bands_subset m ha ha' hA n hs)

lemma shift_disjoint {m : ℕ} {a A : ℝ} (ha : 0 < a) (hgap : a*(2*A) < (width m : ℝ)⁻¹)
    {i j : Digit m} (hij : i ≠ j) {S T : Set ℝ} (hS : S ⊆ Ioc 0 (2*A))
    (hT : T ⊆ Ioc 0 (2*A)) : Disjoint (shift a i '' S) (shift a j '' T) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  have hab : |t-s| ≤ 2*A := abs_le.mpr ⟨by linarith [(hS hs).2, (hT ht).1],
    by linarith [(hS hs).1, (hT ht).2]⟩
  have he : digit i - digit j = a*(t-s) := by
    dsimp [shift] at hst
    linarith
  have h := digit_gap hij
  rw [he, abs_mul, abs_of_pos ha] at h
  exact (h.trans (mul_le_mul_of_nonneg_left hab ha.le)).not_gt hgap

lemma bands_disjoint (m : ℕ) {a A : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) (hA : 2 ≤ A)
    (hgap : a*(2*A) < (width m : ℝ)⁻¹) : Pairwise (fun i j => Disjoint (bands m a A i) (bands m a A j)) := by
  have haux : ∀ n l : ℕ, n < l → Disjoint (bands m a A n) (bands m a A l) := by
    intro n
    induction n with
    | zero =>
      intro l hl
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hh := bands_succ_subset m ha ha' hA l hy
      exact hx.1.not_ge hh.2
    | succ n ih =>
      intro l hl
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      apply Set.disjoint_left.mpr
      intro x hx hy
      rw [bands, mem_iUnion] at hx hy
      obtain ⟨i, s, hs, rfl⟩ := hx
      obtain ⟨j, t, ht, hst⟩ := hy
      by_cases he : i = j
      · subst j
        have hst' : s = t := by dsimp [shift] at hst; nlinarith
        subst t
        exact Set.disjoint_left.mp (ih l (by omega)) hs ht
      · exact Set.disjoint_left.mp (shift_disjoint ha hgap he
          (bands_subset m ha ha' hA n) (bands_subset m ha ha' hA l))
          (mem_image_of_mem _ hs) ⟨t, ht, hst⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact haux i j h
  · exact (haux j i h).symm

lemma volume_bands (m : ℕ) {a A : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) (hA : 2 ≤ A)
    (hgap : a*(2*A) < (width m : ℝ)⁻¹) (n : ℕ) :
    volume (bands m a A n) = ENNReal.ofReal (((width m : ℝ)*a)^n * A) := by
  induction n with
  | zero =>
    rw [bands, Real.volume_Ioc, pow_zero, one_mul]
    congr 1
    ring
  | succ n ih =>
    rw [bands, measure_iUnion (fun i j hij => shift_disjoint ha hgap hij
      (bands_subset m ha ha' hA n) (bands_subset m ha ha' hA n)) (fun j =>
        measurableSet_shift_image ha.ne' j (bands_measurable m ha.ne' n)), tsum_fintype]
    simp_rw [volume_shift_image ha, ih]
    rw [Finset.sum_const, Finset.card_univ, card_digit, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ha.le,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (width m)), pow_succ]
    congr 1
    ring

end OMA.Mo450700

-- Dominance of the nearest subtree.

open Complex Set
open scoped BigOperators

namespace OMA.Mo450700

noncomputable def farConst (k : ℕ) : ℝ := 1 + 2*(k+1 : ℝ)*2^(k+2)

lemma cluster_far (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hra : (width m : ℝ)*a ≤ 1/2) (k : ℕ) {w : ℂ} (hw : 6 ≤ ‖w‖) :
    ‖cluster m a (k+1) w‖ ≤ farConst k / ‖w‖^(k+1) := by
  have hd : 0 < ‖w‖/2 := by linarith
  have hnorm (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 3) : ‖w‖/2 ≤ ‖w - x‖ := by
    have h := norm_add_le (w - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1] at h
    linarith [hx.2]
  have hE := cluster_error m ha ha' hra k hd hnorm
  have htri := norm_add_le (cluster m a (k+1) w - kernel (k+1) 0 w) (kernel (k+1) 0 w)
  rw [sub_add_cancel, kernel_norm, Complex.ofReal_zero, sub_zero] at htri
  calc
    _ ≤ (2*(k+1 : ℝ)) / (‖w‖/2)^(k+2) + ‖w‖⁻¹ ^ (k+1) := htri.trans (add_le_add_left hE _)
    _ = (2*(k+1 : ℝ)*2^(k+2)) / ‖w‖^(k+2) + 1 / ‖w‖^(k+1) := by
      rw [div_pow, div_div_eq_mul_div, inv_pow, one_div]
    _ ≤ _ := by
      unfold farConst
      rw [add_div]
      rw [add_comm]
      apply add_le_add_right
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [show k+2 = (k+1)+1 by omega, pow_succ]
      exact le_mul_of_one_le_right (by positivity) (by linarith)

lemma kernel_im_at_real (k : ℕ) (s : ℝ) : (kernel k 0 (s : ℂ)).im = (s⁻¹)^k := by
  rw [kernel, Complex.ofReal_zero, sub_zero, ← Complex.ofReal_inv, ← Complex.ofReal_pow, mul_comm]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero]

lemma cluster_base_lower (m : ℕ) {a A B : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hra : (width m : ℝ)*a ≤ 1/2) (k : ℕ) (hA : 8 ≤ A) {s : ℝ} {w : ℂ}
    (hs : s ∈ Ioc A (2*A)) (hw : ‖w-(s : ℂ)‖ ≤ 1)
    (hB : 2*B + 3*(k+1 : ℝ)/(A/2)^(k+2) ≤ ((2*A)⁻¹)^(k+1)) :
    2*B ≤ |(cluster m a (k+1) w).im| := by
  have hd : 0 < A/2 := by linarith
  have hs₀ : 0 < s := by linarith [hs.1]
  have hdist (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 3) : A/2 ≤ ‖w-x‖ := by
    have h₁ := norm_add_le ((s : ℂ) - w) (w - (x : ℂ))
    rw [sub_add_sub_cancel, norm_sub_rev (s : ℂ) w] at h₁
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hx.2, hs.1])] at h₁
    linarith [hs.1, hx.2]
  have hE := cluster_error m ha ha' hra k hd hdist
  have hD := kernel_diff k (A/2) hd (x := 0) (y := 0) (w := w) (z := (s : ℂ))
    (hdist 0 (by simp)) (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀] using
      (show A/2 ≤ s by linarith [hs.1]))
  simp only [Complex.ofReal_zero, sub_zero] at hD
  have hD' := hD.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (k+1 : ℝ))) (by positivity))
  rw [mul_one] at hD'
  have hT := norm_sub_le_norm_sub_add_norm_sub (cluster m a (k+1) w)
    (kernel (k+1) 0 w) (kernel (k+1) 0 (s : ℂ))
  have htot := (abs_im_le_norm _).trans (hT.trans (add_le_add hE hD'))
  rw [Complex.sub_im, kernel_im_at_real] at htot
  have hS : ((2*A)⁻¹)^(k+1) ≤ (s⁻¹)^(k+1) :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hs₀ hs.2) _
  have hi := le_abs_self ((cluster m a (k+1) w).im)
  rw [← add_div, show 2*(k+1 : ℝ)+(k+1 : ℝ) = 3*(k+1 : ℝ) by ring] at htot
  have hm := neg_le_of_abs_le htot
  linarith [hB.trans hS]

lemma sibling_far (m : ℕ) {a A s t : ℝ} (ha : 0 < a) {i j : Digit m} (hij : i ≠ j)
    (hs : s = shift a j t) (ht : t ∈ Ioc 0 (2*A)) {w : ℂ} (hw : ‖w-(s : ℂ)‖ ≤ a)
    (hsmall : a*(2*A+1) ≤ (2*(width m : ℝ))⁻¹) :
    (2*(width m : ℝ)*a)⁻¹ ≤ ‖(w-digit i)/(a : ℂ)‖ := by
  have hwd : ‖w-(digit j : ℂ)‖ ≤ a*(2*A+1) := by
    have h := norm_sub_le_norm_sub_add_norm_sub w (s : ℂ) (digit j : ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      hs, shift, add_sub_cancel_left, abs_of_pos (mul_pos ha ht.1)] at h
    rw [hs, shift] at hw
    linarith [mul_le_mul_of_nonneg_left ht.2 ha.le]
  have htri := norm_sub_le_norm_sub_add_norm_sub (digit i : ℂ) w (digit j : ℂ)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (digit i : ℂ) w] at htri
  have hgap := digit_gap hij
  have hhalf : (2*(width m : ℝ))⁻¹ ≤ ‖w-(digit i : ℂ)‖ := by
    have he : (width m : ℝ)⁻¹ = 2*(2*(width m : ℝ))⁻¹ := by
      field_simp [(width_real_pos m).ne']
    linarith [hwd.trans hsmall]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  simpa only [mul_inv_rev, mul_comm a⁻¹, div_eq_mul_inv] using div_le_div_of_nonneg_right hhalf ha.le

noncomputable def otherBound (m k : ℕ) : ℝ := (width m : ℝ) * (farConst k * (2*(width m : ℝ))^(k+1))

lemma cluster_lower (m : ℕ) {a A B : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hra : (width m : ℝ)*a ≤ 1/2) (k : ℕ) (hA : 8 ≤ A)
    (hB : 2*B + 3*(k+1 : ℝ)/(A/2)^(k+2) ≤ ((2*A)⁻¹)^(k+1))
    (hsmall : a*(2*A+1) ≤ (2*(width m : ℝ))⁻¹)
    (hfar : 6 ≤ (2*(width m : ℝ)*a)⁻¹)
    (herror : (otherBound m k+B)*a^(k+1) ≤ B) (n : ℕ) {s : ℝ}
    (hs : s ∈ bands m a A n) {w : ℂ} (hw : 0 < w.im) (hws : ‖w-(s : ℂ)‖ ≤ a^n) :
    B / (a^(k+1))^n + B ≤ |(cluster m a (k+1) w).im| := by
  have ha'' : a ≤ 1/2 := ha'.trans (by norm_num)
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hA' : 2 ≤ A := by linarith
  have hra' : (width m : ℝ)*a < 1 := hra.trans_lt (by norm_num)
  have hC : 0 ≤ farConst k := by unfold farConst; positivity
  induction n generalizing s w with
  | zero =>
    simp only [pow_zero, div_one] at hws ⊢
    simpa only [two_mul] using cluster_base_lower m ha.le ha'' hra k hA hs hws hB
  | succ n ih =>
    rw [bands, mem_iUnion] at hs
    obtain ⟨j, t, ht, rfl⟩ := hs
    have hti := bands_subset m ha ha' hA' n ht
    have hw' : 0 < ((w - digit j) / (a : ℂ)).im := by
      simp only [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact div_pos hw ha
    have hwnear : ‖(w - digit j) / (a : ℂ) - (t : ℂ)‖ ≤ a^n := by
      have he : (w - (digit j : ℂ)) / (a : ℂ) - (t : ℂ) =
          (w - (shift a j t : ℝ)) / (a : ℂ) := by
        unfold shift
        push_cast
        field_simp [show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne']
        ring
      rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact (div_le_iff₀ ha).2 (by simpa only [pow_succ] using hws)
    have hil := ih ht hw' hwnear
    have hws' : ‖w - (shift a j t : ℝ)‖ ≤ a := hws.trans (by
      rw [pow_succ]; exact mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le ha1))
    let term (i : Digit m) := weight i * (((a⁻¹) ^ (k+1) : ℝ) : ℂ) *
      cluster m a (k+1) ((w - digit i) / a)
    classical
    let others := ∑ i ∈ Finset.univ.erase j, term i
    have hsplit : cluster m a (k+1) w = others + term j := by
      rw [cluster_succ m ha ha'' hra' k hw]
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
    have hother : ‖others‖ ≤ otherBound m k := by
      unfold others otherBound
      calc
        _ ≤ ∑ i ∈ Finset.univ.erase j, ‖term i‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.univ.erase j, farConst k * (2*(width m : ℝ))^(k+1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := (Finset.mem_erase.mp hi).1
          have hf := sibling_far m ha hi' rfl hti hws' hsmall
          have hF := cluster_far m ha.le ha'' hra k (hfar.trans hf)
          have hpow := pow_le_pow_left₀ (by positivity) hf (k+1)
          have hF' := hF.trans (div_le_div_of_nonneg_left hC (by positivity) hpow)
          dsimp only [term]
          rw [norm_mul, norm_mul, norm_weight, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          calc
            _ ≤ (a⁻¹)^(k+1) * (farConst k / ((2*(width m : ℝ)*a)⁻¹)^(k+1)) := by gcongr
            _ = _ := by
              rw [inv_pow (2*(width m : ℝ)*a), div_inv_eq_mul, mul_pow (2*(width m : ℝ)) a]
              have he : (a⁻¹)^ (k+1) * a^(k+1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
              calc
                _ = ((a⁻¹)^(k+1)*a^(k+1)) * (farConst k * (2*(width m : ℝ))^(k+1)) := by ring
                _ = _ := by rw [he, one_mul]
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard := Finset.card_le_card (Finset.erase_subset j (Finset.univ : Finset (Digit m)))
          rw [Finset.card_univ, card_digit] at hcard
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hterm : |(term j).im| = (a⁻¹)^(k+1) * |(cluster m a (k+1) ((w-digit j)/a)).im| := by
      dsimp only [term]
      rw [mul_assoc, abs_im_weight, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
        abs_of_nonneg (show 0 ≤ (a⁻¹)^(k+1) by positivity)]
    have hc0 : |(cluster m a (k+1) w).im - others.im| ≤
        |(cluster m a (k+1) w).im| + |others.im| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (cluster m a (k+1) w).im 0 others.im
    have hc := hc0.trans (add_le_add_right ((abs_im_le_norm others).trans hother) _)
    have he : (cluster m a (k+1) w).im - others.im = (term j).im := by rw [hsplit, Complex.add_im, add_sub_cancel_left]
    rw [he, hterm] at hc
    have h₁ := (mul_le_mul_of_nonneg_left hil (show 0 ≤ (a⁻¹)^(k+1) by positivity)).trans hc
    have hpow' : 0 < a^(k+1) := by positivity
    have h₂ : B + otherBound m k ≤ B / a^(k+1) :=
      (le_div_iff₀ hpow').2 (by simpa only [add_comm] using herror)
    rw [inv_pow, inv_mul_eq_div, add_div, div_div, ← pow_succ] at h₁
    linarith

end OMA.Mo450700

-- The Cayley map and its boundary poles.

open Complex

namespace OMA.Mo450700

noncomputable def cayley (z : ℂ) : ℂ := I * (1 - z) / (1 + z)
noncomputable def pole (x : ℝ) : ℂ := (I - x) / (I + x)

lemma one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have hn : z = -1 := by linear_combination h
  norm_num [hn] at hz

lemma norm_I_add_real (x : ℝ) : ‖I + (x : ℂ)‖ ^ 2 = 1 + x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, add_im, I_re, I_im, ofReal_re, ofReal_im, zero_add, add_zero]
  ring

lemma norm_I_sub_real (x : ℝ) : ‖I - (x : ℂ)‖ ^ 2 = 1 + x ^ 2 := by
  simpa only [ofReal_neg, sub_eq_add_neg, neg_sq] using norm_I_add_real (-x)

lemma I_add_real_ne_zero (x : ℝ) : I + (x : ℂ) ≠ 0 := by
  intro h
  have hn := congrArg Complex.im h
  simp at hn

lemma norm_I_add_real_ge (x : ℝ) : 1 ≤ ‖I + (x : ℂ)‖ := by
  have h := norm_I_add_real x
  nlinarith [norm_nonneg (I + (x : ℂ)), sq_nonneg x]

lemma pole_norm (x : ℝ) : ‖pole x‖ = 1 := by
  rw [pole, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (I_add_real_ne_zero x))]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((norm_I_sub_real x).trans (norm_I_add_real x).symm)

lemma cayley_sub_real_eq (x : ℝ) {z : ℂ} (hz : 1 + z ≠ 0) :
    cayley z - x = (I + x) * (pole x - z) / (1 + z) := by
  have hx := I_add_real_ne_zero x
  unfold cayley pole
  field_simp
  ring

lemma cayley_im (z : ℂ) : (cayley z).im = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
  rw [cayley, Complex.div_im, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply z]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

lemma cayley_dist_pole (x : ℝ) {z : ℂ} (hz : 1 + z ≠ 0) :
    ‖cayley z - x‖ * ‖1 + z‖ = ‖I + (x : ℂ)‖ * ‖pole x - z‖ := by
  rw [cayley_sub_real_eq x hz, norm_div, norm_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

lemma cayley_dist_ge (x : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖pole x - z‖ / 2 ≤ ‖cayley z - x‖ := by
  have h := cayley_dist_pole x (one_add_ne_zero_of_norm_lt_one hz)
  have h₂ : ‖1 + z‖ ≤ 2 := by simpa using (norm_add_le 1 z).trans (by simp; linarith)
  have ha := mul_le_mul_of_nonneg_left h₂ (norm_nonneg (cayley z - (x : ℂ)))
  have hb := mul_le_mul_of_nonneg_right (norm_I_add_real_ge x) (norm_nonneg (pole x - z))
  rw [h] at ha
  linarith

lemma pole_left_distance (x : ℝ) (z : ℂ) : 1 - ‖z‖ ≤ ‖pole x - z‖ := by
  have h := norm_add_le (pole x - z) z
  rw [sub_add_cancel, pole_norm] at h
  linarith

lemma cayley_im_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (cayley z).im := by
  rw [cayley_im]
  exact div_pos (by nlinarith [norm_nonneg z])
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (one_add_ne_zero_of_norm_lt_one hz)))

lemma differentiableOn_cayley : DifferentiableOn ℂ cayley (Metric.ball 0 1) := by
  intro z hz
  unfold cayley
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.div (by fun_prop) (by fun_prop)
  exact one_add_ne_zero_of_norm_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using hz)

lemma pole_eq_exp (x : ℝ) : pole x = exp ((2 * Real.arctan x : ℝ) * I) := by
  rw [pole, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_two_mul, Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan]
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hsq' : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by exact_mod_cast hsq
  have hI := Complex.I_sq
  push_cast
  field_simp [I_add_real_ne_zero x, hs.ne']
  linear_combination (2 * I) * hsq' - (2 * (x : ℂ)) * hI

end OMA.Mo450700

-- Integrating inverse powers of the distance to a pole.

open Complex MeasureTheory Set

namespace OMA.Mo450700

noncomputable def circle (r θ : ℝ) : ℂ := (r : ℂ) * exp (θ * I)
noncomputable def poleDistance (r φ θ : ℝ) : ℝ := ‖circle 1 φ - circle r θ‖

lemma norm_circle (r θ : ℝ) : ‖circle r θ‖ = |r| := by simp [circle, Complex.norm_real]

lemma poleDistance_ge {r : ℝ} (hr : 0 ≤ r) (φ θ : ℝ) : 1 - r ≤ poleDistance r φ θ := by
  have := norm_add_le (circle 1 φ - circle r θ) (circle r θ)
  rw [sub_add_cancel, norm_circle, abs_one, norm_circle, abs_of_nonneg hr] at this
  exact sub_le_iff_le_add.mpr this

lemma poleDistance_shift (r φ θ : ℝ) : poleDistance r φ θ = poleDistance r 0 (θ - φ) := by
  have he : exp ((θ : ℂ) * I) = exp ((φ : ℂ) * I) * exp (((θ - φ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold poleDistance circle
  rw [he]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [show exp ((φ : ℂ) * I) - (r : ℂ) * (exp ((φ : ℂ) * I) * exp (↑(θ - φ) * I)) =
    exp ((φ : ℂ) * I) * (1 - (r : ℂ) * exp (↑(θ - φ) * I)) by ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma circle_periodic (r : ℝ) : Function.Periodic (circle r) (2 * Real.pi) := by
  intro θ
  have h := Complex.exp_periodic (θ * I)
  unfold circle
  congr 1
  convert h using 2
  push_cast
  ring

lemma abs_angle_le_pi_mul_poleDistance {r θ : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hθ : |θ| ≤ Real.pi) :
    |θ| ≤ Real.pi * poleDistance r 0 θ := by
  have hsin : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have h := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
    have he : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
      rcases le_total 0 θ with hθ₀ | hθ₀
      · rw [abs_of_nonneg hθ₀, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith) (by linarith [(le_abs_self θ), Real.pi_pos]))]
      · rw [abs_of_nonpos hθ₀, neg_div, Real.sin_neg,
          abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
            (by linarith [neg_le_abs θ, Real.pi_pos]))]
    rw [he] at h
    convert h using 1
    ring
  have hnorm : ‖circle 1 θ - circle 1 0‖ = 2 * |Real.sin (θ / 2)| := by
    simpa only [circle, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_comm (θ : ℂ) I, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
        (Complex.norm_exp_I_mul_ofReal_sub_one (x := θ))
  have hd : ‖circle 1 θ - circle r θ‖ = 1 - r := by
    simp only [circle, Complex.ofReal_one, one_mul]
    rw [show exp ((θ : ℂ) * I) - (r : ℂ) * exp ((θ : ℂ) * I) =
      (1 - (r : ℂ)) * exp ((θ : ℂ) * I) by ring, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr'.le)]
  have htri := norm_sub_le_norm_sub_add_norm_sub (circle 1 θ) (circle r θ) (circle 1 0)
  rw [hnorm, hd, norm_sub_rev (circle r θ) (circle 1 0)] at htri
  have hroom := poleDistance_ge hr 0 θ
  have ha : |Real.sin (θ / 2)| ≤ poleDistance r 0 θ := by dsimp [poleDistance] at hroom ⊢; linarith
  exact (div_le_iff₀ Real.pi_pos).mp (hsin.trans ha) |>.trans_eq (mul_comm _ _)

lemma abs_power_integral (q t : ℝ) (hq : 1 < q) (ht : 0 < t) :
    (∫ θ in -Real.pi..Real.pi, (t + |θ|) ^ (-q)) ≤ 2 / (q - 1) * t ^ (1 - q) := by
  have hcont : Continuous (fun θ : ℝ => (t + |θ|) ^ (-q)) :=
    (continuous_const.add continuous_abs).rpow_const (fun θ => Or.inl ((add_pos_of_pos_of_nonneg ht (abs_nonneg θ)).ne'))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)
  have hneg : (∫ θ in -Real.pi..0, (t + |θ|) ^ (-q)) =
      ∫ θ in 0..Real.pi, (t + |θ|) ^ (-q) := by
    simpa only [abs_neg, neg_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
        (f := fun θ : ℝ => (t + |θ|) ^ (-q))).symm
  have hval : (∫ θ in (0 : ℝ)..Real.pi, (t + |θ|) ^ (-q)) =
      ((Real.pi + t) ^ (1 - q) - t ^ (1 - q)) / (1 - q) := by
    calc
      _ = ∫ θ in (0 : ℝ)..Real.pi, (θ + t) ^ (-q) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le Real.pi_pos.le] at hx
        simp only [abs_of_nonneg hx.1, add_comm t x]
      _ = ∫ θ in t..Real.pi + t, θ ^ (-q) := by
        simpa using (intervalIntegral.integral_comp_add_right (a := (0 : ℝ))
          (b := Real.pi) (fun θ : ℝ => θ ^ (-q)) t)
      _ = _ := by
        have hz : (0 : ℝ) ∉ uIcc t (Real.pi + t) := by
          rw [uIcc_of_le (by linarith [Real.pi_pos])]
          exact fun h => ht.not_ge h.1
        rw [integral_rpow (Or.inr ⟨by linarith, hz⟩), show -q + 1 = 1 - q by ring]
  have hterm : 0 ≤ (Real.pi + t) ^ (1 - q) := Real.rpow_nonneg (by positivity) _
  rw [← hadd, hneg, hval]
  have he (x y : ℝ) : (x - y) / (1 - q) = (y - x) / (q - 1) := by
    rw [show 1 - q = -(q - 1) by ring, div_neg, ← neg_div, neg_sub]
  rw [he]
  calc
    _ ≤ t ^ (1 - q) / (q - 1) + t ^ (1 - q) / (q - 1) := by
      have h := div_le_div_of_nonneg_right (sub_le_self (t ^ (1 - q)) hterm) (sub_nonneg.mpr hq.le)
      exact add_le_add h h
    _ = _ := by ring

lemma circle_inverse_integral (q : ℝ) (hq : 1 < q) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (φ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), poleDistance r φ θ ^ (-q)) ≤
      ((1 + Real.pi) ^ q * (2 / (q - 1))) * (1 - r) ^ (1 - q) := by
  have ht : 0 < 1 - r := sub_pos.mpr hr'
  have hcont : Continuous (fun θ : ℝ => poleDistance r 0 θ ^ (-q)) := by
    apply Continuous.rpow_const
    · unfold poleDistance circle
      fun_prop
    · intro θ
      exact Or.inl (ht.trans_le (poleDistance_ge hr 0 θ)).ne'
  have hperiod : Function.Periodic (fun θ : ℝ => poleDistance r 0 θ ^ (-q)) (2 * Real.pi) := by
    intro θ
    change ‖circle 1 0 - circle r (θ + (2 * Real.pi))‖ ^ (-q) = _
    rw [circle_periodic]
    rfl
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), poleDistance r φ θ ^ (-q)) =
      ∫ θ in -Real.pi..Real.pi, poleDistance r 0 θ ^ (-q) := by
    simp_rw [poleDistance_shift r φ, sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_add_right (fun θ => poleDistance r 0 θ ^ (-q)) (-φ)]
    simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring,
      add_comm (2 * Real.pi) (-φ)] using hperiod.intervalIntegral_add_eq (-φ) (-Real.pi)
  rw [hshift]
  calc
    _ ≤ ∫ θ in -Real.pi..Real.pi, (1 + Real.pi) ^ q * (1 - r + |θ|) ^ (-q) := by
      apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hcont.intervalIntegrable _ _)
      · exact (continuous_const.mul ((continuous_const.add continuous_abs).rpow_const
          (fun θ => Or.inl ((add_pos_of_pos_of_nonneg ht (abs_nonneg θ)).ne')))).intervalIntegrable _ _
      · intro θ hθ
        have hθ' : |θ| ≤ Real.pi := abs_le.mpr hθ
        have hlow := add_le_add (poleDistance_ge hr 0 θ) (abs_angle_le_pi_mul_poleDistance hr hr' hθ')
        rw [← one_add_mul] at hlow
        have hcoef : 0 < 1 + Real.pi := by positivity
        have hbase : 0 < 1 - r + |θ| := by positivity
        have h := Real.rpow_le_rpow_of_nonpos
          (show 0 < (1 - r + |θ|) / (1 + Real.pi) from div_pos hbase hcoef)
          ((div_le_iff₀ hcoef).2 (by rw [mul_comm]; exact hlow)) (by linarith : -q ≤ 0)
        simpa only [Real.div_rpow hbase.le hcoef.le, Real.rpow_neg hcoef.le, div_inv_eq_mul,
          mul_comm] using h
    _ = (1 + Real.pi) ^ q * (∫ θ in -Real.pi..Real.pi, (1 - r + |θ|) ^ (-q)) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact abs_power_integral q (1 - r) hq ht

end OMA.Mo450700

-- Integral inequalities for exponents at most one.

open Complex Filter Set MeasureTheory
open scoped Topology BigOperators

namespace OMA.Mo450700

noncomputable def pIntegral (p : ℝ) (g : ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), |g θ| ^ p

lemma abs_add_rpow_le (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (u v : ℝ) :
    |u + v| ^ p ≤ |u| ^ p + |v| ^ p :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp hp1)

lemma continuous_abs_rpow {p : ℝ} (hp : 0 ≤ p) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun θ => |g θ| ^ p) := hg.abs.rpow_const (fun _ => Or.inr hp)

lemma pIntegral_add_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {g h : ℝ → ℝ}
    (hg : Continuous g) (hh : Continuous h) :
    pIntegral p (fun θ => g θ + h θ) ≤ pIntegral p g + pIntegral p h := by
  unfold pIntegral
  have hgi := (continuous_abs_rpow hp hg).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hhi := (continuous_abs_rpow hp hh).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  rw [← intervalIntegral.integral_add hgi hhi]
  exact intervalIntegral.integral_mono_on (by positivity)
    ((continuous_abs_rpow hp (hg.add hh)).intervalIntegrable _ _) (hgi.add hhi)
    (fun θ _ => abs_add_rpow_le p hp hp1 _ _)

lemma pIntegral_sum_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    pIntegral p (fun θ => ∑ i ∈ s, g i θ) ≤ ∑ i ∈ s, pIntegral p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pIntegral, Real.zero_rpow hp.ne']
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h₁ := hg i (Finset.mem_insert_self _ _)
    have h₂ : ∀ j ∈ s, Continuous (g j) := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    exact (pIntegral_add_le hp.le hp1 h₁ (continuous_finsetSum _ h₂)).trans
      (add_le_add_right (ih h₂) _)

lemma pIntegral_congr_abs (p : ℝ) {g h : ℝ → ℝ} (he : ∀ θ, |g θ| = |h θ|) :
    pIntegral p g = pIntegral p h := by simp only [pIntegral, he]

lemma pIntegral_const {p : ℝ} (v : ℝ) : pIntegral p (fun _ => v) = (2 * Real.pi) * |v|^p := by
  simp [pIntegral]

lemma pIntegral_limit_le {p : ℝ} (hp : 0 ≤ p) {g : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, Continuous (u n)) (C : ℝ)
    (hC : ∀ n θ, |u n θ| ≤ C) (ht : ∀ θ, Tendsto (fun n => u n θ) atTop (𝓝 (g θ)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, pIntegral p (u n) ≤ B) : pIntegral p g ≤ B := by
  unfold pIntegral at *
  have hD : Tendsto (fun n => ∫ θ in (0 : ℝ)..(2 * Real.pi), |u n θ|^p)
      atTop (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), |g θ|^p)) := by
    simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C^p)
      (fun n => (continuous_abs_rpow hp (hu n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun θ => ?_) (ae_of_all _ fun θ => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hC n θ) hp
    · exact ((continuous_abs_rpow hp continuous_id).continuousAt (x := g θ)).tendsto.comp (ht θ)
  exact le_of_tendsto hD hB

end OMA.Mo450700

-- The disk trace and the little-o comparison.

open Complex Filter Asymptotics Set MeasureTheory
open scoped Topology

namespace OMA.Mo450700

lemma continuous_trace (f : ℂ → ℂ) (hf : ContinuousOn f (Metric.ball 0 1))
    {r : ℝ} (hr : |r| < 1) : Continuous (fun θ : ℝ => f ((r : ℂ) * exp (θ * I))) := by
  apply hf.comp_continuous
  · fun_prop
  · intro θ
    simp [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, hr]

lemma notLittleO_of_profile {u : ℝ → ℝ} {r : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hr : Tendsto r atTop (𝓝[<] (1 : ℝ)))
    (hlo : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ u (r n))
    (hhi : ∀ᶠ n : ℕ in atTop, |Real.log (1 / (1 - r n))| ≤ C * (n : ℝ)) :
    ¬ u =o[𝓝[<] (1 : ℝ)] (fun s => Real.log (1 / (1 - s))) := by
  intro h
  have hcomp := hr.eventually (h.def (show 0 < c / (2 * C) by positivity))
  have hn : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hcomp, hlo, hhi, hn] with n hncomp hnlo hnhi hnpos
    have ha : c * (n : ℝ) ≤ ‖u (r n)‖ := hnlo.trans (le_abs_self _)
    have hb := ha.trans (hncomp.trans (mul_le_mul_of_nonneg_left hnhi (by positivity)))
    have hrewrite : c / (2 * C) * (C * (n : ℝ)) = c * (n : ℝ) / 2 := by field_simp
    rw [hrewrite] at hb
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hnpos)
    nlinarith [mul_pos hc hnreal]
  exact hfalse.exists.choose_spec

end OMA.Mo450700

-- Summing the imaginary-part contributions.

open Complex Filter Set MeasureTheory
open scoped Topology BigOperators

namespace OMA.Mo450700

lemma rpow_of_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (p : ℝ) : (x^n)^p = (x^p)^n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

lemma mass_scaling (p : ℝ) (m k : ℕ) {a : ℝ} (ha : 0 < a)
    (hm : (width m : ℝ)*a^(1-(k+1 : ℝ)*p) = 1) :
    (width m : ℝ)*a = (a^(k+1))^p := by
  rw [← Real.rpow_natCast_mul ha.le, Nat.cast_add, Nat.cast_one]
  calc
    (width m : ℝ)*a = (width m : ℝ)*a^((1-(k+1 : ℝ)*p) + (k+1)*p) := by
      rw [show (1-(k+1 : ℝ)*p) + (k+1)*p = 1 by ring, Real.rpow_one]
    _ = _ := by rw [Real.rpow_add ha, ← mul_assoc, hm, one_mul]

lemma integral_bands_lower (m k : ℕ) {p a A B : ℝ} (hp : 0 < p) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hA : 2 ≤ A) (hB : 0 < B) (hgap : a*(2*A) < (width m : ℝ)⁻¹)
    (hm : (width m : ℝ)*a^(1-(k+1 : ℝ)*p) = 1) (M : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ n ≤ M, ∀ s ∈ bands m a A n, B/(a^(k+1))^n ≤ |g s|) :
    ((M : ℝ)+1)*(A*B^p) ≤ ∫ s in (0 : ℝ)..(2*A), |g s|^p := by
  have hA₀ : 0 < 2*A := by linarith
  let V := Finset.range (M+1)
  let S := bands m a A
  let F := fun s => |g s|^p
  have hfi : IntegrableOn F (Ioc 0 (2*A)) :=
    ((continuous_abs_rpow hp.le hg).intervalIntegrable (μ := volume) 0 (2*A)).1
  have hi (n : ℕ) : IntegrableOn F (S n) := hfi.mono_set (bands_subset m ha ha' hA n)
  have hmeas (n : ℕ) : MeasurableSet (S n) := bands_measurable m ha.ne' n
  have hh (n : ℕ) (hn : n ∈ V) : A*B^p ≤ ∫ s in S n, F s := by
    let C := (B/(a^(k+1))^n)^p
    have hvol : volume (S n) < ⊤ := by rw [volume_bands m ha ha' hA hgap]; simp
    have hci : IntegrableOn (fun _ : ℝ => C) (S n) := integrableOn_const hvol.ne
    have hmono : (∫ _ in S n, C) ≤ ∫ s in S n, F s := by
      apply setIntegral_mono_on hci (hi n) (hmeas n)
      intro s hs
      exact Real.rpow_le_rpow (by positivity) (h n (by simpa [V] using hn) s hs) hp.le
    have hpos : 0 < ((width m : ℝ)*a)^n := pow_pos (mul_pos (width_real_pos m) ha) n
    have hval : (∫ _ in S n, C) = A*B^p := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_bands m ha ha' hA hgap,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ ((width m : ℝ)*a)^n * A)]
      dsimp only [C]
      rw [Real.div_rpow hB.le (by positivity), rpow_of_pow (a^(k+1)) (by positivity), ← mass_scaling p m k ha hm]
      field_simp [hpos.ne']
    exact hval.ge.trans hmono
  calc
    _ = ∑ _n ∈ V, A*B^p := by simp [V, nsmul_eq_mul, Nat.cast_add]
    _ ≤ ∑ n ∈ V, ∫ s in S n, F s := Finset.sum_le_sum hh
    _ = ∫ s in ⋃ n ∈ V, S n, F s := by
      symm
      exact integral_biUnion_finset V (fun n _ => hmeas n)
        (fun i _ j _ hij => bands_disjoint m ha ha' hA hgap hij) (fun n _ => hi n)
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hA₀.le]
      apply setIntegral_mono_set hfi (ae_of_all _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
      exact ae_of_all _ (by
        intro x hx
        obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hx
        exact bands_subset m ha ha' hA i hi)

lemma angular_integral_lower (A : ℝ) (hA : 0 ≤ A) {g : ℝ → ℝ} (hg : Continuous g)
    (hpos : ∀ θ, 0 ≤ g θ) :
    (2 / (1+(2*A)^2)) * (∫ s in (0 : ℝ)..(2*A), g (2*Real.arctan s)) ≤
      ∫ θ in (0 : ℝ)..(2*Real.pi), g θ := by
  let φ : ℝ → ℝ := fun s => 2*Real.arctan s
  let D : ℝ → ℝ := fun s => 2/(1+s^2)
  let c := 2/(1+(2*A)^2)
  have hD : Continuous D := continuous_const.div (by fun_prop) (fun _ => by positivity)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hd (s : ℝ) : HasDerivAt φ (D s) s := by
    simpa only [φ, D, div_eq_mul_inv, one_mul] using (Real.hasDerivAt_arctan s).const_mul (2 : ℝ)
  have hd' : ∫ s in (0 : ℝ)..(2*A), g (φ s) * D s = ∫ θ in φ 0..φ (2*A), g θ :=
    intervalIntegral.integral_comp_mul_deriv (fun x _ => hd x) hD.continuousOn hg
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have hφa : 0 ≤ φ (2*A) := by
    have h := Real.arctan_mono (show (0 : ℝ) ≤ 2*A by positivity)
    rw [Real.arctan_zero] at h
    exact mul_nonneg (by norm_num) h
  have hφπ : φ (2*A) ≤ 2*Real.pi := by
    have h := Real.arctan_lt_pi_div_two (2*A)
    dsimp [φ]
    linarith [Real.pi_pos]
  calc
    _ = ∫ s in (0 : ℝ)..(2*A), c * g (φ s) := by rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ s in (0 : ℝ)..(2*A), g (φ s) * D s := by
      refine intervalIntegral.integral_mono_on (by positivity)
        ((continuous_const.mul (hg.comp hφ)).intervalIntegrable _ _)
        (((hg.comp hφ).mul hD).intervalIntegrable _ _) ?_
      intro s hs
      have hsd : c ≤ D s := by
        unfold c D
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact add_le_add_right (pow_le_pow_left₀ hs.1 hs.2 2) 1
      exact (mul_le_mul_of_nonneg_right hsd (hpos _)).trans_eq (mul_comm _ _)
    _ = _ := hd'
    _ ≤ _ := by
      rw [hφ₀, intervalIntegral.integral_of_le hφa, intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
      apply setIntegral_mono_set ((hg.intervalIntegrable (μ := volume) 0 (2*Real.pi)).1)
        (ae_of_all _ hpos)
      exact ae_of_all _ (Ioc_subset_Ioc_right hφπ)

lemma cayley_radial_near {A r s : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1)
    (hs : s ∈ Icc 0 (2*A)) (ht : 1-r ≤ (1+2*A)⁻¹) :
    ‖cayley (circle r (2 * Real.arctan s)) - (s : ℂ)‖ ≤ (1+2*A)^2 * (1-r) := by
  let M := 1+2*A
  let z := circle r (2 * Real.arctan s)
  have hM : 0 < M := by dsimp [M]; positivity
  have hz' : z = (r : ℂ)*pole s := by rw [pole_eq_exp]; rfl
  have hz : ‖z‖ < 1 := by rw [norm_circle, abs_of_nonneg hr]; exact hr'
  have hIs : ‖I + (s : ℂ)‖ ≤ M := by
    calc
      _ ≤ ‖I‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2]
  have hPS : ‖1 + pole s‖ = 2/‖I+(s : ℂ)‖ := by
    rw [show 1+pole s = 2*I/(I+(s : ℂ)) by unfold pole; field_simp [I_add_real_ne_zero s]; ring,
      norm_div, norm_mul, norm_I, mul_one]
    norm_num
  have hB : 2/M ≤ ‖1+pole s‖ := by
    rw [hPS]
    exact div_le_div_of_nonneg_left (by norm_num) (norm_pos_iff.mpr (I_add_real_ne_zero s)) hIs
  have hdist : ‖pole s-z‖ = 1-r := by
    rw [hz', show pole s - (r : ℂ)*pole s = (1-(r : ℂ))*pole s by ring, norm_mul, pole_norm,
      mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hr')]
  have hS : M⁻¹ ≤ ‖1+z‖ := by
    have h := norm_add_le (1+z) (pole s-z)
    rw [show 1+z+(pole s-z) = 1+pole s by ring, hdist] at h
    rw [div_eq_mul_inv] at hB
    linarith
  have h := cayley_dist_pole s (one_add_ne_zero_of_norm_lt_one hz)
  rw [hdist] at h
  have ha := mul_le_mul_of_nonneg_left hS (norm_nonneg (cayley z - (s : ℂ)))
  have hb := mul_le_mul_of_nonneg_right hIs (sub_nonneg.mpr hr'.le)
  rw [h] at ha
  have he := (div_le_iff₀ hM).mp ((by simpa only [div_eq_mul_inv] using ha.trans hb) :
    ‖cayley z - (s : ℂ)‖ / M ≤ M*(1-r))
  refine he.trans_eq ?_
  dsimp [M]
  ring

noncomputable def analyticWitness (m k : ℕ) (a : ℝ) (z : ℂ) : ℂ := cluster m a (k+1) (cayley z)

lemma witness_differentiable (m k : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hNa : (width m : ℝ)*a < 1) : DifferentiableOn ℂ (analyticWitness m k a) (Metric.ball 0 1) := by
  refine (cluster_differentiable m ha ha' hNa k).comp differentiableOn_cayley ?_
  intro z hz
  exact cayley_im_pos (by simpa [Metric.mem_ball, dist_zero_right] using hz)

noncomputable def approach (a A : ℝ) (n : ℕ) : ℝ := 1 - ((1+2*A)^2)⁻¹*a^n

lemma approach_mem {a A : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hA : 0 ≤ A) (n : ℕ) :
    approach a A n ∈ Ico (0 : ℝ) 1 := by
  have hM : 1 ≤ (1+2*A)^2 := by nlinarith
  have hI : ((1+2*A)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  refine ⟨?_, ?_⟩
  · exact sub_nonneg.mpr (mul_le_one₀ hI (by positivity) (pow_le_one₀ ha.le ha'))
  · exact sub_lt_self 1 (by positivity)

lemma witness_growth (m k : ℕ) {p a A B : ℝ} (hp : 0 < p) (ha : 0 < a) (ha' : a ≤ 1/4)
    (hNa : (width m : ℝ)*a ≤ 1/2) (hA : 8 ≤ A) (hB₀ : 0 < B)
    (hB : 2*B + 3*(k+1 : ℝ)/(A/2)^(k+2) ≤ ((2*A)⁻¹)^(k+1))
    (hsmall : a*(2*A+1) ≤ (2*(width m : ℝ))⁻¹)
    (hfar : 6 ≤ (2*(width m : ℝ)*a)⁻¹)
    (herror : (otherBound m k+B)*a^(k+1) ≤ B)
    (hm : (width m : ℝ)*a^(1-(k+1 : ℝ)*p) = 1) (N : ℕ) :
    (2/(1+(2*A)^2)*(A*B^p))*((N : ℝ)+1) ≤
      pIntegral p (fun θ => (analyticWitness m k a (circle (approach a A N) θ)).im) := by
  let r := approach a A N
  have hA₀ : 0 ≤ A := by linarith
  have hA' : 2 ≤ A := by linarith
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hgap : a*(2*A) < (width m : ℝ)⁻¹ := by
    have he : (2*(width m : ℝ))⁻¹ = (width m : ℝ)⁻¹/2 := by field_simp [(width_real_pos m).ne']
    rw [he] at hsmall
    linarith [inv_pos.mpr (width_real_pos m)]
  have hr := approach_mem ha ha1 hA₀ N
  have htrace : Continuous (fun θ => (analyticWitness m k a (circle r θ)).im) :=
    Complex.continuous_im.comp (continuous_trace _ (witness_differentiable m k ha.le
      (ha'.trans (by norm_num)) (hNa.trans_lt (by norm_num))).continuousOn
      (by rw [abs_of_nonneg hr.1]; exact hr.2))
  have hBnd (n : ℕ) (hn : n ≤ N) (s : ℝ) (hs : s ∈ bands m a A n) :
      B/(a^(k+1))^n ≤ |(analyticWitness m k a (circle r (2*Real.arctan s))).im| := by
    have hs' := bands_subset m ha ha' hA' n hs
    let M := 1+2*A
    have hM : 0 < M := by dsimp [M]; positivity
    have hM' : 1 ≤ M := by dsimp [M]; linarith
    have ht : 1-r = (M^2)⁻¹*a^N := by dsimp [r, approach, M]; ring
    have htn : 1-r ≤ M⁻¹ := by
      rw [ht]
      have h₁ := mul_le_of_le_one_right (by positivity : 0 ≤ (M^2)⁻¹) (pow_le_one₀ ha.le ha1 (n := N))
      exact h₁.trans (inv_anti₀ hM (by rw [pow_two]; exact le_mul_of_one_le_right hM.le hM'))
    have hnear := cayley_radial_near hA₀ hr.1 hr.2 ⟨hs'.1.le, hs'.2⟩ htn
    change _ ≤ M^2*(1-r) at hnear
    rw [ht, ← mul_assoc, mul_inv_cancel₀ (by positivity : M^2 ≠ 0), one_mul] at hnear
    have hnear' := hnear.trans (pow_le_pow_of_le_one ha.le ha1 hn)
    have hw : 0 < (cayley (circle r (2*Real.arctan s))).im := cayley_im_pos (by
      rw [norm_circle, abs_of_nonneg hr.1]; exact hr.2)
    exact (le_add_of_nonneg_right hB₀.le).trans
      (cluster_lower m ha ha' hNa k hA hB hsmall hfar herror n hs hw hnear')
  have h := integral_bands_lower m k hp ha ha' hA' hB₀ hgap hm N
    (htrace.comp (continuous_const.mul Real.continuous_arctan)) hBnd
  have h' := angular_integral_lower A hA₀ (continuous_abs_rpow hp.le htrace) (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  calc
    _ = (2/(1+(2*A)^2))*(((N : ℝ)+1)*(A*B^p)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans h'

end OMA.Mo450700

-- Choosing the pole order and contraction.

open Filter
open scoped Topology

namespace OMA.Mo450700

lemma width_real_one_le (m : ℕ) : 1 ≤ (width m : ℝ) := by
  exact_mod_cast width_pos m

lemma exists_order (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ k : ℕ, (k+1 : ℝ)*p ≤ 1 ∧ 1 < (k+2 : ℝ)*p := by
  let q := 1 / p
  have hq : 1 ≤ q := (le_div_iff₀ hp).2 (by simpa using hp1)
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hceil := Nat.lt_floor_add_one q
  have hfloor := Nat.floor_le hq₀
  have hnat : 1 ≤ ⌊q⌋₊ := Nat.le_floor (by simpa using hq)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hnat)
  rw [hk, Nat.cast_succ] at hfloor hceil
  exact ⟨k, (le_div_iff₀ hp).1 hfloor, (div_lt_iff₀ hp).1 (by convert hceil using 1; ring)⟩

lemma exists_scales (p : ℝ) (k : ℕ) (hk : (k+1 : ℝ)*p ≤ 1) (hk' : 1 < (k+2 : ℝ)*p)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ (m : ℕ) (a : ℝ),
      0 < a ∧ (width m : ℝ)*a < u ∧ (width m : ℝ)^(k+2) * a^(k+1) < v ∧
        (width m : ℝ) * a ^ (1-(k+1 : ℝ)*p) = 1 := by
  let e := 1-(k+1 : ℝ)*p
  have he₀ : 0 ≤ e := sub_nonneg.mpr hk
  rcases he₀.eq_or_lt with he | he
  · let a := min u (min v 1) / 2
    have h₀ : 0 < a := by dsimp [a]; positivity
    have h₁ : a < u := by dsimp [a]; linarith [min_le_left u (min v 1)]
    have h₂ : a < v := by dsimp [a]; linarith [(min_le_right u (min v 1)).trans (min_le_left v 1)]
    have h₃ : a ≤ 1 := by dsimp [a]; linarith [(min_le_right u (min v 1)).trans (min_le_right v 1)]
    refine ⟨0, a, h₀, ?_, ?_, ?_⟩
    · simpa [width] using h₁
    · have hpow : a^(k+1) ≤ a := by
        rw [pow_succ]
        exact mul_le_of_le_one_left h₀.le (pow_le_one₀ h₀.le h₃)
      simpa [width] using hpow.trans_lt h₂
    · change (width 0 : ℝ) * a^e = 1
      rw [← he]; norm_num [width]
  · have hkR : (1 : ℝ) ≤ (k+1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hp₀ : 0 < p := by nlinarith
    have hsmall : (k+2 : ℝ)*e < (k+1 : ℝ) := by
      have ha : 1 < (k+2 : ℝ)*((k+1 : ℝ)*p) := calc
        (1 : ℝ) < (k+2 : ℝ)*p := hk'
        _ ≤ _ := by nlinarith
      dsimp [e]
      nlinarith
    have he₁ : e < 1 := by dsimp [e]; nlinarith
    let N : ℕ → ℝ := fun m => (width m : ℝ)
    let a : ℕ → ℝ := fun m => N m ^ (-(1/e))
    have hN (m : ℕ) : 0 < N m := width_real_pos m
    have ha (m : ℕ) : 0 < a m := Real.rpow_pos_of_pos (hN m) _
    have hId (m : ℕ) : N m * (a m)^e = 1 := by
      dsimp [a]
      rw [← Real.rpow_mul (hN m).le, show -(1/e)*e = -1 by field_simp [he.ne'],
        Real.rpow_neg_one, mul_inv_cancel₀ (hN m).ne']
    have hN_tend : Tendsto N atTop atTop := by
      apply Filter.tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
      intro m
      simp only [N, width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hq₀ : 0 < 1/e - 1 := by
      have h : 1 < 1/e := (lt_div_iff₀ he).2 (by simpa using he₁)
      linarith
    have hq₁ : 0 < (k+1 : ℝ)/e - (k+2 : ℝ) := by
      have h := (lt_div_iff₀ he).2 hsmall
      linarith
    have ht₀ : Tendsto (fun m => N m * a m) atTop (𝓝 0) := by
      convert (tendsto_rpow_neg_atTop hq₀).comp hN_tend using 1
      ext m
      change N m * N m ^ (-(1/e)) = N m ^ (-(1/e - 1))
      nth_rw 1 [← Real.rpow_one (N m)]
      rw [← Real.rpow_add (hN m)]
      congr 1; ring
    have ht₁ : Tendsto (fun m => N m^(k+2) * (a m)^(k+1)) atTop (𝓝 0) := by
      convert (tendsto_rpow_neg_atTop hq₁).comp hN_tend using 1
      ext m
      change N m^(k+2) * (N m ^ (-(1/e)))^(k+1) = N m ^ (-((k+1 : ℝ)/e - (k+2 : ℝ)))
      simp only [← Real.rpow_natCast, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      rw [← Real.rpow_mul (hN m).le, ← Real.rpow_add (hN m)]
      congr 1; ring
    have hB₀ := ht₀.eventually (gt_mem_nhds hu)
    have hB₁ := ht₁.eventually (gt_mem_nhds hv)
    obtain ⟨m, hm₀, hm₁⟩ := (hB₀.and hB₁).exists
    exact ⟨m, a m, ha m, hm₀, hm₁, hId m⟩

lemma near_scale (a t : ℝ) (ha : 0 < a) (ha1 : a < 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ n : ℕ, a ^ n ≤ t ∧ a * t ≤ a ^ n := by
  have h := exists_pow_lt_of_lt_one ht ha1
  have hex : ∃ n : ℕ, a ^ n ≤ t := h.imp (fun _ h => h.le)
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hn : Nat.find hex with
  | zero => simp only [pow_zero]; nlinarith
  | succ n =>
    have hbad := Nat.find_min hex (show n < Nat.find hex by omega)
    rw [pow_succ]
    simpa only [mul_comm a t] using mul_le_mul_of_nonneg_right (le_of_not_ge hbad) ha.le

end OMA.Mo450700

-- Real-part and refinement estimates on the circle.

open Complex Set MeasureTheory
open scoped BigOperators

namespace OMA.Mo450700

lemma norm_pole_sub_circle (x r θ : ℝ) : ‖pole x - circle r θ‖ = poleDistance r (2 * Real.arctan x) θ := by
  rw [poleDistance, pole_eq_exp]
  simp [circle]

lemma abs_re_cayley_kernel (k : ℕ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (θ : ℝ) :
    |(kernel (k+1) x (cayley (circle r θ))).re| ≤
      (2*(k+1 : ℝ)*2^k)*(1-r) / poleDistance r (2*Real.arctan x) θ ^ (k+2) := by
  let z := circle r θ
  let D := poleDistance r (2*Real.arctan x) θ
  let S := ‖1+z‖
  let V := ‖cayley z - x‖
  let W := ‖I + (x : ℂ)‖
  have hz₀ : ‖z‖ = r := by rw [norm_circle, abs_of_nonneg hr]
  have hz : ‖z‖ < 1 := hz₀.trans_lt hr'
  have hS₀ := one_add_ne_zero_of_norm_lt_one hz
  have hS : 0 < S := norm_pos_iff.mpr hS₀
  have hD : 0 < D := (sub_pos.mpr hr').trans_le (poleDistance_ge hr _ _)
  have hV : 0 < V := by
    have hh := cayley_dist_ge x hz
    rw [norm_pole_sub_circle] at hh
    exact (half_pos hD).trans_le hh
  have hW : 1 ≤ W := norm_I_add_real_ge x
  have hprod : V*S = W*D := by
    dsimp only [V, S, W, D, z]
    rw [← norm_pole_sub_circle]
    exact cayley_dist_pole x hS₀
  have hVpow : V^(k+2) * S^(k+2) = (W*D)^(k+2) := by rw [← mul_pow, hprod]
  have hs₂ : S ≤ 2 := (norm_add_le 1 z).trans (by rw [norm_one, hz₀]; linarith)
  have hym : |(cayley z).im| = (1-r^2) / S^2 := by
    rw [abs_of_pos (cayley_im_pos hz), cayley_im, hz₀]
  have hrew : (k+1 : ℝ) * ((1-r^2) / S^2) / V^(k+2) =
      (k+1 : ℝ)*(1-r^2)*S^k / (W*D)^(k+2) := by
    rw [← hVpow, pow_add S k 2]
    field_simp [hS.ne', hV.ne']
  have hN : (k+1 : ℝ)*(1-r^2)*S^k ≤ (2*(k+1 : ℝ)*2^k)*(1-r) := by
    have he : 1-r^2 ≤ 2*(1-r) := by nlinarith
    have he₀ : 0 ≤ 1-r^2 := by nlinarith
    calc
      _ ≤ (k+1 : ℝ)*(2*(1-r))*2^k := by gcongr
      _ = _ := by ring
  have hWD : D^(k+2) ≤ (W*D)^(k+2) := pow_le_pow_left₀ hD.le (le_mul_of_one_le_left hD.le hW) _
  change |(kernel (k+1) x (cayley z)).re| ≤ _
  calc
    _ ≤ (k+1 : ℝ)*|(cayley z).im| / V^(k+2) := abs_re_kernel_le k x (norm_pos_iff.mp hV)
    _ = _ / (W*D)^(k+2) := by rw [hym, hrew]
    _ ≤ ((2*(k+1 : ℝ)*2^k)*(1-r)) / D^(k+2) := by
      exact (div_le_div_of_nonneg_right hN (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hD _) hWD)

lemma abs_sample_kernel_sub (m k : ℕ) {r h : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hh : 0 ≤ h) (hh' : h ≤ (1-r)/4) (x θ : ℝ) :
    ‖sample m h (fun y => kernel (k+1) y (cayley (circle r θ))) x -
        kernel (k+1) x (cayley (circle r θ))‖ ≤
      ((k+1 : ℝ)*4^(k+2))*h / poleDistance r (2*Real.arctan x) θ ^ (k+2) := by
  let w := cayley (circle r θ)
  let D := poleDistance r (2*Real.arctan x) θ
  have hD : 0 < D := (sub_pos.mpr hr').trans_le (poleDistance_ge hr _ _)
  have hz : ‖circle r θ‖ < 1 := by rwa [norm_circle, abs_of_nonneg hr]
  have hlow : D/2 ≤ ‖w - (x : ℂ)‖ := by
    simpa only [norm_pole_sub_circle] using cayley_dist_ge x hz
  have hnear (y : ℝ) (hy : y ∈ Icc x (x+h)) : D/4 ≤ ‖w - (y : ℂ)‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub w (y : ℂ) (x : ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hy.1)] at htri
    linarith [hy.2, poleDistance_ge hr (2*Real.arctan x) θ]
  calc
    _ ≤ ((k+1 : ℝ)/(D/4)^(k+2))*h := by
      apply norm_sample_sub_le m hh (by positivity)
      intro u hu v hv
      have hk := kernel_diff k (D/4) (by positivity) (hnear u hu) (hnear v hv)
      rw [show w - (u : ℂ) - (w - (v : ℂ)) = ((v-u : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm v u] at hk
      convert hk using 1
      ring
    _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring

lemma pIntegral_poleDistance_bound (p : ℝ) (hp : 0 ≤ p) (k : ℕ) (hq : 1 < (k+2 : ℝ)*p)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (φ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ θ, |g θ| ≤ M / poleDistance r φ θ ^ (k+2)) :
    pIntegral p g ≤ M^p * (((1+Real.pi)^((k+2 : ℝ)*p)) * (2/((k+2 : ℝ)*p-1))) *
      (1-r)^(1-(k+2 : ℝ)*p) := by
  let q := (k+2 : ℝ)*p
  have hd (θ : ℝ) : 0 < poleDistance r φ θ := (sub_pos.mpr hr').trans_le (poleDistance_ge hr _ _)
  have hD : Continuous (fun θ => poleDistance r φ θ ^ (-q)) := by
    apply Continuous.rpow_const
    · unfold poleDistance circle
      fun_prop
    · intro θ
      exact Or.inl (hd θ).ne'
  have hpt (θ : ℝ) : |g θ|^p ≤ M^p * poleDistance r φ θ^(-q) := by
    have h₁ := Real.rpow_le_rpow (abs_nonneg _) (h θ) hp
    rw [Real.div_rpow hM (pow_nonneg (hd θ).le _), ← Real.rpow_natCast_mul (hd θ).le] at h₁
    rw [Real.rpow_neg (hd θ).le, ← div_eq_mul_inv]
    push_cast at h₁
    exact h₁
  unfold pIntegral
  calc
    _ ≤ ∫ θ in (0 : ℝ)..(2*Real.pi), M^p * poleDistance r φ θ^(-q) :=
      intervalIntegral.integral_mono_on (by positivity)
        ((continuous_abs_rpow hp hg).intervalIntegrable _ _)
        ((continuous_const.mul hD).intervalIntegrable _ _) (fun θ _ => hpt θ)
    _ = M^p * (∫ θ in (0 : ℝ)..(2*Real.pi), poleDistance r φ θ^(-q)) := by rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (circle_inverse_integral q hq hr hr' φ) (Real.rpow_nonneg hM _)

lemma approx_continuous (m : ℕ) (a : ℝ) (n : ℕ) (h : ℝ) (G : ℝ → ℝ → ℂ) (x : ℝ)
    (hG : ∀ x, Continuous (G x)) : Continuous (fun θ => approx m a n h (fun y => G y θ) x) := by
  induction n generalizing h x with
  | zero => exact hG x
  | succ n ih =>
    change Continuous (fun θ => ∑ j : Digit m, weight j * approx m a n (h*a)
      (fun y => G y θ) (x+h*digit j))
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (ih _ _))

lemma approx_pIntegral (m : ℕ) {a p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hp : 0 < p) (hp' : p ≤ 1)
    (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (G : ℝ → ℝ → ℂ) (x C : ℝ)
    (hG : ∀ x, Continuous (G x)) (hB : ∀ y ∈ Icc x (x+2*h), pIntegral p (fun θ => (G y θ).re) ≤ C) :
    pIntegral p (fun θ => (approx m a n h (fun y => G y θ) x).re) ≤ (width m : ℝ)^n*C := by
  induction n generalizing h x with
  | zero => simpa [approx] using hB x ⟨le_rfl, by linarith⟩
  | succ n ih =>
    simp only [approx, sample, Complex.re_sum]
    change pIntegral p (fun θ => ∑ j : Digit m, (weight j *
      approx m a n (h*a) (fun y => G y θ) (x+h*digit j)).re) ≤ _
    calc
      _ ≤ ∑ j : Digit m, pIntegral p (fun θ => (weight j *
          approx m a n (h*a) (fun y => G y θ) (x+h*digit j)).re) := by
        apply pIntegral_sum_le hp hp'
        intro j _
        exact Complex.continuous_re.comp (continuous_const.mul (approx_continuous m a n _ G _ hG))
      _ ≤ ∑ _j : Digit m, (width m : ℝ)^n*C := by
        apply Finset.sum_le_sum
        intro j _
        rw [pIntegral_congr_abs p (fun θ => abs_re_weight j _)]
        apply ih (mul_nonneg hh ha)
        intro y hy
        have hj := digit_mem j
        apply hB
        constructor
        · linarith [hy.1, mul_nonneg hh hj.1]
        · linarith [hy.2, mul_le_mul_of_nonneg_left hj.2 hh, mul_le_mul_of_nonneg_left ha' hh]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_digit, nsmul_eq_mul, pow_succ]; ring

lemma continuous_cayley_kernel (k : ℕ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Continuous (fun θ => kernel (k+1) x (cayley (circle r θ))) := by
  have hnorm (θ : ℝ) : ‖circle r θ‖ < 1 := by rwa [norm_circle, abs_of_nonneg hr]
  apply ContinuousOn.comp_continuous (approx_kernel_differentiable 0 0 (k+1) 0 0 x le_rfl).continuousOn
  · unfold cayley
    apply Continuous.div
    · unfold circle
      fun_prop
    · unfold circle
      fun_prop
    · intro θ
      exact one_add_ne_zero_of_norm_lt_one (hnorm θ)
  · intro θ
    exact cayley_im_pos (hnorm θ)

end OMA.Mo450700

-- Uniform boundedness of the real-part mean.

open Complex Filter Set MeasureTheory
open scoped Topology BigOperators

namespace OMA.Mo450700

noncomputable def circleFactor (q : ℝ) : ℝ := (1+Real.pi)^q * (2/(q-1))
noncomputable def coarseFactor (p : ℝ) (k : ℕ) : ℝ :=
  (2*(k+1 : ℝ)*2^k)^p * circleFactor ((k+2 : ℝ)*p)
noncomputable def fineFactor (p : ℝ) (k : ℕ) : ℝ :=
  ((k+1 : ℝ)*4^(k+2))^p * circleFactor ((k+2 : ℝ)*p)

lemma coarseFactor_nonneg (p : ℝ) (k : ℕ) (hq : 1 < (k+2 : ℝ)*p) : 0 ≤ coarseFactor p k := by
  unfold coarseFactor circleFactor
  positivity

lemma fineFactor_nonneg (p : ℝ) (k : ℕ) (hq : 1 < (k+2 : ℝ)*p) : 0 ≤ fineFactor p k := by
  unfold fineFactor circleFactor
  positivity

lemma kernel_pIntegral {p : ℝ} (hp : 0 ≤ p) (k : ℕ) (hq : 1 < (k+2 : ℝ)*p)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    pIntegral p (fun θ => (kernel (k+1) x (cayley (circle r θ))).re) ≤
      coarseFactor p k * (1-r)^(1-(k+1 : ℝ)*p) := by
  have ht := sub_pos.mpr hr'
  refine (pIntegral_poleDistance_bound p hp k hq hr hr' _ (by positivity)
    (Complex.continuous_re.comp (continuous_cayley_kernel k x hr hr'))
    (abs_re_cayley_kernel k x hr hr')).trans_eq ?_
  unfold coarseFactor circleFactor
  rw [Real.mul_rpow (by positivity) ht.le, mul_right_comm _ ((1-r)^p), mul_assoc,
    ← Real.rpow_add ht]
  congr 1
  ring

lemma sample_pIntegral (m k : ℕ) {p r h : ℝ} (hp : 0 ≤ p) (hq : 1 < (k+2 : ℝ)*p)
    (hr : 0 ≤ r) (hr' : r < 1) (hh : 0 ≤ h) (hh' : h ≤ (1-r)/4) (x : ℝ) :
    pIntegral p (fun θ => (sample m h (fun y => kernel (k+1) y (cayley (circle r θ))) x -
      kernel (k+1) x (cayley (circle r θ))).re) ≤
      fineFactor p k * h^p * (1-r)^(1-(k+2 : ℝ)*p) := by
  have hG (x : ℝ) := continuous_cayley_kernel k x hr hr'
  have hS : Continuous (fun θ => sample m h (fun y => kernel (k+1) y (cayley (circle r θ))) x) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (hG _))
  refine (pIntegral_poleDistance_bound p hp k hq hr hr' _ (by positivity)
      (Complex.continuous_re.comp (hS.sub (hG x)))
      (fun θ => (abs_re_le_norm _).trans (abs_sample_kernel_sub m k hr hr' hh hh' x θ))).trans_eq ?_
  unfold fineFactor circleFactor
  rw [Real.mul_rpow (by positivity) hh]
  ring

lemma poly_pIntegral_coarse (m k n : ℕ) {a p r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 1 < (k+2 : ℝ)*p) (hr : 0 ≤ r) (hr' : r < 1) :
    pIntegral p (fun θ => (poly m a (k+1) n (cayley (circle r θ))).re) ≤
      (width m : ℝ)^n * (coarseFactor p k * (1-r)^(1-(k+1 : ℝ)*p)) :=
  approx_pIntegral m ha ha' hp hp' n zero_le_one _ 0 _ (fun x => continuous_cayley_kernel k x hr hr')
    (fun x _ => kernel_pIntegral hp.le k hq hr hr' x)

lemma poly_pIntegral_fine (m k n : ℕ) {a p r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 1 < (k+2 : ℝ)*p) (hr : 0 ≤ r) (hr' : r < 1)
    (hn : a^n ≤ (1-r)/4) :
    pIntegral p (fun θ => (poly m a (k+1) (n+1) (cayley (circle r θ)) -
      poly m a (k+1) n (cayley (circle r θ))).re) ≤
      fineFactor p k * (((width m : ℝ)*a^p)^n) * (1-r)^(1-(k+2 : ℝ)*p) := by
  simp only [poly, approx_diff, one_mul]
  have hG (x : ℝ) := continuous_cayley_kernel k x hr hr'
  have hS (x : ℝ) : Continuous (fun θ =>
      sample m (a^n) (fun y => kernel (k+1) y (cayley (circle r θ))) x -
        kernel (k+1) x (cayley (circle r θ))) := by
    apply Continuous.sub _ (hG x)
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (hG _))
  refine (approx_pIntegral m ha ha' hp hp' n zero_le_one _ 0 _ hS
    (fun x _ => sample_pIntegral m k hp.le hq hr hr' (pow_nonneg ha _) hn x)).trans_eq ?_
  rw [rpow_of_pow a ha, mul_pow]
  ring

lemma sum_geometric_le {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, b^j ≤ (1-b)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hb hb']
  exact (summable_geometric_of_lt_one hb hb').sum_le_tsum _ (fun j _ => pow_nonneg hb j)

lemma poly_norm_uniform (m k : ℕ) {a d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hN : (width m : ℝ)*a < 1) (hd : 0 < d) {w : ℂ}
    (hw : ∀ x ∈ Icc (0 : ℝ) 3, d ≤ ‖w - x‖) (n : ℕ) :
    ‖poly m a (k+1) n w‖ ≤ (d⁻¹)^(k+1) + ((k+1 : ℝ)/d^(k+2))*(1-(width m : ℝ)*a)⁻¹ := by
  have hdecomp : poly m a (k+1) n w = kernel (k+1) 0 w +
      ∑ j ∈ Finset.range n, (poly m a (k+1) (j+1) w - poly m a (k+1) j w) := by
    rw [Finset.sum_range_sub (fun j => poly m a (k+1) j w), poly_zero]
    ring
  rw [hdecomp]
  calc
    _ ≤ ‖kernel (k+1) 0 w‖ + ‖∑ j ∈ Finset.range n,
        (poly m a (k+1) (j+1) w - poly m a (k+1) j w)‖ := norm_add_le _ _
    _ ≤ (d⁻¹)^(k+1) + ∑ j ∈ Finset.range n, ((k+1 : ℝ)/d^(k+2))*((width m : ℝ)*a)^j := by
      apply add_le_add
      · rw [kernel_norm]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hd (hw 0 (by norm_num))) _
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => poly_diff_le m ha ha' k j hd hw))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (sum_geometric_le (mul_nonneg (width_real_pos m).le ha) hN n) (by positivity)) _

lemma poly_trace_continuous (m k n : ℕ) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Continuous (fun θ => (poly m a (k+1) n (cayley (circle r θ))).re) :=
  Complex.continuous_re.comp (approx_continuous m a n 1 _ 0 (fun x => continuous_cayley_kernel k x hr hr'))

lemma witness_real_bound (m k : ℕ) {a p : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hN : (width m : ℝ)*a < 1)
    (hp : 0 < p) (hp' : p ≤ 1) (he : (k+1 : ℝ)*p ≤ 1) (hq : 1 < (k+2 : ℝ)*p)
    (hm : (width m : ℝ)*a^(1-(k+1 : ℝ)*p) = 1) :
    ∃ C : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
      pIntegral p (fun θ => (analyticWitness m k a (circle r θ)).re) ≤ C := by
  let N : ℝ := width m
  let e := 1-(k+1 : ℝ)*p
  let γ := (k+2 : ℝ)*p-1
  let b := N*a^p
  let B₀ := coarseFactor p k
  let B₁ := fineFactor p k
  have hB₀ : 0 ≤ B₀ := coarseFactor_nonneg p k hq
  have hB₁ : 0 ≤ B₁ := fineFactor_nonneg p k hq
  have he₀ : 0 ≤ e := sub_nonneg.mpr he
  have hγ : 0 < γ := sub_pos.mpr hq
  have ha1 : a < 1 := ha'.trans_lt (by norm_num)
  have hbeq : b = a^γ := by
    have heq : a^p = a^e * a^γ := by rw [← Real.rpow_add ha]; congr 1; dsimp [e, γ]; ring
    unfold b
    rw [heq, ← mul_assoc, show N*a^e = 1 from hm, one_mul]
  have hb : 0 ≤ b := by rw [hbeq]; positivity
  have hb' : b < 1 := by rw [hbeq]; exact Real.rpow_lt_one ha.le ha1 hγ
  refine ⟨B₀*(4/a)^e + B₁/(1-b), ?_⟩
  intro r hr
  let t := 1-r
  have ht : 0 < t := sub_pos.mpr hr.2
  have ht1 : t ≤ 1 := by dsimp [t]; linarith [hr.1]
  obtain ⟨n, hn, hn'⟩ := near_scale a (t/4) ha ha1 (by positivity) (by linarith)
  have Hcoarse : N^n * (B₀*t^e) ≤ B₀*(4/a)^e := by
    have hmul : N^n*(a^n)^e = 1 := by rw [rpow_of_pow a ha.le, ← mul_pow, show N*a^e = 1 from hm, one_pow]
    have hR : t/a^n ≤ 4/a := by
      apply (div_le_div_iff₀ (by positivity) ha).2
      linarith
    have heq : N^n*(B₀*t^e) = B₀*(t/a^n)^e := by
      rw [Real.div_rpow ht.le (by positivity)]
      field_simp [show (a^n)^e ≠ 0 by positivity]
      calc
        _ = (N^n*(a^n)^e)*B₀ := by ring
        _ = _ := by rw [hmul, one_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR he₀) hB₀
  have Hfine : b^n*t^(-γ) ≤ 1 := by
    rw [hbeq, ← rpow_of_pow a ha.le, Real.rpow_neg ht.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) ht.le]
    exact Real.rpow_le_one (by positivity) ((div_le_one ht).mpr (by linarith)) hγ.le
  let G (j : ℕ) (θ : ℝ) := poly m a (k+1) j (cayley (circle r θ))
  let P (j : ℕ) := pIntegral p (fun θ => (G j θ).re)
  have hcoarse : P n ≤ N^n*(B₀*t^e) := poly_pIntegral_coarse m k n ha.le ha' hp hp' hq hr.1 hr.2
  have hcont (j : ℕ) : Continuous (fun θ => (G j θ).re) := poly_trace_continuous m k j a hr.1 hr.2
  have hstep (l : ℕ) : P (n+l+1) ≤ P (n+l) + B₁ * b^(n+l) * t^(-γ) := by
    have hnl : a^(n+l) ≤ t/4 := (pow_le_pow_of_le_one ha.le ha1.le (by omega : n ≤ n+l)).trans hn
    have hfi := poly_pIntegral_fine m k (n+l) ha.le ha' hp hp' hq hr.1 hr.2 hnl
    have hsub : Continuous (fun θ => ((G (n+l+1) θ) - G (n+l) θ).re) := by
      simpa only [Complex.sub_re, Pi.sub_def] using (hcont (n+l+1)).sub (hcont (n+l))
    have heq : (fun θ => (G (n+l+1) θ).re) =
        fun θ => (G (n+l) θ).re + ((G (n+l+1) θ) - G (n+l) θ).re := by
      funext θ
      simp [Complex.sub_re]
    have hadd := pIntegral_add_le hp.le hp' (hcont (n+l)) hsub
    rw [← heq] at hadd
    have hg : 1-(k+2 : ℝ)*p = -γ := by dsimp [γ]; ring
    rw [hg] at hfi
    exact hadd.trans (add_le_add_right hfi _)
  have hL (l : ℕ) : P (n+l) ≤ N^n*(B₀*t^e) +
      B₁*(b^n*t^(-γ))*(∑ j ∈ Finset.range l, b^j) := by
    induction l with
    | zero => simpa using hcoarse
    | succ l ih =>
      calc
        _ ≤ P (n+l) + B₁*b^(n+l)*t^(-γ) := hstep l
        _ ≤ _ := by
          refine (add_le_add_left ih _).trans_eq ?_
          rw [Finset.sum_range_succ, pow_add]
          ring
  have hpbound : ∀ᶠ j : ℕ in atTop, P j ≤ B₀*(4/a)^e + B₁/(1-b) := by
    filter_upwards [eventually_ge_atTop n] with j hj
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine (hL l).trans (add_le_add Hcoarse ?_)
    rw [div_eq_mul_inv]
    have hs := sum_geometric_le hb hb' l
    have hs₀ : 0 ≤ ∑ j ∈ Finset.range l, b^j := Finset.sum_nonneg (fun j _ => pow_nonneg hb _)
    calc
      _ ≤ B₁*1*(∑ j ∈ Finset.range l, b^j) := by gcongr
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hs hB₁
  have hw (θ : ℝ) : ‖circle r θ‖ < 1 := by rw [norm_circle, abs_of_nonneg hr.1]; exact hr.2
  have htend (θ : ℝ) : Tendsto (fun j => (G j θ).re) atTop
      (𝓝 (analyticWitness m k a (circle r θ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_poly_cluster m ha.le ha' hN k (cayley_im_pos (hw θ)))
  let d := t/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdom (j : ℕ) (θ : ℝ) : |(G j θ).re| ≤
      (d⁻¹)^(k+1) + ((k+1 : ℝ)/d^(k+2))*(1-N*a)⁻¹ := by
    apply (abs_re_le_norm _).trans
    apply poly_norm_uniform m k ha.le ha' hN hd _ j
    intro x _
    have h₁ := cayley_dist_ge x (hw θ)
    have h₂ := pole_left_distance x (circle r θ)
    rw [norm_circle, abs_of_nonneg hr.1] at h₂
    exact (div_le_div_of_nonneg_right h₂ (by norm_num)).trans h₁
  exact pIntegral_limit_le hp.le hcont _ hdom htend hpbound

end OMA.Mo450700

-- Normalization and assembly.

open Complex Filter Set Asymptotics
open scoped Topology

namespace OMA.Mo450700

lemma exists_base (k : ℕ) : ∃ A B : ℝ, 8 ≤ A ∧ 0 < B ∧
    2*B + 3*(k+1 : ℝ)/(A/2)^(k+2) ≤ ((2*A)⁻¹)^(k+1) := by
  let L := 3*(k+1 : ℝ)*2^(k+2)*2^(k+1)
  have hL : 0 < L := by dsimp [L]; positivity
  let A := 8+2*L
  have hA : 8 ≤ A := by dsimp [A]; linarith
  have hA₀ : 0 < A := by linarith
  let H := ((2*A)⁻¹)^(k+1)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨A, H/4, hA, by positivity, ?_⟩
  change 2*(H/4) + 3*(k+1 : ℝ)/(A/2)^(k+2) ≤ H
  have hterm : 3*(k+1 : ℝ)/(A/2)^(k+2) = H*(L/A) := by
    dsimp only [H, L]
    rw [div_pow, div_div_eq_mul_div, inv_pow (2*A), mul_pow (2 : ℝ) A,
      show A^(k+2) = A^(k+1)*A by rw [pow_succ A (k+1)]]
    field_simp [hA₀.ne']
  have hfrac : L/A ≤ 1/2 := (div_le_iff₀ hA₀).2 (by dsimp [A]; linarith)
  rw [hterm]
  linarith [mul_le_mul_of_nonneg_left hfrac hH.le]

lemma exists_witness_scales (p : ℝ) (k : ℕ) (hk : (k+1 : ℝ)*p ≤ 1)
    (hk' : 1 < (k+2 : ℝ)*p) {A B : ℝ} (hA : 8 ≤ A) (hB : 0 < B) :
    ∃ (m : ℕ) (a : ℝ), 0 < a ∧ a ≤ 1/4 ∧ (width m : ℝ)*a ≤ 1/2 ∧
      a*(2*A+1) ≤ (2*(width m : ℝ))⁻¹ ∧ 6 ≤ (2*(width m : ℝ)*a)⁻¹ ∧
      (otherBound m k+B)*a^(k+1) ≤ B ∧ (width m : ℝ)*a^(1-(k+1 : ℝ)*p) = 1 := by
  let u := min (1/12 : ℝ) (1/(2*(2*A+1)))
  have hA₀ : 0 < A := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  let D := farConst k * 2^(k+1)
  have hD : 0 < D := by dsimp [D, farConst]; positivity
  let v := B/(2*D)
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨m, a, ha, hNa, hNpow, hcrit⟩ := exists_scales p k hk hk' hu hv
  let N : ℝ := width m
  have hN : 0 < N := width_real_pos m
  have hA12 : N*a < 1/12 := hNa.trans_le (min_le_left _ _)
  have hNa₁ : a ≤ N*a := le_mul_of_one_le_left ha.le (width_real_one_le m)
  have ha4 : a ≤ 1/4 := by linarith
  refine ⟨m, a, ha, ha4, by linarith, ?_, ?_, ?_, hcrit⟩
  · rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*N)).2
    have hc : N*a < 1/(2*(2*A+1)) := hNa.trans_le (min_le_right _ _)
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2*(2*A+1))).1 hc
    nlinarith
  · rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*N*a)).2
    nlinarith
  · have hs : D*(N^(k+2)*a^(k+1)) ≤ B/2 := by
      change N^(k+2)*a^(k+1) < B/(2*D) at hNpow
      have hh := (lt_div_iff₀ (by positivity : 0 < 2*D)).1 hNpow
      nlinarith
    have ha1 : a ≤ 1 := ha4.trans (by norm_num)
    have hpow : a^(k+1) ≤ 1/2 := (pow_le_of_le_one ha.le ha1 (Nat.succ_pos k).ne').trans (ha4.trans (by norm_num))
    have hs' : B*a^(k+1) ≤ B/2 := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hpow hB.le
    have he : (otherBound m k+B)*a^(k+1) = D*(N^(k+2)*a^(k+1)) + B*a^(k+1) := by
      change (N*(farConst k*(2*N)^(k+1))+B)*a^(k+1) = _
      rw [mul_pow, pow_succ N (k+1)]
      dsimp [D]
      ring
    rw [he]
    linarith

lemma approach_tendsto {a A : ℝ} (ha : 0 < a) (ha' : a < 1) (hA : 0 ≤ A) :
    Tendsto (approach a A) atTop (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall (fun n => (approach_mem ha ha'.le hA n).2)⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').const_mul (((1+2*A)^2)⁻¹)
  change Tendsto (fun n => 1 - ((1+2*A)^2)⁻¹*a^n) atTop (𝓝 1)
  simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h

lemma approach_log_bound {a A : ℝ} (ha : 0 < a) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |Real.log (1/(1-approach a A n))| ≤ C * (n : ℝ) := by
  let M := (1+2*A)^2
  have hM : 0 < M := by dsimp [M]; positivity
  let C := |Real.log M| + |Real.log a| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he : 1/(1-approach a A n) = M * (a^n)⁻¹ := by
    unfold approach
    rw [sub_sub_cancel, one_div, mul_inv_rev, inv_inv, mul_comm]
  rw [he, Real.log_mul hM.ne' (by positivity), Real.log_inv, Real.log_pow a n]
  calc
    _ ≤ |Real.log M| + |(n : ℝ)*Real.log a| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (Real.log M) (-((n:ℝ)*Real.log a))
    _ ≤ C*(n : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      dsimp [C]
      nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) (abs_nonneg (Real.log M))]

lemma normalized_profile {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Ico (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    (hg : ∀ n : ℕ, c*((n : ℝ)+1) ≤ pIntegral p (fun θ => (F (circle (r n) θ)).im)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, d*(n : ℝ) ≤
      OMA.S_mo_450700.meanPow p (r n) (fun z => (F z - (F 0).im * I).im) := by
  let b := (F 0).im
  let N := (2*Real.pi)*|b|^p
  let T := 1/(2*Real.pi)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T*(c/2), by positivity, ?_⟩
  have hco : ∀ᶠ n : ℕ in atTop, N/(c/2) ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hco] with n hn
  have hNB : N ≤ c/2*(n : ℝ) := by
    have h := (div_le_iff₀ (half_pos hc)).mp hn
    linarith only [h]
  let g : ℝ → ℝ := fun θ => (F (circle (r n) θ)).im
  have hgm : Continuous g := Complex.continuous_im.comp (continuous_trace F hF.continuousOn
    (by rw [abs_of_nonneg (hr n).1]; exact (hr n).2))
  have hs := pIntegral_add_le hp.le hp1 (hgm.sub (continuous_const (y := b))) (continuous_const (y := b))
  have hrew : (fun θ => g θ - b + b) = g := by funext θ; ring
  change pIntegral p (fun θ => g θ-b+b) ≤ pIntegral p (fun θ => g θ-b) + pIntegral p (fun _ => b) at hs
  rw [hrew, pIntegral_const] at hs
  have hL := (hg n).trans hs
  have hB : (c/2)*(n : ℝ) ≤ pIntegral p (fun θ => g θ-b) := by
    change c*((n : ℝ)+1) ≤ pIntegral p (fun θ => g θ - b) + N at hL
    linarith
  have hM : ∀ z : ℂ, (F z - (F 0).im*I).im = (F z).im - b := by
    intro z
    simp [b, Complex.sub_im, Complex.mul_im]
  simp_rw [hM, OMA.S_mo_450700.meanPow]
  change T*(c/2)*(n : ℝ) ≤ T * pIntegral p (fun θ => g θ-b)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hB hT.le

end OMA.Mo450700

open OMA.Mo450700

theorem OMA.solution : type_of% @OMA.S_mo_450700.main := by
  intro p hp hp1
  obtain ⟨k, hk, hk'⟩ := exists_order p hp hp1
  obtain ⟨A, B, hA, hB, hb⟩ := exists_base k
  obtain ⟨m, a, ha, ha', hNa, hsmall, hfar, herror, hmass⟩ := exists_witness_scales p k hk hk' hA hB
  let f := analyticWitness m k a
  have ha1 : a < 1 := ha'.trans_lt (by norm_num)
  have ha2 : a ≤ 1/2 := ha'.trans (by norm_num)
  have hNa1 : (width m : ℝ)*a < 1 := hNa.trans_lt (by norm_num)
  have hA0 : 0 ≤ A := by linarith
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := witness_differentiable m k ha.le ha2 hNa1
  have hApos : 0 < A := by linarith
  have hC : 0 < 2/(1+(2*A)^2)*(A*B^p) := by positivity
  obtain ⟨d, hd, hlo⟩ := normalized_profile hp hp1 hf (approach_mem ha ha1.le hA0) hC
    (witness_growth m k hp ha ha' hNa hA hB hb hsmall hfar herror hmass)
  obtain ⟨C, hC', hhi⟩ := approach_log_bound ha hA0
  obtain ⟨U, hU⟩ := witness_real_bound m k ha ha2 hNa1 hp hp1 hk hk' hmass
  refine ⟨fun z => f z - (f 0).im*I, hf.sub (differentiableOn_const _), ?_, ?_, ?_⟩
  · simp [Complex.sub_im, Complex.mul_im]
  · refine ⟨(1/(2*Real.pi))*U, ?_⟩
    rintro _ ⟨r, rfl⟩
    have he (z : ℂ) : (f z - (f 0).im*I).re = (f z).re := by simp [Complex.sub_re, Complex.mul_re]
    simp_rw [he, OMA.S_mo_450700.meanPow]
    exact mul_le_mul_of_nonneg_left (hU r r.property) (by positivity)
  · exact notLittleO_of_profile hd hC' (approach_tendsto ha ha1 hA0) hlo hhi
