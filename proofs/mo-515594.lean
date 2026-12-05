import OMAStatements.S_mo_515594

namespace OMA.S_mo_515594.Proof

open scoped BigOperators
open Real Filter Matrix

private noncomputable def f345 (r : ℝ) : ℝ :=
  (40 : ℝ) ^ r - 2 * (30 : ℝ) ^ r + (18 : ℝ) ^ r + (15 : ℝ) ^ r - (12 : ℝ) ^ r

private lemma minor_345_eq (r : ℝ) : minor ![3, 4, 5] ![0, 1, 2] r = f345 r := by
  unfold minor f345
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num [Nat.choose]
  have h40 : (4 : ℝ) ^ r * (10 : ℝ) ^ r = (40 : ℝ) ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h30a : (6 : ℝ) ^ r * (5 : ℝ) ^ r = (30 : ℝ) ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h30b : (3 : ℝ) ^ r * (10 : ℝ) ^ r = (30 : ℝ) ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h18 : (3 : ℝ) ^ r * (6 : ℝ) ^ r = (18 : ℝ) ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h15 : (3 : ℝ) ^ r * (5 : ℝ) ^ r = (15 : ℝ) ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h12 : (3 : ℝ) ^ r * (4 : ℝ) ^ r = (12 : ℝ) ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma rpow_inv_eight_lt {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (h : a < q ^ (8 : ℕ)) :
    a ^ (1 / 8 : ℝ) < q := by
  have h1 : (a ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  by_contra hle
  push Not at hle
  have h2 : q ^ (8 : ℕ) ≤ (a ^ (1 / 8 : ℝ)) ^ (8 : ℕ) :=
    pow_le_pow_left₀ hq hle 8
  linarith

private lemma lt_rpow_inv_eight {a q : ℝ} (ha : 0 ≤ a) (h : q ^ (8 : ℕ) < a) :
    q < a ^ (1 / 8 : ℝ) := by
  have h1 : (a ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  by_contra hle
  push Not at hle
  have h2 : (a ^ (1 / 8 : ℝ)) ^ (8 : ℕ) ≤ q ^ (8 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg ha _) hle 8
  linarith

private lemma f345_inv_eight_neg : f345 (1 / 8 : ℝ) < 0 := by
  unfold f345
  have h40 : (40 : ℝ) ^ (1 / 8 : ℝ) < 1321 / 833 :=
    rpow_inv_eight_lt (by norm_num) (by norm_num) (by norm_num)
  have h30 : (667 / 436 : ℝ) < (30 : ℝ) ^ (1 / 8 : ℝ) :=
    lt_rpow_inv_eight (by norm_num) (by norm_num)
  have h18 : (18 : ℝ) ^ (1 / 8 : ℝ) < 1362 / 949 :=
    rpow_inv_eight_lt (by norm_num) (by norm_num) (by norm_num)
  have h15 : (15 : ℝ) ^ (1 / 8 : ℝ) < 787 / 561 :=
    rpow_inv_eight_lt (by norm_num) (by norm_num) (by norm_num)
  have h12 : (397 / 291 : ℝ) < (12 : ℝ) ^ (1 / 8 : ℝ) :=
    lt_rpow_inv_eight (by norm_num) (by norm_num)
  linarith

private lemma continuous_const_rpow_of_pos {c : ℝ} (hc : 0 < c) :
    Continuous (fun r : ℝ => c ^ r) := by
  have h : (fun r : ℝ => c ^ r) = fun r : ℝ => Real.exp (Real.log c * r) := by
    funext r; exact Real.rpow_def_of_pos hc r
  rw [h]
  fun_prop

private lemma part2 :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ minor ![3, 4, 5] ![0, 1, 2] r < 0 ∧
      ∃ s ∈ Set.Ioo r 1, minor ![3, 4, 5] ![0, 1, 2] s = 0 := by
  refine ⟨1 / 8, by norm_num, by norm_num, ?_, ?_⟩
  · rw [minor_345_eq]
    exact f345_inv_eight_neg
  · have hcont : Continuous f345 := by
      unfold f345
      exact ((((continuous_const_rpow_of_pos (by norm_num)).sub
        ((continuous_const_rpow_of_pos (by norm_num)).const_mul 2)).add
        (continuous_const_rpow_of_pos (by norm_num))).add
        (continuous_const_rpow_of_pos (by norm_num))).sub
        (continuous_const_rpow_of_pos (by norm_num))
    have hf1 : f345 1 = 1 := by
      unfold f345; norm_num
    have h0mem : (0 : ℝ) ∈ Set.Ioo (f345 (1 / 8 : ℝ)) (f345 1) := by
      refine ⟨f345_inv_eight_neg, ?_⟩
      linarith
    have hivt := intermediate_value_Ioo (by norm_num : (1 / 8 : ℝ) ≤ 1)
      hcont.continuousOn h0mem
    rcases hivt with ⟨s, hs, hfs⟩
    exact ⟨s, hs, by rw [minor_345_eq, hfs]⟩

private lemma part1 :
    ¬ ∀ (k : ℕ) (a b : Fin k → ℕ), StrictMono a → StrictMono b →
      (∀ i j, b j < a i) → ∀ r : ℝ, 0 < r → 0 < minor a b r := by
  intro hall
  rcases part2 with ⟨r, hr0, _, hneg, _⟩
  have hpos := hall 3 ![3, 4, 5] ![0, 1, 2]
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    r hr0
  linarith

private lemma choose_mul_factorial_eq_prod {n k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ n) :
    (n.choose k₂ : ℝ) * (k₂.factorial : ℝ) =
      (n.choose k₁ : ℝ) * (k₁.factorial : ℝ) * ∏ c ∈ Finset.Ico k₁ k₂, ((n : ℝ) - (c : ℝ)) := by
  induction k₂ with
  | zero =>
    have hk : k₁ = 0 := by omega
    subst hk
    simp
  | succ k ih =>
    by_cases h : k₁ = k + 1
    · subst h; simp
    · have hk1 : k₁ ≤ k := by omega
      have hkn : k ≤ n := by omega
      have hstep_nat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial h2n
        have h2 := Nat.choose_mul_factorial_mul_factorial hkn
        have h3 : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
        rw [Nat.factorial_succ] at h1
        rw [h3] at h2
        have hpos : 0 < k.factorial * (n - (k + 1)).factorial := by positivity
        nlinarith
      have hstep_fac : (n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) =
          (n.choose k : ℝ) * (k.factorial : ℝ) * ((n : ℝ) - (k : ℝ)) := by
        have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
            ((n.choose k * (n - k) : ℕ) : ℝ) := by exact_mod_cast hstep_nat
        push_cast [Nat.cast_sub hkn] at hcast
        rw [Nat.factorial_succ]
        push_cast
        linear_combination (k.factorial : ℝ) * hcast
      rw [hstep_fac, ih hk1 hkn, Nat.Ico_succ_right_eq_insert_Ico hk1,
        Finset.prod_insert (by simp)]
      ring

private lemma part3 :
    ∀ a b : Fin 3 → ℕ, StrictMono a → StrictMono b → (∀ i j, b j < a i) →
      ∀ r : ℝ, 1 ≤ r → 0 < minor a b r := by
  intro a b ha hb hlt r hr
  have hb01 : b 0 < b 1 := hb (by decide : (0 : Fin 3) < 1)
  have hb12 : b 1 < b 2 := hb (by decide : (1 : Fin 3) < 2)
  have hba0 : b 2 < a 0 := hlt 0 2
  have ha01 : a 0 < a 1 := ha (by decide : (0 : Fin 3) < 1)
  have ha12 : a 1 < a 2 := ha (by decide : (1 : Fin 3) < 2)
  have hrpos : 0 < r := by linarith
  let s₁ : Finset ℕ := Finset.Ico (b 0) (b 1)
  let s₂ : Finset ℕ := Finset.Ico (b 1) (b 2)
  have hs₁ : s₁.Nonempty := ⟨b 0, Finset.mem_Ico.mpr ⟨le_rfl, hb01⟩⟩
  have hs₂ : s₂.Nonempty := ⟨b 1, Finset.mem_Ico.mpr ⟨le_rfl, hb12⟩⟩
  let X : ℝ → ℝ := fun u => ∏ c ∈ s₁, (u - (c : ℝ))
  let Y : ℝ → ℝ := fun u => ∏ c ∈ s₂, (u - (c : ℝ))
  let X' : ℝ → ℝ := fun u => ∑ c ∈ s₁, ∏ d ∈ s₁.erase c, (u - (d : ℝ))
  let Y' : ℝ → ℝ := fun u => ∑ c ∈ s₂, ∏ d ∈ s₂.erase c, (u - (d : ℝ))
  let LX : ℝ → ℝ := fun u => ∑ c ∈ s₁, (u - (c : ℝ))⁻¹
  let x : ℝ → ℝ := fun u => (X u) ^ r
  let z : ℝ → ℝ := fun u => (X u * Y u) ^ r
  let x' : ℝ → ℝ := fun u => r * (X u) ^ r * LX u
  let z' : ℝ → ℝ := fun u => r * (X u) ^ r * (Y u) ^ (r - 1) * (LX u * Y u + Y' u)
  have hsub₁ : ∀ u, (b 2 : ℝ) < u → ∀ c ∈ s₁, 0 < u - (c : ℝ) := by
    intro u hu c hc
    have hc' : (c : ℝ) < (b 2 : ℝ) := by
      have : c < b 2 := lt_trans (Finset.mem_Ico.mp hc).2 hb12
      exact_mod_cast this
    linarith
  have hsub₂ : ∀ u, (b 2 : ℝ) < u → ∀ c ∈ s₂, 0 < u - (c : ℝ) := by
    intro u hu c hc
    have hc' : (c : ℝ) < (b 2 : ℝ) := by
      have : c < b 2 := (Finset.mem_Ico.mp hc).2
      exact_mod_cast this
    linarith
  have hX_pos : ∀ u, (b 2 : ℝ) < u → 0 < X u := fun u hu =>
    Finset.prod_pos (fun c hc => hsub₁ u hu c hc)
  have hY_pos : ∀ u, (b 2 : ℝ) < u → 0 < Y u := fun u hu =>
    Finset.prod_pos (fun c hc => hsub₂ u hu c hc)
  have hLX_pos : ∀ u, (b 2 : ℝ) < u → 0 < LX u := fun u hu =>
    Finset.sum_pos (fun c hc => inv_pos.mpr (hsub₁ u hu c hc)) hs₁
  have hY'_pos : ∀ u, (b 2 : ℝ) < u → 0 < Y' u := fun u hu =>
    Finset.sum_pos (fun c hc => Finset.prod_pos (fun d hd =>
      hsub₂ u hu d (Finset.mem_of_mem_erase hd))) hs₂
  have hX_deriv : ∀ u, HasDerivAt X (X' u) u := by
    intro u
    have hfun : X = ∏ c ∈ s₁, (fun t : ℝ => t - (c : ℝ)) := by
      funext t; simp [X, Finset.prod_apply]
    rw [hfun]
    have hd := HasDerivAt.finsetProd (u := s₁) (f := fun c (t : ℝ) => t - (c : ℝ))
      (f' := fun _ => (1 : ℝ)) (x := u) (fun c _ => (hasDerivAt_id u).sub_const (c : ℝ))
    simpa [X'] using hd
  have hY_deriv : ∀ u, HasDerivAt Y (Y' u) u := by
    intro u
    have hfun : Y = ∏ c ∈ s₂, (fun t : ℝ => t - (c : ℝ)) := by
      funext t; simp [Y, Finset.prod_apply]
    rw [hfun]
    have hd := HasDerivAt.finsetProd (u := s₂) (f := fun c (t : ℝ) => t - (c : ℝ))
      (f' := fun _ => (1 : ℝ)) (x := u) (fun c _ => (hasDerivAt_id u).sub_const (c : ℝ))
    simpa [Y'] using hd
  have hX'_eq : ∀ u, (b 2 : ℝ) < u → X' u = X u * LX u := by
    intro u hu
    simp only [X', LX, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    have huc : u - (c : ℝ) ≠ 0 := ne_of_gt (hsub₁ u hu c hc)
    have hmul : (u - (c : ℝ)) * ∏ d ∈ s₁.erase c, (u - (d : ℝ)) = X u :=
      Finset.mul_prod_erase s₁ (fun d => u - (d : ℝ)) hc
    rw [← hmul]
    field_simp [huc]
  have hx_deriv : ∀ u, (b 2 : ℝ) < u → HasDerivAt x (x' u) u := by
    intro u hu
    have hXp := hX_pos u hu
    have hd := (hX_deriv u).rpow_const (p := r) (Or.inl (ne_of_gt hXp))
    have heq : X' u * r * (X u) ^ (r - 1) = x' u := by
      rw [hX'_eq u hu]
      have hpow : (X u) ^ (r - 1) * X u = (X u) ^ r := by
        conv_lhs => rhs; rw [← Real.rpow_one (X u)]
        rw [← Real.rpow_add hXp]
        ring_nf
      simp only [x']
      calc X u * LX u * r * (X u) ^ (r - 1)
          = r * ((X u) ^ (r - 1) * X u) * LX u := by ring
        _ = r * (X u) ^ r * LX u := by rw [hpow]
    simpa [x, heq] using hd
  have hz_deriv : ∀ u, (b 2 : ℝ) < u → HasDerivAt z (z' u) u := by
    intro u hu
    have hXp := hX_pos u hu
    have hYp := hY_pos u hu
    have hXYp : 0 < X u * Y u := mul_pos hXp hYp
    have hd := ((hX_deriv u).mul (hY_deriv u)).rpow_const (p := r) (Or.inl (ne_of_gt hXYp))
    have heq : (X' u * Y u + X u * Y' u) * r * (X u * Y u) ^ (r - 1) = z' u := by
      rw [Real.mul_rpow (le_of_lt hXp) (le_of_lt hYp), hX'_eq u hu]
      have hpow : (X u) ^ (r - 1) * X u = (X u) ^ r := by
        conv_lhs => rhs; rw [← Real.rpow_one (X u)]
        rw [← Real.rpow_add hXp]
        ring_nf
      simp only [z']
      calc (X u * LX u * Y u + X u * Y' u) * r * ((X u) ^ (r - 1) * (Y u) ^ (r - 1))
          = r * ((X u) ^ (r - 1) * X u) * (Y u) ^ (r - 1) * (LX u * Y u + Y' u) := by ring
        _ = r * (X u) ^ r * (Y u) ^ (r - 1) * (LX u * Y u + Y' u) := by rw [hpow]
    simpa [z, heq] using hd
  have hratio_lt : ∀ u v, (b 2 : ℝ) < u → u < v → z' u / x' u < z' v / x' v := by
    intro u v hu huv
    have hv : (b 2 : ℝ) < v := lt_trans hu huv
    have hXu := hX_pos u hu
    have hXv := hX_pos v hv
    have hYu := hY_pos u hu
    have hYv := hY_pos v hv
    have hLXu := hLX_pos u hu
    have hLXv := hLX_pos v hv
    have hY'u := hY'_pos u hu
    have hY'v := hY'_pos v hv
    have hY_lt : Y u < Y v :=
      Finset.prod_lt_prod_of_nonempty (fun c hc => hsub₂ u hu c hc)
        (fun c _ => by linarith) hs₂
    have hYpow_le : (Y u) ^ (r - 1) ≤ (Y v) ^ (r - 1) :=
      Real.rpow_le_rpow (le_of_lt hYu) (le_of_lt hY_lt) (by linarith)
    have hYpow_pos : 0 < (Y u) ^ (r - 1) := Real.rpow_pos_of_pos hYu _
    have hY'_le : Y' u ≤ Y' v := by
      refine Finset.sum_le_sum (fun c _ => ?_)
      exact Finset.prod_le_prod
        (fun d hd => le_of_lt (hsub₂ u hu d (Finset.mem_of_mem_erase hd)))
        (fun d _ => by linarith)
    have hLX_lt : LX v < LX u := by
      refine Finset.sum_lt_sum_of_nonempty hs₁ (fun c hc => ?_)
      exact inv_strictAnti₀ (hsub₁ u hu c hc) (by linarith)
    have hdiv_lt : Y' u / LX u < Y' v / LX v := by
      rw [div_lt_div_iff₀ hLXu hLXv]
      nlinarith
    have hru : z' u / x' u = (Y u) ^ (r - 1) * (Y u + Y' u / LX u) := by
      have h1 : r * (X u) ^ r ≠ 0 := ne_of_gt (mul_pos hrpos (Real.rpow_pos_of_pos hXu r))
      have h2 : LX u ≠ 0 := ne_of_gt hLXu
      simp only [x', z']
      field_simp [h1, h2]
    have hrv : z' v / x' v = (Y v) ^ (r - 1) * (Y v + Y' v / LX v) := by
      have h1 : r * (X v) ^ r ≠ 0 := ne_of_gt (mul_pos hrpos (Real.rpow_pos_of_pos hXv r))
      have h2 : LX v ≠ 0 := ne_of_gt hLXv
      simp only [x', z']
      field_simp [h1, h2]
    rw [hru, hrv]
    have hinner : Y u + Y' u / LX u < Y v + Y' v / LX v := by linarith
    have hinner_pos : 0 < Y u + Y' u / LX u := add_pos hYu (div_pos hY'u hLXu)
    calc (Y u) ^ (r - 1) * (Y u + Y' u / LX u)
        < (Y u) ^ (r - 1) * (Y v + Y' v / LX v) := mul_lt_mul_of_pos_left hinner hYpow_pos
      _ ≤ (Y v) ^ (r - 1) * (Y v + Y' v / LX v) :=
          mul_le_mul_of_nonneg_right hYpow_le (le_of_lt (lt_trans hinner_pos hinner))
  have ha0_gt : (b 2 : ℝ) < (a 0 : ℝ) := by exact_mod_cast hba0
  have ha01_r : (a 0 : ℝ) < (a 1 : ℝ) := by exact_mod_cast ha01
  have ha12_r : (a 1 : ℝ) < (a 2 : ℝ) := by exact_mod_cast ha12
  have hx_strict : ∀ u v, (b 2 : ℝ) < u → u < v → x u < x v := by
    intro u v hu huv
    have hX_lt : X u < X v :=
      Finset.prod_lt_prod_of_nonempty (fun c hc => hsub₁ u hu c hc)
        (fun c _ => by linarith) hs₁
    exact Real.rpow_lt_rpow (le_of_lt (hX_pos u hu)) hX_lt hrpos
  have hx01 : 0 < x (a 1 : ℝ) - x (a 0 : ℝ) := sub_pos.mpr (hx_strict _ _ ha0_gt ha01_r)
  have hx12 : 0 < x (a 2 : ℝ) - x (a 1 : ℝ) :=
    sub_pos.mpr (hx_strict _ _ (lt_trans ha0_gt ha01_r) ha12_r)
  have hcont_x : ∀ p q : ℝ, (b 2 : ℝ) < p → ContinuousOn x (Set.Icc p q) := fun p q hp u hu =>
    (hx_deriv u (lt_of_lt_of_le hp hu.1)).continuousAt.continuousWithinAt
  have hcont_z : ∀ p q : ℝ, (b 2 : ℝ) < p → ContinuousOn z (Set.Icc p q) := fun p q hp u hu =>
    (hz_deriv u (lt_of_lt_of_le hp hu.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hmv₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope x x' ha01_r
    (hcont_x _ _ ha0_gt) (fun u hu => hx_deriv u (lt_trans ha0_gt hu.1))
    z z' (hcont_z _ _ ha0_gt) (fun u hu => hz_deriv u (lt_trans ha0_gt hu.1))
  obtain ⟨ξ₂, hξ₂, hmv₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope x x' ha12_r
    (hcont_x _ _ (lt_trans ha0_gt ha01_r))
    (fun u hu => hx_deriv u (lt_trans (lt_trans ha0_gt ha01_r) hu.1))
    z z' (hcont_z _ _ (lt_trans ha0_gt ha01_r))
    (fun u hu => hz_deriv u (lt_trans (lt_trans ha0_gt ha01_r) hu.1))
  have hξ₁_gt : (b 2 : ℝ) < ξ₁ := lt_trans ha0_gt hξ₁.1
  have hξ₁₂ : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
  have hx'₁ : 0 < x' ξ₁ :=
    mul_pos (mul_pos hrpos (Real.rpow_pos_of_pos (hX_pos ξ₁ hξ₁_gt) r)) (hLX_pos ξ₁ hξ₁_gt)
  have hx'₂ : 0 < x' ξ₂ :=
    mul_pos (mul_pos hrpos (Real.rpow_pos_of_pos (hX_pos ξ₂ (lt_trans hξ₁_gt hξ₁₂)) r))
      (hLX_pos ξ₂ (lt_trans hξ₁_gt hξ₁₂))
  have hslope₁ : (z (a 1 : ℝ) - z (a 0 : ℝ)) / (x (a 1 : ℝ) - x (a 0 : ℝ)) = z' ξ₁ / x' ξ₁ := by
    rw [div_eq_div_iff (ne_of_gt hx01) (ne_of_gt hx'₁)]
    linarith
  have hslope₂ : (z (a 2 : ℝ) - z (a 1 : ℝ)) / (x (a 2 : ℝ) - x (a 1 : ℝ)) = z' ξ₂ / x' ξ₂ := by
    rw [div_eq_div_iff (ne_of_gt hx12) (ne_of_gt hx'₂)]
    linarith
  have hdet_pos : 0 < (x (a 1 : ℝ) - x (a 0 : ℝ)) * (z (a 2 : ℝ) - z (a 1 : ℝ)) -
      (x (a 2 : ℝ) - x (a 1 : ℝ)) * (z (a 1 : ℝ) - z (a 0 : ℝ)) := by
    have hlt_sl : (z (a 1 : ℝ) - z (a 0 : ℝ)) / (x (a 1 : ℝ) - x (a 0 : ℝ)) <
        (z (a 2 : ℝ) - z (a 1 : ℝ)) / (x (a 2 : ℝ) - x (a 1 : ℝ)) := by
      rw [hslope₁, hslope₂]
      exact hratio_lt ξ₁ ξ₂ hξ₁_gt hξ₁₂
    rw [div_lt_div_iff₀ hx01 hx12] at hlt_sl
    linarith
  let c₁ : ℝ := ((b 0).factorial / (b 1).factorial : ℝ) ^ r
  let c₂ : ℝ := ((b 0).factorial / (b 2).factorial : ℝ) ^ r
  let d : Fin 3 → ℝ := fun i => ((a i).choose (b 0) : ℝ) ^ r
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) r
  have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos (by positivity) r
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i =>
    Real.rpow_pos_of_pos (by exact_mod_cast Nat.choose_pos (le_of_lt (hlt i 0))) r
  have hcol1 : ∀ i : Fin 3, ((a i).choose (b 1) : ℝ) ^ r = d i * c₁ * x (a i : ℝ) := by
    intro i
    have hai : (b 2 : ℝ) < (a i : ℝ) := by exact_mod_cast hlt i 2
    have hch := choose_mul_factorial_eq_prod (le_of_lt hb01) (le_of_lt (hlt i 1))
    have heq : ((a i).choose (b 1) : ℝ) =
        ((a i).choose (b 0) : ℝ) * ((b 0).factorial / (b 1).factorial : ℝ) * X (a i : ℝ) := by
      have hfac : ((b 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac]
      simpa [X, s₁] using hch
    rw [heq, Real.mul_rpow (by positivity) (le_of_lt (hX_pos _ hai)),
      Real.mul_rpow (by positivity) (by positivity)]
  have hcol2 : ∀ i : Fin 3, ((a i).choose (b 2) : ℝ) ^ r = d i * c₂ * z (a i : ℝ) := by
    intro i
    have hai : (b 2 : ℝ) < (a i : ℝ) := by exact_mod_cast hlt i 2
    have hch1 := choose_mul_factorial_eq_prod (le_of_lt hb01) (le_of_lt (hlt i 1))
    have hch2 := choose_mul_factorial_eq_prod (le_of_lt hb12) (le_of_lt (hlt i 2))
    have heq : ((a i).choose (b 2) : ℝ) =
        ((a i).choose (b 0) : ℝ) * ((b 0).factorial / (b 2).factorial : ℝ) *
          (X (a i : ℝ) * Y (a i : ℝ)) := by
      have hf1 : ((b 1).factorial : ℝ) ≠ 0 := by positivity
      have hf2 : ((b 2).factorial : ℝ) ≠ 0 := by positivity
      have hcomb : ((a i).choose (b 2) : ℝ) * ((b 2).factorial : ℝ) =
          ((a i).choose (b 0) : ℝ) * ((b 0).factorial : ℝ) * (X (a i : ℝ) * Y (a i : ℝ)) := by
        rw [hch2, hch1]
        simp only [X, Y, s₁, s₂]
        ring
      field_simp [hf2]
      linarith
    rw [heq, Real.mul_rpow (by positivity) (le_of_lt (mul_pos (hX_pos _ hai) (hY_pos _ hai))),
      Real.mul_rpow (by positivity) (by positivity)]
  have hminor_eq : minor a b r =
      (d 0 * d 1 * d 2 * c₁ * c₂) *
        ((x (a 1 : ℝ) - x (a 0 : ℝ)) * (z (a 2 : ℝ) - z (a 1 : ℝ)) -
          (x (a 2 : ℝ) - x (a 1 : ℝ)) * (z (a 1 : ℝ) - z (a 0 : ℝ))) := by
    unfold minor
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hcol1, hcol2]
    change d 0 * (d 1 * c₁ * x (a 1 : ℝ)) * (d 2 * c₂ * z (a 2 : ℝ)) -
        d 0 * (d 1 * c₂ * z (a 1 : ℝ)) * (d 2 * c₁ * x (a 2 : ℝ)) -
        (d 0 * c₁ * x (a 0 : ℝ)) * d 1 * (d 2 * c₂ * z (a 2 : ℝ)) +
        (d 0 * c₁ * x (a 0 : ℝ)) * (d 1 * c₂ * z (a 1 : ℝ)) * d 2 +
        (d 0 * c₂ * z (a 0 : ℝ)) * d 1 * (d 2 * c₁ * x (a 2 : ℝ)) -
        (d 0 * c₂ * z (a 0 : ℝ)) * (d 1 * c₁ * x (a 1 : ℝ)) * d 2 = _
    ring
  rw [hminor_eq]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (hd_pos 0) (hd_pos 1)) (hd_pos 2)) hc₁) hc₂)
    hdet_pos

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (r : ℝ) :
    (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, (g i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hg a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg (fun i hi => hg i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

private lemma choose_two_by_two_gt {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ < a₂) (hb : b₁ < b₂) (hba : b₂ < a₁) :
    (a₁.choose b₂ : ℝ) * (a₂.choose b₁ : ℝ) < (a₁.choose b₁ : ℝ) * (a₂.choose b₂ : ℝ) := by
  have h1 := choose_mul_factorial_eq_prod (le_of_lt hb) (le_of_lt hba)
  have h2 := choose_mul_factorial_eq_prod (le_of_lt hb) (le_of_lt (lt_trans hba ha))
  have hne : (Finset.Ico b₁ b₂).Nonempty := ⟨b₁, Finset.mem_Ico.mpr ⟨le_rfl, hb⟩⟩
  have hprod : (∏ c ∈ Finset.Ico b₁ b₂, ((a₁ : ℝ) - (c : ℝ))) <
      ∏ c ∈ Finset.Ico b₁ b₂, ((a₂ : ℝ) - (c : ℝ)) := by
    refine Finset.prod_lt_prod_of_nonempty ?_ ?_ hne
    · intro c hc
      have : c < a₁ := lt_trans (Finset.mem_Ico.mp hc).2 hba
      have : (c : ℝ) < (a₁ : ℝ) := by exact_mod_cast this
      linarith
    · intro c _
      have : (a₁ : ℝ) < (a₂ : ℝ) := by exact_mod_cast ha
      linarith
  have hc1 : (0 : ℝ) < (a₁.choose b₁ : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt (lt_trans hb hba))
  have hc2 : (0 : ℝ) < (a₂.choose b₁ : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_of_lt (lt_trans (lt_trans hb hba) ha))
  have hf1 : (0 : ℝ) < (b₁.factorial : ℝ) := by positivity
  have hf2 : (0 : ℝ) < (b₂.factorial : ℝ) := by positivity
  have hmul : ((a₁.choose b₁ : ℝ) * (b₁.factorial : ℝ) *
        ∏ c ∈ Finset.Ico b₁ b₂, ((a₁ : ℝ) - (c : ℝ))) * (a₂.choose b₁ : ℝ) <
      ((a₂.choose b₁ : ℝ) * (b₁.factorial : ℝ) *
        ∏ c ∈ Finset.Ico b₁ b₂, ((a₂ : ℝ) - (c : ℝ))) * (a₁.choose b₁ : ℝ) := by
    have hcoeff : 0 < (a₁.choose b₁ : ℝ) * (a₂.choose b₁ : ℝ) * (b₁.factorial : ℝ) :=
      mul_pos (mul_pos hc1 hc2) hf1
    nlinarith
  rw [← h1, ← h2] at hmul
  nlinarith

private lemma strictMono_perm_eq_one {k : ℕ} (σ : Equiv.Perm (Fin k)) (hσ : StrictMono σ) :
    σ = 1 := by
  have hle : ∀ (f : Fin k → Fin k), StrictMono f → ∀ i : Fin k, i ≤ f i := by
    intro f hf
    have hnat : ∀ m (hm : m < k), m ≤ (f ⟨m, hm⟩).val := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt : f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩ :=
          hf (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
        have hm' := ih (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hm' hlt)
    intro i
    exact hnat i.val i.isLt
  have hsymm : StrictMono σ.symm := by
    intro i j hij
    by_contra h
    push Not at h
    have hle' := hσ.monotone h
    simp only [Equiv.apply_symm_apply] at hle'
    exact not_lt_of_ge hle' hij
  ext i
  exact le_antisymm (by simpa using hle σ.symm hsymm (σ i)) (hle σ hσ i)

private lemma part4 :
    ∀ (k : ℕ) (a b : Fin k → ℕ), StrictMono a → StrictMono b → (∀ i j, b j < a i) →
      ∀ᶠ r : ℝ in Filter.atTop, 0 < minor a b r := by
  intro k a b ha hb hlt
  let P : Equiv.Perm (Fin k) → ℝ := fun σ => ∏ i : Fin k, ((a (σ i)).choose (b i) : ℝ)
  have hP_pos : ∀ σ, 0 < P σ := fun σ =>
    Finset.prod_pos (fun i _ => by exact_mod_cast Nat.choose_pos (le_of_lt (hlt (σ i) i)))
  have hswap_inc : ∀ σ : Equiv.Perm (Fin k), ∀ i j : Fin k, i < j → σ j < σ i →
      P σ < P (σ * Equiv.swap i j) := by
    intro σ i j hij hσji
    have hne : i ≠ j := ne_of_lt hij
    have hfactor : ∀ τ : Equiv.Perm (Fin k),
        P τ = ((a (τ i)).choose (b i) : ℝ) * ((a (τ j)).choose (b j) : ℝ) *
          ∏ l ∈ (Finset.univ.erase i).erase j, ((a (τ l)).choose (b l) : ℝ) := by
      intro τ
      simp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
      ring
    rw [hfactor σ, hfactor (σ * Equiv.swap i j)]
    have hrest : (∏ l ∈ (Finset.univ.erase i).erase j,
        ((a ((σ * Equiv.swap i j) l)).choose (b l) : ℝ)) =
        ∏ l ∈ (Finset.univ.erase i).erase j, ((a (σ l)).choose (b l) : ℝ) := by
      refine Finset.prod_congr rfl (fun l hl => ?_)
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hli hlj]
    rw [hrest]
    have hrest_pos : 0 < ∏ l ∈ (Finset.univ.erase i).erase j, ((a (σ l)).choose (b l) : ℝ) :=
      Finset.prod_pos (fun l _ => by exact_mod_cast Nat.choose_pos (le_of_lt (hlt (σ l) l)))
    have hti : (σ * Equiv.swap i j) i = σ j := by simp [Equiv.Perm.mul_apply]
    have htj : (σ * Equiv.swap i j) j = σ i := by simp [Equiv.Perm.mul_apply]
    rw [hti, htj]
    have h22 := choose_two_by_two_gt (ha hσji) (hb hij) (hlt (σ j) j)
    have h22' : ((a (σ i)).choose (b i) : ℝ) * ((a (σ j)).choose (b j) : ℝ) <
        ((a (σ j)).choose (b i) : ℝ) * ((a (σ i)).choose (b j) : ℝ) := by linarith
    exact mul_lt_mul_of_pos_right h22' hrest_pos
  have hex_inv : ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 → ∃ i j : Fin k, i < j ∧ σ j < σ i := by
    intro σ hne
    by_contra h
    push Not at h
    have hmono : StrictMono σ := fun i j hij =>
      lt_of_le_of_ne (h i j hij) (fun heq => ne_of_lt hij (σ.injective heq))
    exact hne (strictMono_perm_eq_one σ hmono)
  obtain ⟨σ_max, _, hmax⟩ := Finset.exists_max_image Finset.univ P Finset.univ_nonempty
  have hmax_eq : σ_max = 1 := by
    by_contra hne
    obtain ⟨i, j, hij, hji⟩ := hex_inv σ_max hne
    have hlt' := hswap_inc σ_max i j hij hji
    have hle' := hmax (σ_max * Equiv.swap i j) (Finset.mem_univ _)
    linarith
  have hP_lt_one : ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 → P σ < P 1 := by
    intro σ hne
    obtain ⟨i, j, hij, hji⟩ := hex_inv σ hne
    have hlt' := hswap_inc σ i j hij hji
    have hle' : P (σ * Equiv.swap i j) ≤ P 1 := by
      simpa [hmax_eq] using hmax (σ * Equiv.swap i j) (Finset.mem_univ _)
    linarith
  have hminor_div : ∀ r : ℝ, minor a b r / (P 1) ^ r =
      1 + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ / P 1) ^ r := by
    intro r
    have hdet : minor a b r = ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ) ^ r := by
      unfold minor
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
      rw [finset_prod_rpow Finset.univ _ (fun i _ => Nat.cast_nonneg _) r]
    rw [hdet, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin k)))]
    simp only [map_one, Units.val_one, Int.cast_one, one_mul]
    have hP1r : (P 1) ^ r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (hP_pos 1) r)
    rw [add_div, div_self hP1r, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [mul_div_assoc, Real.div_rpow (le_of_lt (hP_pos σ)) (le_of_lt (hP_pos 1))]
  have htend : Tendsto (fun r : ℝ => minor a b r / (P 1) ^ r) atTop (nhds 1) := by
    have hfun : (fun r : ℝ => minor a b r / (P 1) ^ r) =
        fun r : ℝ => 1 + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ / P 1) ^ r := funext hminor_div
    rw [hfun]
    have hsum : Tendsto (fun r : ℝ => ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ / P 1) ^ r) atTop (nhds 0) := by
      have h0 : Tendsto (fun r : ℝ => ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ / P 1) ^ r) atTop
          (nhds (∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), (0 : ℝ))) :=
        tendsto_finsetSum _ (fun σ hσ => by
          have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
          have hratio_pos : 0 < P σ / P 1 := div_pos (hP_pos σ) (hP_pos 1)
          have hratio_lt : P σ / P 1 < 1 := (div_lt_one (hP_pos 1)).mpr (hP_lt_one σ hne)
          have ht := tendsto_rpow_atTop_of_base_lt_one (P σ / P 1) (by linarith) hratio_lt
          simpa using ht.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
      rwa [Finset.sum_const_zero] at h0
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hsum
    rwa [add_zero] at hadd
  have hev : ∀ᶠ r : ℝ in atTop, 0 < minor a b r / (P 1) ^ r :=
    (tendsto_order.mp htend).1 0 one_pos
  exact hev.mono (fun r hr => by
    have hP1r : 0 < (P 1) ^ r := Real.rpow_pos_of_pos (hP_pos 1) r
    exact (div_pos_iff_of_pos_right hP1r).mp hr)

end OMA.S_mo_515594.Proof

theorem OMA.solution : type_of% @OMA.S_mo_515594.main :=
  ⟨OMA.S_mo_515594.Proof.part1,
   OMA.S_mo_515594.Proof.part2,
   OMA.S_mo_515594.Proof.part3,
   OMA.S_mo_515594.Proof.part4⟩
