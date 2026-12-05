import OMAStatements.S_mo_457508

namespace OMA.Mo457508

open Complex Filter Topology

private lemma harmonic_zero_eq : harmonic 0 = 0 := rfl

private lemma one_le_harmonic (n : ℕ) (hn : 1 ≤ n) : (1 : ℝ) ≤ harmonic n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; norm_num [harmonic_succ, harmonic_zero_eq]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have ih' := ih hk1
      have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
      simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      linarith

private lemma harmonic_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    (harmonic n : ℝ) ≤ Real.log n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; norm_num [harmonic_succ, harmonic_zero_eq]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have ih' := ih hk1
      have hk_pos : (0 : ℝ) < k := by positivity
      have hkp1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hkp1_pos)
      rw [Real.log_div hk_pos.ne' hkp1_pos.ne'] at hlog
      have hinv : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast; field_simp; ring
      rw [hinv] at hlog
      simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast at hlog ⊢
      linarith

private lemma log_le_rpow_inv (n : ℕ) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    Real.log n ≤ δ⁻¹ * (n : ℝ) ^ δ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
  have h := Real.log_le_sub_one_of_pos hr_pos
  rw [Real.log_rpow hn_pos] at h
  have h1 : δ * Real.log n ≤ (n : ℝ) ^ δ := by linarith
  calc
    Real.log n = δ⁻¹ * (δ * Real.log n) := by field_simp
    _ ≤ δ⁻¹ * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)

private lemma summable_harmonic_iff (s : ℂ) :
    Summable (fun n : ℕ => (harmonic n : ℂ) / (n : ℂ) ^ s) ↔ 1 < s.re := by
  constructor
  · intro hs
    by_contra hle
    push Not at hle
    have hnorm := hs.norm
    have hge : ∀ n : ℕ, 1 / (n : ℝ) ≤ ‖(harmonic n : ℂ) / (n : ℂ) ^ s‖ := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hharm : (1 : ℝ) ≤ harmonic n := one_le_harmonic n hn1
        have hnr : (n : ℝ) ^ s.re ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hle
        rw [Real.rpow_one] at hnr
        have hpow_pos : 0 < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn_pos s.re
        rw [norm_div, Complex.norm_ratCast, Complex.norm_natCast_cpow_of_pos hn1,
          abs_of_nonneg (by linarith)]
        calc
          1 / (n : ℝ) ≤ 1 / (n : ℝ) ^ s.re := one_div_le_one_div_of_le hpow_pos hnr
          _ ≤ (harmonic n : ℝ) / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right hharm hpow_pos.le
    have hdiv : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hge hnorm
    have hnot : ¬ Summable (fun n : ℕ => 1 / (n : ℝ) ^ 1) := by
      rw [Real.summable_one_div_nat_pow]
      norm_num
    apply hnot
    simpa using hdiv
  · intro hs
    have hδ : 0 < (s.re - 1) / 2 := by linarith
    set δ : ℝ := (s.re - 1) / 2
    have hmaj : Summable (fun n : ℕ => (δ⁻¹ + 1) * ((n : ℝ) ^ (1 + δ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (δ⁻¹ + 1)
    refine Summable.of_norm_bounded hmaj ?_
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [harmonic_zero_eq, Rat.cast_zero, zero_div, norm_zero, Nat.cast_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg le_rfl _))
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hharm_nonneg : (0 : ℝ) ≤ harmonic n := by linarith [one_le_harmonic n hn1]
      have hle : (harmonic n : ℝ) ≤ (δ⁻¹ + 1) * (n : ℝ) ^ δ := by
        have hl1 := harmonic_le_log_add_one n hn1
        have hl2 := log_le_rpow_inv n hn1 hδ
        have hnr : (1 : ℝ) ≤ (n : ℝ) ^ δ :=
          Real.one_le_rpow (by exact_mod_cast hn1) hδ.le
        nlinarith
      rw [norm_div, Complex.norm_ratCast, Complex.norm_natCast_cpow_of_pos hn1,
        abs_of_nonneg hharm_nonneg]
      have hpow_pos : 0 < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn_pos s.re
      have hexp : s.re = (1 + δ) + δ := by ring
      calc
        (harmonic n : ℝ) / (n : ℝ) ^ s.re
            ≤ ((δ⁻¹ + 1) * (n : ℝ) ^ δ) / (n : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right hle hpow_pos.le
        _ = (δ⁻¹ + 1) * ((n : ℝ) ^ (1 + δ))⁻¹ := by
          rw [hexp, Real.rpow_add hn_pos]
          have ha : (0 : ℝ) < (n : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hn_pos _
          have hb : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos _
          field_simp

private lemma logTail_bound (K : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |-Real.log (1 - x) - ∑ r ∈ Finset.range (K + 1), x ^ (r + 1) / (r + 1 : ℝ)| ≤
      2 * x ^ (K + 2) := by
  let f : ℝ → ℝ := fun t =>
    -Real.log (1 - t) - ∑ r ∈ Finset.range (K + 1), t ^ (r + 1) / (r + 1 : ℝ)
  have hderiv : ∀ t ∈ Set.Icc 0 x,
      HasDerivAt f (t ^ (K + 1) / (1 - t)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.1, ht.2, hx1]
    have h1 : HasDerivAt (fun u => -Real.log (1 - u)) ((1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t) |>.congr_deriv (by ring)
      have hl : HasDerivAt (fun u => Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log ht1).comp t hsub
      exact hl.fun_neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u => ∑ r ∈ Finset.range (K + 1), u ^ (r + 1) / (r + 1 : ℝ))
        (∑ r ∈ Finset.range (K + 1), t ^ r) t := by
      have hterm : ∀ r ∈ Finset.range (K + 1),
          HasDerivAt (fun u : ℝ => u ^ (r + 1) / (r + 1 : ℝ)) (t ^ r) t := by
        intro r _
        have hpow := hasDerivAt_pow (r + 1) t
        have hdiv := hpow.div_const (r + 1 : ℝ)
        refine hdiv.congr_deriv ?_
        have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at hr ⊢
        rw [mul_div_cancel_left₀ _ hr]
      simpa using HasDerivAt.fun_sum hterm
    have hgeom : (1 - t) * ∑ r ∈ Finset.range (K + 1), t ^ r = 1 - t ^ (K + 1) := by
      have hg := geom_sum_mul t (K + 1)
      linarith
    refine (h1.fun_sub h2).congr_deriv ?_
    rw [eq_div_iff ht1, sub_mul, inv_mul_cancel₀ ht1, mul_comm _ (1 - t), hgeom]
    ring
  have hdiff : DifferentiableOn ℝ f (Set.Icc 0 x) :=
    fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  have hbound : ∀ t ∈ Set.Ico 0 x, ‖derivWithin f (Set.Icc 0 x) t‖ ≤ 2 * x ^ (K + 1) := by
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 x := ⟨ht.1, ht.2.le⟩
    have hd : HasDerivWithinAt f (t ^ (K + 1) / (1 - t)) (Set.Icc 0 x) t :=
      (hderiv t ht_icc).hasDerivWithinAt
    have hu : UniqueDiffWithinAt ℝ (Set.Icc 0 x) t :=
      uniqueDiffOn_Icc (lt_of_le_of_lt ht.1 ht.2) t ht_icc
    rw [hd.derivWithin hu, Real.norm_eq_abs]
    have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2, hx1]
    have hpow : t ^ (K + 1) ≤ x ^ (K + 1) := pow_le_pow_left₀ ht.1 ht.2.le _
    rw [abs_of_nonneg (div_nonneg (pow_nonneg ht.1 _) (by linarith))]
    rw [div_le_iff₀ (by linarith)]
    calc
      t ^ (K + 1) ≤ x ^ (K + 1) := hpow
      _ = 2 * x ^ (K + 1) * (1 / 2) := by ring
      _ ≤ 2 * x ^ (K + 1) * (1 - t) := by gcongr
  have hm := norm_image_sub_le_of_norm_deriv_le_segment hdiff hbound x ⟨hx0, le_rfl⟩
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs] at hm
  calc
    |f x| ≤ 2 * x ^ (K + 1) * x := hm
    _ = 2 * x ^ (K + 2) := by ring

private lemma abs_pow_sub_pow_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    ∀ m : ℕ, |a ^ m - b ^ m| ≤ |a - b| * (m : ℝ) * M ^ (m - 1)
  | 0 => by simp
  | m + 1 => by
    have hM : 0 ≤ M := le_trans (abs_nonneg a) ha
    have ih := abs_pow_sub_pow_le ha hb m
    have h1 : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
    calc
      |a ^ (m + 1) - b ^ (m + 1)|
          ≤ |(a - b) * a ^ m| + |b * (a ^ m - b ^ m)| := by rw [h1]; exact abs_add_le _ _
      _ = |a - b| * |a| ^ m + |b| * |a ^ m - b ^ m| := by simp [abs_mul, abs_pow]
      _ ≤ |a - b| * M ^ m + M * (|a - b| * (m : ℝ) * M ^ (m - 1)) := by gcongr
      _ = |a - b| * ((m + 1 : ℕ) : ℝ) * M ^ m := by
        cases m with
        | zero => simp
        | succ m' =>
          have hm : M * M ^ m' = M ^ (m' + 1) := by rw [pow_succ']
          calc
            |a - b| * M ^ (m' + 1) + M * (|a - b| * ((m' + 1 : ℕ) : ℝ) * M ^ m')
                = |a - b| * M ^ (m' + 1) + |a - b| * ((m' : ℝ) + 1) * (M * M ^ m') := by
              push_cast; ring
            _ = |a - b| * ((m' + 1 + 1 : ℕ) : ℝ) * M ^ (m' + 1) := by
              rw [hm]; push_cast; ring

private noncomputable def Spoly (K : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (K + 1), Polynomial.X ^ r

private lemma Spoly_eval_zero (K : ℕ) : (Spoly K).eval 0 = 1 := by
  simp [Spoly]

private lemma Spoly_coeff_one (K : ℕ) (hK : 1 ≤ K) : (Spoly K).coeff 1 = 1 := by
  simp only [Spoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro hmem; exfalso; apply hmem; exact Finset.mem_range.mpr (by omega)

private lemma Spoly_pow_coeff_zero (K m : ℕ) : ((Spoly K) ^ (m + 1)).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Spoly_eval_zero, one_pow]

private lemma Spoly_pow_coeff_one (K m : ℕ) (hK : 1 ≤ K) :
    ((Spoly K) ^ (m + 1)).coeff 1 = (m + 1 : ℝ) := by
  have h1 : ((Spoly K) ^ (m + 1)).coeff 1 =
      (Polynomial.derivative ((Spoly K) ^ (m + 1))).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [h1, Polynomial.derivative_pow]
  simp only [Nat.add_one_sub_one, Polynomial.eval_mul, Polynomial.eval_pow,
    Spoly_eval_zero, one_pow, mul_one]
  have hd : (Polynomial.derivative (Spoly K)).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simpa using Spoly_coeff_one K hK
  rw [hd, mul_one, Polynomial.eval_C]
  push_cast
  ring

private noncomputable def coeffA (K m j : ℕ) : ℝ :=
  if m + 2 ≤ j then ((Spoly K) ^ (m + 1)).coeff (j - (m + 1)) else 0

private noncomputable def seqC (K : ℕ) : ℕ → ℝ
  | m => (1 / (m + 2 : ℝ) -
      ∑ i : Fin m, seqC K i * coeffA K i (m + 2)) / (m + 1 : ℝ)

private lemma seqC_cancel (K : ℕ) (hK : 1 ≤ K) {m : ℕ} (hm : m < K) :
    1 / (m + 2 : ℝ) - ∑ i ∈ Finset.range K, seqC K i * coeffA K i (m + 2) = 0 := by
  have hsplit : Finset.range K = Finset.range (m + 1) ∪ Finset.Ico (m + 1) K := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr (fun x hx1 hx2 => by
    simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega))]
  have hhi : ∑ i ∈ Finset.Ico (m + 1) K, seqC K i * coeffA K i (m + 2) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    simp only [Finset.mem_Ico] at hi
    have h0 : coeffA K i (m + 2) = 0 := by simp [coeffA, show ¬ (i + 2 ≤ m + 2) by omega]
    rw [h0, mul_zero]
  rw [hhi, add_zero, Finset.sum_range_succ]
  have hm_diag : coeffA K m (m + 2) = (m + 1 : ℝ) := by
    simp only [coeffA, show m + 2 ≤ m + 2 by omega, ↓reduceIte,
      show m + 2 - (m + 1) = 1 by omega]
    exact Spoly_pow_coeff_one K m hK
  have hfin : ∑ i ∈ Finset.range m, seqC K i * coeffA K i (m + 2) =
      ∑ i : Fin m, seqC K i * coeffA K i (m + 2) := by
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hm_diag, hfin, seqC.eq_1]
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hm1]
  ring

private lemma invPow_tail_bound (K : ℕ) (_hK : 1 ≤ K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 →
      |x ^ (m + 1) * ((1 - x)⁻¹ ^ (m + 1) - 1) -
        ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K m j * x ^ j| ≤ C * x ^ (K + 2) := by
  let P : Polynomial ℝ := (Spoly K) ^ (m + 1)
  let tailSum : ℝ := ∑ t ∈ Finset.Icc (max 1 (K + 1 - m)) P.natDegree, |P.coeff t|
  refine ⟨2 * (m + 1 : ℝ) * 2 ^ m + tailSum, by positivity, fun {x} hx0 hx1 => ?_⟩
  have h1x : 0 < 1 - x := by linarith
  have hgeom : (1 - x)⁻¹ - (Spoly K).eval x = x ^ (K + 1) / (1 - x) := by
    have hg : (1 - x) * (Spoly K).eval x = 1 - x ^ (K + 1) := by
      simp only [Spoly, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
      have := geom_sum_mul x (K + 1)
      linarith
    field_simp [h1x.ne']
    linarith
  have hdiff_le : |(1 - x)⁻¹ - (Spoly K).eval x| ≤ 2 * x ^ (K + 1) := by
    rw [hgeom, abs_of_nonneg (div_nonneg (pow_nonneg hx0 _) h1x.le), div_le_iff₀ h1x]
    calc
      x ^ (K + 1) = 2 * x ^ (K + 1) * (1 / 2) := by ring
      _ ≤ 2 * x ^ (K + 1) * (1 - x) := by gcongr; linarith
  have ha_le : |(1 - x)⁻¹| ≤ 2 := by
    rw [abs_of_nonneg (inv_nonneg.mpr h1x.le), inv_le_iff_one_le_mul₀ h1x]
    linarith
  have hb_le : |(Spoly K).eval x| ≤ 2 := by
    simp only [Spoly, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => pow_nonneg hx0 _))]
    have hle12 : ∑ r ∈ Finset.range (K + 1), x ^ r ≤ ∑ r ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ r :=
      Finset.sum_le_sum (fun r _ => pow_le_pow_left₀ hx0 hx1 r)
    have hgeom2 : ∑ r ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ r ≤ 2 := by
      have hg := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (K + 1)
      have h2 : ((1 / 2 : ℝ) ^ (K + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (K + 1) := by ring
      rw [hg, h2]
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
      linarith
    exact hle12.trans hgeom2
  have hpow_le : |(1 - x)⁻¹ ^ (m + 1) - P.eval x| ≤
      (2 * (m + 1 : ℝ) * 2 ^ m) * x ^ (K + 1) := by
    have h := abs_pow_sub_pow_le ha_le hb_le (m + 1)
    change |(1 - x)⁻¹ ^ (m + 1) - ((Spoly K).eval x) ^ (m + 1)| ≤ _ at h
    rw [← Polynomial.eval_pow] at h
    calc
      |(1 - x)⁻¹ ^ (m + 1) - P.eval x|
          ≤ |(1 - x)⁻¹ - (Spoly K).eval x| * ((m + 1 : ℕ) : ℝ) * 2 ^ m := h
      _ ≤ (2 * x ^ (K + 1)) * (m + 1 : ℝ) * 2 ^ m := by
        push_cast; gcongr
      _ = (2 * (m + 1 : ℝ) * 2 ^ m) * x ^ (K + 1) := by ring
  have hP_expand : P.eval x - 1 =
      ∑ t ∈ Finset.Icc 1 P.natDegree, P.coeff t * x ^ t := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', Spoly_pow_coeff_zero K m]
    simp only [pow_zero, mul_one, add_sub_cancel_right]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro t ht; refine ⟨t - 1, ?_, by simp only [Finset.mem_Icc] at ht; omega⟩
      simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
    · intro k _; rfl
  have hsplit : x ^ (m + 1) * (P.eval x - 1) -
      ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K m j * x ^ j =
      ∑ t ∈ Finset.Icc (max 1 (K + 1 - m)) P.natDegree, P.coeff t * x ^ (m + 1 + t) := by
    rw [hP_expand, Finset.mul_sum]
    have hpow_mul : ∀ t, x ^ (m + 1) * (P.coeff t * x ^ t) = P.coeff t * x ^ (m + 1 + t) := by
      intro t; rw [pow_add]; ring
    simp_rw [hpow_mul]
    have hsum_coeffA : ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K m j * x ^ j =
        ∑ t ∈ Finset.Icc 1 (K - m), P.coeff t * x ^ (m + 1 + t) := by
      by_cases hmK : m < K
      · have hIcc : Finset.Icc 2 (K + 1) =
            Finset.Icc 2 (m + 1) ∪ Finset.Icc (m + 2) (K + 1) := by
          ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_union (Finset.disjoint_left.mpr (fun j hj1 hj2 => by
          simp only [Finset.mem_Icc] at hj1 hj2; omega))]
        have hlo : ∑ j ∈ Finset.Icc 2 (m + 1), coeffA K m j * x ^ j = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          simp only [Finset.mem_Icc] at hj
          have h0 : coeffA K m j = 0 := by simp [coeffA, show ¬ (m + 2 ≤ j) by omega]
          rw [h0, zero_mul]
        rw [hlo, zero_add]
        refine Finset.sum_bij (fun j _ => j - (m + 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro t ht; refine ⟨m + 1 + t, ?_, by omega⟩
          simp only [Finset.mem_Icc] at ht ⊢; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          simp only [coeffA, show m + 2 ≤ j by omega, ↓reduceIte]
          congr 1; congr 1; omega
      · have h1 : Finset.Icc 1 (K - m) = ∅ := by
          ext t; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [h1, Finset.sum_empty]
        refine Finset.sum_eq_zero (fun j hj => ?_)
        simp only [Finset.mem_Icc] at hj
        have h0 : coeffA K m j = 0 := by simp [coeffA, show ¬ (m + 2 ≤ j) by omega]
        rw [h0, zero_mul]
    rw [hsum_coeffA]
    have hsplit2 : ∑ t ∈ Finset.Icc 1 (K - m), P.coeff t * x ^ (m + 1 + t) =
        ∑ t ∈ Finset.Icc 1 (min (K - m) P.natDegree), P.coeff t * x ^ (m + 1 + t) := by
      symm
      refine Finset.sum_subset (fun t ht => by
        simp only [Finset.mem_Icc] at ht ⊢; omega) (fun t ht hnot => ?_)
      simp only [Finset.mem_Icc, not_and, not_le] at ht hnot
      have hdeg : P.natDegree < t := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]
    rw [hsplit2]
    by_cases hmK : m < K
    · have hmax : max 1 (K + 1 - m) = K + 1 - m := by omega
      rw [hmax]
      by_cases hkm : K - m ≤ P.natDegree
      · have hm1 : min (K - m) P.natDegree = K - m := min_eq_left hkm
        rw [hm1]
        have hdisj : Disjoint (Finset.Icc 1 (K - m)) (Finset.Icc (K + 1 - m) P.natDegree) :=
          Finset.disjoint_left.mpr (fun t ht1 ht2 => by
            simp only [Finset.mem_Icc] at ht1 ht2; omega)
        have hunion : Finset.Icc 1 P.natDegree =
            Finset.Icc 1 (K - m) ∪ Finset.Icc (K + 1 - m) P.natDegree := by
          ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      · have hm2 : min (K - m) P.natDegree = P.natDegree := min_eq_right (le_of_not_ge hkm)
        have he1 : Finset.Icc 1 P.natDegree = Finset.Icc 1 (min (K - m) P.natDegree) := by
          rw [hm2]
        have he2 : Finset.Icc (K + 1 - m) P.natDegree = ∅ := by
          ext t; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [he1, he2, Finset.sum_empty, sub_self]
    · have hmax : max 1 (K + 1 - m) = 1 := by omega
      have hkm0 : K - m = 0 := by omega
      rw [hmax, hkm0]
      simp
  have htail_le : |∑ t ∈ Finset.Icc (max 1 (K + 1 - m)) P.natDegree, P.coeff t * x ^ (m + 1 + t)| ≤
      tailSum * x ^ (K + 2) := by
    calc
      |∑ t ∈ Finset.Icc (max 1 (K + 1 - m)) P.natDegree, P.coeff t * x ^ (m + 1 + t)|
          ≤ ∑ t ∈ Finset.Icc (max 1 (K + 1 - m)) P.natDegree, |P.coeff t * x ^ (m + 1 + t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc (max 1 (K + 1 - m)) P.natDegree, |P.coeff t| * x ^ (K + 2) := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        simp only [Finset.mem_Icc] at ht
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
        have hpow : x ^ (m + 1 + t) ≤ x ^ (K + 2) :=
          pow_le_pow_of_le_one hx0 (by linarith) (by omega)
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = tailSum * x ^ (K + 2) := by rw [← Finset.sum_mul]
  have hmain : x ^ (m + 1) * ((1 - x)⁻¹ ^ (m + 1) - 1) -
      ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K m j * x ^ j =
      x ^ (m + 1) * ((1 - x)⁻¹ ^ (m + 1) - P.eval x) +
        (x ^ (m + 1) * (P.eval x - 1) -
          ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K m j * x ^ j) := by ring
  rw [hmain, hsplit]
  calc
    |x ^ (m + 1) * ((1 - x)⁻¹ ^ (m + 1) - P.eval x) +
        ∑ t ∈ Finset.Icc (max 1 (K + 1 - m)) P.natDegree, P.coeff t * x ^ (m + 1 + t)|
        ≤ |x ^ (m + 1) * ((1 - x)⁻¹ ^ (m + 1) - P.eval x)| +
          |∑ t ∈ Finset.Icc (max 1 (K + 1 - m)) P.natDegree, P.coeff t * x ^ (m + 1 + t)| :=
      abs_add_le _ _
    _ ≤ x ^ (m + 1) * ((2 * (m + 1 : ℝ) * 2 ^ m) * x ^ (K + 1)) + tailSum * x ^ (K + 2) := by
      gcongr
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
      exact mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hx0 _)
    _ = (2 * (m + 1 : ℝ) * 2 ^ m) * (x ^ (m + 1) * x ^ (K + 1)) + tailSum * x ^ (K + 2) := by
      ring
    _ ≤ (2 * (m + 1 : ℝ) * 2 ^ m) * x ^ (K + 2) + tailSum * x ^ (K + 2) := by
      gcongr
      rw [← pow_add]
      exact pow_le_pow_of_le_one hx0 (by linarith) (by omega)
    _ = (2 * (m + 1 : ℝ) * 2 ^ m + tailSum) * x ^ (K + 2) := by ring

private lemma sum_inv_pow_ge_sub_tail (p : ℕ) (hp : 1 ≤ p) (n N : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) :
    ∑ k ∈ Finset.Icc (n + 1) N, ((k : ℝ) ^ (p + 1))⁻¹ ≤ ((n : ℝ) ^ p)⁻¹ := by
  have hterm : ∀ k ∈ Finset.Icc (n + 1) N,
      ((k : ℝ) ^ (p + 1))⁻¹ ≤ (((k - 1 : ℕ) : ℝ) ^ p)⁻¹ - ((k : ℝ) ^ p)⁻¹ := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk2 : 2 ≤ k := by omega
    have hk1_nat : 0 < k - 1 := by omega
    have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast hk1_nat
    have hk_pos : (0 : ℝ) < k := by positivity
    have hdiff : ((k : ℝ) ^ p - ((k - 1 : ℕ) : ℝ) ^ p) ≥ (k : ℝ) ^ (p - 1) := by
      have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      have hgeo : (k : ℝ) ^ p - ((k - 1 : ℕ) : ℝ) ^ p =
          ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.range p, (k : ℝ) ^ j * ((k - 1 : ℕ) : ℝ) ^ (p - 1 - j) := by
        rw [mul_comm]
        exact (geom_sum₂_mul (k : ℝ) ((k - 1 : ℕ) : ℝ) p).symm
      rw [hgeo]
      have hkdiff : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
      rw [hkdiff, one_mul]
      have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun j => (k : ℝ) ^ j * ((k - 1 : ℕ) : ℝ) ^ (p - 1 - j))
        (fun j _ => by positivity) hmem
      simp only [Nat.sub_self, pow_zero, mul_one] at hsingle
      exact hsingle
    have h1 : (((k - 1 : ℕ) : ℝ) ^ p)⁻¹ - ((k : ℝ) ^ p)⁻¹ =
        ((k : ℝ) ^ p - ((k - 1 : ℕ) : ℝ) ^ p) / (((k - 1 : ℕ) : ℝ) ^ p * (k : ℝ) ^ p) := by
      field_simp [hk1_pos.ne', hk_pos.ne']
    rw [h1]
    have hmul_pos : 0 < ((k - 1 : ℕ) : ℝ) ^ p * (k : ℝ) ^ p := by positivity
    rw [le_div_iff₀ hmul_pos]
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ^ p ≤ (k : ℝ) ^ p :=
      pow_le_pow_left₀ hk1_pos.le (by exact_mod_cast Nat.sub_le k 1) p
    calc
      ((k : ℝ) ^ (p + 1))⁻¹ * (((k - 1 : ℕ) : ℝ) ^ p * (k : ℝ) ^ p)
          ≤ ((k : ℝ) ^ (p + 1))⁻¹ * ((k : ℝ) ^ p * (k : ℝ) ^ p) := by gcongr
      _ = (k : ℝ) ^ (p - 1) := by
        have hkp : (k : ℝ) ^ (p + 1) = (k : ℝ) * (k : ℝ) ^ p := by rw [pow_succ']
        have hp1 : (k : ℝ) ^ p = (k : ℝ) * (k : ℝ) ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp]
        rw [hkp]
        nth_rw 2 [hp1]
        field_simp [hk_pos.ne']
      _ ≤ (k : ℝ) ^ p - ((k - 1 : ℕ) : ℝ) ^ p := hdiff
  calc
    ∑ k ∈ Finset.Icc (n + 1) N, ((k : ℝ) ^ (p + 1))⁻¹
        ≤ ∑ k ∈ Finset.Icc (n + 1) N, ((((k - 1 : ℕ) : ℝ) ^ p)⁻¹ - ((k : ℝ) ^ p)⁻¹) :=
      Finset.sum_le_sum hterm
    _ ≤ ((n : ℝ) ^ p)⁻¹ - ((N : ℝ) ^ p)⁻¹ := by
      clear hterm
      induction N, hnN using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsub : Finset.Icc (n + 1) (m + 1) = insert (m + 1) (Finset.Icc (n + 1) m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsub, Finset.sum_insert (fun h => by simp only [Finset.mem_Icc] at h; omega)]
        simp only [Nat.add_sub_cancel]
        linarith
    _ ≤ ((n : ℝ) ^ p)⁻¹ := by
      have hpos : (0 : ℝ) ≤ ((N : ℝ) ^ p)⁻¹ := by positivity
      linarith

private noncomputable def errTerm (K n : ℕ) : ℝ :=
  if n = 0 then 0 else
    (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant -
      ∑ m ∈ Finset.range K, seqC K m / (n : ℝ) ^ (m + 1)

private lemma harmonic_asymp_bound (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |errTerm K n| ≤ C / (n : ℝ) ^ (K + 1) := by
  have hC_each : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 →
      |x ^ (m + 1) * ((1 - x)⁻¹ ^ (m + 1) - 1) -
        ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K m j * x ^ j| ≤ C * x ^ (K + 2) :=
    invPow_tail_bound K hK
  choose Cfun hCnonneg hCbound using hC_each
  let Ctot : ℝ := 2 + ∑ i ∈ Finset.range K, |seqC K i| * Cfun i
  have hCtot : 0 ≤ Ctot := add_nonneg (by norm_num)
    (Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hCnonneg i)))
  refine ⟨Ctot, hCtot, fun n hn1 => ?_⟩
  have hstep : ∀ k : ℕ, 2 ≤ k → |errTerm K (k - 1) - errTerm K k| ≤ Ctot / (k : ℝ) ^ (K + 2) := by
    intro k hk2
    have hk_pos : (0 : ℝ) < k := by positivity
    have hkm1_ne : k - 1 ≠ 0 := by omega
    have hk_ne : k ≠ 0 := by omega
    have hkm1_nat : 0 < k - 1 := by omega
    have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast hkm1_nat
    have hx0 : 0 ≤ (k : ℝ)⁻¹ := by positivity
    have hx1 : (k : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hk_pos]
      have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hlog_eq : -Real.log (1 - (k : ℝ)⁻¹) - (k : ℝ)⁻¹ =
        Real.log k - Real.log ((k - 1 : ℕ) : ℝ) - (k : ℝ)⁻¹ := by
      have h1k : 1 - (k : ℝ)⁻¹ = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [hk_pos.ne']
      rw [h1k, Real.log_div hkm1_pos.ne' hk_pos.ne']
      ring
    have hpow_eq : ∀ i : ℕ, (((k - 1 : ℕ) : ℝ) ^ (i + 1))⁻¹ - ((k : ℝ) ^ (i + 1))⁻¹ =
        ((k : ℝ)⁻¹) ^ (i + 1) * ((1 - (k : ℝ)⁻¹)⁻¹ ^ (i + 1) - 1) := by
      intro i
      have h1k : 1 - (k : ℝ)⁻¹ = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [hk_pos.ne']
      rw [h1k, inv_div, div_pow, inv_pow]
      field_simp [hk_pos.ne', hkm1_pos.ne']
    have hlog_split : ∑ r ∈ Finset.range (K + 1), ((k : ℝ)⁻¹) ^ (r + 1) / (r + 1 : ℝ) =
        (k : ℝ)⁻¹ + ∑ m ∈ Finset.range K, (1 / (m + 2 : ℝ)) * ((k : ℝ)⁻¹) ^ (m + 2) := by
      rw [Finset.sum_range_succ']
      simp only [pow_one, Nat.cast_zero, zero_add, div_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      push_cast; ring
    have hdiff_eq : errTerm K (k - 1) - errTerm K k =
        (Real.log k - Real.log ((k - 1 : ℕ) : ℝ) - (k : ℝ)⁻¹) -
          ∑ i ∈ Finset.range K, seqC K i *
            ((((k - 1 : ℕ) : ℝ) ^ (i + 1))⁻¹ - ((k : ℝ) ^ (i + 1))⁻¹) := by
      simp only [errTerm, hkm1_ne, ↓reduceIte, hk_ne]
      have hk_succ : k = (k - 1) + 1 := by omega
      have hharm_k : harmonic k = harmonic (k - 1) + ((k : ℚ))⁻¹ := by
        nth_rw 1 [hk_succ]
        rw [harmonic_succ, ← hk_succ]
      rw [hharm_k]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hsub_term : ∀ i ∈ Finset.range K,
          seqC K i / ((k - 1 : ℕ) : ℝ) ^ (i + 1) - seqC K i / (k : ℝ) ^ (i + 1) =
            seqC K i * ((((k - 1 : ℕ) : ℝ) ^ (i + 1))⁻¹ - ((k : ℝ) ^ (i + 1))⁻¹) := by
        intro i _; ring
      calc
        (harmonic (k - 1) : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant -
              ∑ m ∈ Finset.range K, seqC K m / ((k - 1 : ℕ) : ℝ) ^ (m + 1) -
            ((harmonic (k - 1) : ℝ) + ((k : ℝ))⁻¹ - Real.log k - Real.eulerMascheroniConstant -
              ∑ m ∈ Finset.range K, seqC K m / (k : ℝ) ^ (m + 1))
            = (Real.log k - Real.log ((k - 1 : ℕ) : ℝ) - (k : ℝ)⁻¹) -
                (∑ i ∈ Finset.range K, seqC K i / ((k - 1 : ℕ) : ℝ) ^ (i + 1) -
                  ∑ i ∈ Finset.range K, seqC K i / (k : ℝ) ^ (i + 1)) := by ring
        _ = (Real.log k - Real.log ((k - 1 : ℕ) : ℝ) - (k : ℝ)⁻¹) -
              ∑ i ∈ Finset.range K, seqC K i *
                ((((k - 1 : ℕ) : ℝ) ^ (i + 1))⁻¹ - ((k : ℝ) ^ (i + 1))⁻¹) := by
          rw [← Finset.sum_sub_distrib]
          exact congrArg _ (Finset.sum_congr rfl hsub_term)
    have hcancel_poly : ∑ m ∈ Finset.range K, (1 / (m + 2 : ℝ)) * ((k : ℝ)⁻¹) ^ (m + 2) -
        ∑ i ∈ Finset.range K, seqC K i *
          ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K i j * ((k : ℝ)⁻¹) ^ j = 0 := by
      have hreidx : ∑ j ∈ Finset.Icc 2 (K + 1), (∑ i ∈ Finset.range K, seqC K i * coeffA K i j) *
          ((k : ℝ)⁻¹) ^ j =
          ∑ m ∈ Finset.range K, (∑ i ∈ Finset.range K, seqC K i * coeffA K i (m + 2)) *
            ((k : ℝ)⁻¹) ^ (m + 2) := by
        refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro m hm; refine ⟨m + 2, ?_, by omega⟩
          simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          have hj_eq : j - 2 + 2 = j := by omega
          rw [hj_eq]
      have hswap : ∑ i ∈ Finset.range K, seqC K i *
          ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K i j * ((k : ℝ)⁻¹) ^ j =
          ∑ j ∈ Finset.Icc 2 (K + 1), (∑ i ∈ Finset.range K, seqC K i * coeffA K i j) *
            ((k : ℝ)⁻¹) ^ j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hswap, hreidx, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero (fun m hm => ?_)
      simp only [Finset.mem_range] at hm
      rw [← sub_mul, seqC_cancel K hK hm, zero_mul]
    have hlog_rewrite : Real.log k - Real.log ((k - 1 : ℕ) : ℝ) - (k : ℝ)⁻¹ =
        (-Real.log (1 - (k : ℝ)⁻¹) - ∑ r ∈ Finset.range (K + 1), ((k : ℝ)⁻¹) ^ (r + 1) / (r + 1 : ℝ)) +
          ∑ m ∈ Finset.range K, (1 / (m + 2 : ℝ)) * ((k : ℝ)⁻¹) ^ (m + 2) := by
      rw [← hlog_eq, hlog_split]
      ring
    rw [hdiff_eq, hlog_rewrite]
    have hcomb : ((-Real.log (1 - (k : ℝ)⁻¹) -
          ∑ r ∈ Finset.range (K + 1), ((k : ℝ)⁻¹) ^ (r + 1) / (r + 1 : ℝ)) +
          ∑ m ∈ Finset.range K, (1 / (m + 2 : ℝ)) * ((k : ℝ)⁻¹) ^ (m + 2)) -
        ∑ i ∈ Finset.range K, seqC K i *
          ((((k - 1 : ℕ) : ℝ) ^ (i + 1))⁻¹ - ((k : ℝ) ^ (i + 1))⁻¹) =
        (-Real.log (1 - (k : ℝ)⁻¹) -
          ∑ r ∈ Finset.range (K + 1), ((k : ℝ)⁻¹) ^ (r + 1) / (r + 1 : ℝ)) -
          ∑ i ∈ Finset.range K, seqC K i *
            (((k : ℝ)⁻¹) ^ (i + 1) * ((1 - (k : ℝ)⁻¹)⁻¹ ^ (i + 1) - 1) -
              ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K i j * ((k : ℝ)⁻¹) ^ j) := by
      have h1 : ∀ i, (((k - 1 : ℕ) : ℝ) ^ (i + 1))⁻¹ - ((k : ℝ) ^ (i + 1))⁻¹ =
          ((k : ℝ)⁻¹) ^ (i + 1) * ((1 - (k : ℝ)⁻¹)⁻¹ ^ (i + 1) - 1) := by
        intro i
        have h1k : 1 - (k : ℝ)⁻¹ = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hk_pos.ne']
        rw [h1k, inv_div, div_pow, inv_pow]
        field_simp [hk_pos.ne', hkm1_pos.ne']
      simp_rw [h1]
      have hsub_sum : ∑ i ∈ Finset.range K, seqC K i *
            (((k : ℝ)⁻¹) ^ (i + 1) * ((1 - (k : ℝ)⁻¹)⁻¹ ^ (i + 1) - 1) -
              ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K i j * ((k : ℝ)⁻¹) ^ j) =
          ∑ i ∈ Finset.range K, seqC K i *
            (((k : ℝ)⁻¹) ^ (i + 1) * ((1 - (k : ℝ)⁻¹)⁻¹ ^ (i + 1) - 1)) -
          ∑ i ∈ Finset.range K, seqC K i *
            ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K i j * ((k : ℝ)⁻¹) ^ j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsub_sum]
      linarith [hcancel_poly]
    rw [hcomb]
    have hlog_le := logTail_bound K hx0 hx1
    calc
      |(-Real.log (1 - (k : ℝ)⁻¹) -
          ∑ r ∈ Finset.range (K + 1), ((k : ℝ)⁻¹) ^ (r + 1) / (r + 1 : ℝ)) -
          ∑ i ∈ Finset.range K, seqC K i *
            (((k : ℝ)⁻¹) ^ (i + 1) * ((1 - (k : ℝ)⁻¹)⁻¹ ^ (i + 1) - 1) -
              ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K i j * ((k : ℝ)⁻¹) ^ j)|
          ≤ |-Real.log (1 - (k : ℝ)⁻¹) -
              ∑ r ∈ Finset.range (K + 1), ((k : ℝ)⁻¹) ^ (r + 1) / (r + 1 : ℝ)| +
            |∑ i ∈ Finset.range K, seqC K i *
              (((k : ℝ)⁻¹) ^ (i + 1) * ((1 - (k : ℝ)⁻¹)⁻¹ ^ (i + 1) - 1) -
                ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K i j * ((k : ℝ)⁻¹) ^ j)| :=
        abs_sub _ _
      _ ≤ 2 * ((k : ℝ)⁻¹) ^ (K + 2) +
          ∑ i ∈ Finset.range K, |seqC K i| * (Cfun i * ((k : ℝ)⁻¹) ^ (K + 2)) := by
        gcongr
        calc
          |∑ i ∈ Finset.range K, seqC K i *
              (((k : ℝ)⁻¹) ^ (i + 1) * ((1 - (k : ℝ)⁻¹)⁻¹ ^ (i + 1) - 1) -
                ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K i j * ((k : ℝ)⁻¹) ^ j)|
              ≤ ∑ i ∈ Finset.range K, |seqC K i *
                  (((k : ℝ)⁻¹) ^ (i + 1) * ((1 - (k : ℝ)⁻¹)⁻¹ ^ (i + 1) - 1) -
                    ∑ j ∈ Finset.Icc 2 (K + 1), coeffA K i j * ((k : ℝ)⁻¹) ^ j)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range K, |seqC K i| * (Cfun i * ((k : ℝ)⁻¹) ^ (K + 2)) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hCbound i hx0 hx1) (abs_nonneg _)
      _ = Ctot / (k : ℝ) ^ (K + 2) := by
        have hsum_mul : ∑ i ∈ Finset.range K, |seqC K i| * (Cfun i * ((k : ℝ)⁻¹) ^ (K + 2)) =
            (∑ i ∈ Finset.range K, |seqC K i| * Cfun i) * ((k : ℝ)⁻¹) ^ (K + 2) := by
          simp_rw [← mul_assoc]; rw [← Finset.sum_mul]
        rw [hsum_mul, div_eq_mul_inv, inv_pow]
        dsimp [Ctot]
        ring
  have hdiff_N : ∀ N : ℕ, n ≤ N →
      |errTerm K n - errTerm K N| ≤ Ctot / (n : ℝ) ^ (K + 1) := by
    intro N hnN
    have htele : errTerm K n - errTerm K N =
        ∑ k ∈ Finset.Icc (n + 1) N, (errTerm K (k - 1) - errTerm K k) := by
      clear hstep
      induction N, hnN using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hsub : Finset.Icc (n + 1) (m + 1) = insert (m + 1) (Finset.Icc (n + 1) m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsub, Finset.sum_insert (fun h => by simp only [Finset.mem_Icc] at h; omega)]
        simp only [Nat.add_sub_cancel]
        linarith
    rw [htele]
    calc
      |∑ k ∈ Finset.Icc (n + 1) N, (errTerm K (k - 1) - errTerm K k)|
          ≤ ∑ k ∈ Finset.Icc (n + 1) N, |errTerm K (k - 1) - errTerm K k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc (n + 1) N, Ctot * ((k : ℝ) ^ (K + 2))⁻¹ := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        simp only [Finset.mem_Icc] at hk
        simpa [div_eq_mul_inv] using hstep k (by omega)
      _ = Ctot * ∑ k ∈ Finset.Icc (n + 1) N, ((k : ℝ) ^ (K + 2))⁻¹ := by
        rw [← Finset.mul_sum]
      _ ≤ Ctot * ((n : ℝ) ^ (K + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_inv_pow_ge_sub_tail (K + 1) (by omega) n N hn1 hnN)
          hCtot
      _ = Ctot / (n : ℝ) ^ (K + 1) := by rw [div_eq_mul_inv]
  have htend_err : Filter.Tendsto (errTerm K) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun N : ℕ => (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant)
        Filter.atTop (nhds 0) := by
      simpa [sub_self] using Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
    have hsum_tend : Filter.Tendsto
        (fun N : ℕ => ∑ m ∈ Finset.range K, seqC K m / (N : ℝ) ^ (m + 1))
        Filter.atTop (nhds 0) := by
      have hzero : (0 : ℝ) = ∑ _ ∈ Finset.range K, (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_finsetSum _ (fun m _ => ?_)
      exact tendsto_const_nhds.div_atTop
        ((Filter.tendsto_pow_atTop (by omega : m + 1 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hsub := h0.sub hsum_tend
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    simp [errTerm, show N ≠ 0 by omega]
  have htend_abs : Filter.Tendsto (fun N => |errTerm K n - errTerm K N|)
      Filter.atTop (nhds |errTerm K n - 0|) :=
    ((tendsto_const_nhds.sub htend_err).abs)
  rw [sub_zero] at htend_abs
  exact le_of_tendsto htend_abs (Filter.eventually_atTop.mpr ⟨n, hdiff_N⟩)

private lemma differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  unfold Complex.Gammaℝ
  apply DifferentiableAt.mul
  · apply DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2)
    exact Or.inl (by exact_mod_cast Real.pi_ne_zero)
  · refine (Complex.differentiableAt_Gamma (s / 2) ?_).comp s (differentiableAt_id.div_const 2)
    intro m hm
    have hre : (s / 2).re = (-(m : ℂ)).re := congrArg Complex.re hm
    simp only [div_ofNat_re, neg_re, natCast_re] at hre
    linarith

private lemma riemannZeta_eq_add_one_div (s : ℂ) (hs : s ≠ 0) (hs1 : s ≠ 1) :
    riemannZeta s =
      (completedRiemannZeta₀ s - 1 / s) / Complex.Gammaℝ s +
        dslope (fun z => (Complex.Gammaℝ z)⁻¹) 1 s +
        (s - 1)⁻¹ := by
  rw [riemannZeta_def_of_ne_zero hs, completedRiemannZeta_eq]
  have h1 : dslope (fun z => (Complex.Gammaℝ z)⁻¹) 1 s =
      ((Complex.Gammaℝ s)⁻¹ - (Complex.Gammaℝ 1)⁻¹) / (s - 1) := by
    rw [dslope_of_ne _ hs1, slope_def_field, Complex.Gammaℝ_one, inv_one]
  rw [h1, Complex.Gammaℝ_one, inv_one]
  have hsub : 1 / (1 - s) = -(s - 1)⁻¹ := by
    rw [one_div, ← neg_sub s 1, inv_neg]
  rw [hsub]
  ring

private lemma riemannZeta_sub_pole_analyticAt_one :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 1 ∧
      ∀ᶠ s in nhdsWithin 1 {1}ᶜ, riemannZeta s = r s + (s - 1)⁻¹ := by
  let r : ℂ → ℂ := fun s =>
    (completedRiemannZeta₀ s - 1 / s) / Complex.Gammaℝ s +
      dslope (fun z => (Complex.Gammaℝ z)⁻¹) 1 s
  refine ⟨r, ?_, ?_⟩
  · have hball : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (1 : ℂ) :=
      Metric.ball_mem_nhds 1 (by norm_num)
    have hre_pos : ∀ s ∈ Metric.ball (1 : ℂ) (1 / 2), 0 < s.re := by
      intro s hs
      have := (Complex.abs_re_le_norm (s - 1)).trans_lt (mem_ball_iff_norm.mp hs)
      simp only [sub_re, one_re] at this
      linarith [abs_lt.mp this]
    have hne0 : ∀ s ∈ Metric.ball (1 : ℂ) (1 / 2), s ≠ 0 := fun s hs => by
      intro h0; have := hre_pos s hs; rw [h0] at this; simp at this
    have hdiff_inv : DifferentiableOn ℂ (fun z => (Complex.Gammaℝ z)⁻¹) (Metric.ball 1 (1 / 2)) :=
      fun s hs => ((differentiableAt_Gammaℝ_of_re_pos (hre_pos s hs)).inv
        (Complex.Gammaℝ_ne_zero_of_re_pos (hre_pos s hs))).differentiableWithinAt
    have hdiff_dslope : DifferentiableOn ℂ (dslope (fun z => (Complex.Gammaℝ z)⁻¹) 1)
        (Metric.ball 1 (1 / 2)) :=
      (Complex.differentiableOn_dslope hball).mpr hdiff_inv
    have hdiff_r : DifferentiableOn ℂ r (Metric.ball 1 (1 / 2)) := by
      intro s hs
      refine DifferentiableWithinAt.add ?_ (hdiff_dslope s hs)
      refine DifferentiableWithinAt.div ?_
        (differentiableAt_Gammaℝ_of_re_pos (hre_pos s hs)).differentiableWithinAt
        (Complex.Gammaℝ_ne_zero_of_re_pos (hre_pos s hs))
      exact ((differentiable_completedZeta₀ s).sub
        ((differentiableAt_const 1).div differentiableAt_id (hne0 s hs))).differentiableWithinAt
    exact (hdiff_r.analyticOnNhd Metric.isOpen_ball) 1 (Metric.mem_ball_self (by norm_num))
  · filter_upwards [eventually_nhdsWithin_of_forall (fun _ hs => hs),
      (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono
        nhdsWithin_le_nhds] with s hs1 hball
    have hs0 : s ≠ 0 := by
      intro h0
      have := mem_ball_iff_norm.mp hball
      rw [h0] at this; norm_num at this
    exact riemannZeta_eq_add_one_div s hs0 hs1

private lemma analyticOnNhd_riemannZeta_compl :
    AnalyticOnNhd ℂ riemannZeta {1}ᶜ := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

private lemma meromorphicOn_riemannZeta : MeromorphicOn riemannZeta Set.univ := by
  intro s _
  by_cases hs : s = 1
  · subst hs
    obtain ⟨r, hr_ana, hev⟩ := riemannZeta_sub_pole_analyticAt_one
    have hm : MeromorphicAt (fun z => r z + (z - 1)⁻¹) 1 :=
      hr_ana.meromorphicAt.add
        ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv)
    exact hm.congr (hev.mono (fun _ h => h.symm))
  · exact (analyticOnNhd_riemannZeta_compl s hs).meromorphicAt

private lemma meromorphicOn_deriv_riemannZeta :
    MeromorphicOn (deriv riemannZeta) Set.univ :=
  meromorphicOn_riemannZeta.deriv

private lemma deriv_riemannZeta_eq_neg_tsum {s : ℂ} (hs : 1 < s.re) :
    deriv riemannZeta s = -∑' n : ℕ, (Real.log n : ℂ) / (n : ℂ) ^ s := by
  have hev : LSeries 1 =ᶠ[nhds s] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.eventually_mem hs] with z hz
    exact LSeries_one_eq_riemannZeta hz
  have hderiv_eq : deriv riemannZeta s = deriv (LSeries 1) s := hev.deriv_eq.symm
  rw [hderiv_eq, LSeries_deriv (by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hs)]
  congr 1
  unfold LSeries LSeries.logMul
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, mul_one]
    have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
    rw [hlog]

private noncomputable def remSeries (K : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (errTerm K n : ℂ) / (n : ℂ) ^ s

private lemma remSeries_summable (K : ℕ) (hK : 1 ≤ K) {s : ℂ} (hs : -(K : ℝ) < s.re) :
    Summable (fun n : ℕ => (errTerm K n : ℂ) / (n : ℂ) ^ s) := by
  obtain ⟨C, hC0, hC⟩ := harmonic_asymp_bound K hK
  have hp : 1 < (K + 1 : ℝ) + s.re := by linarith
  have hmaj : Summable (fun n : ℕ => C * ((n : ℝ) ^ ((K + 1 : ℝ) + s.re))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp).mul_left C
  refine Summable.of_norm_bounded hmaj ?_
  intro n
  by_cases hn : n = 0
  · subst hn; simp [errTerm]; positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hn1]
    have h1 := hC n hn1
    have hpow_pos : 0 < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn_pos s.re
    have hadd : (n : ℝ) ^ ((K + 1 : ℝ) + s.re) = (n : ℝ) ^ (K + 1) * (n : ℝ) ^ s.re := by
      rw [Real.rpow_add hn_pos]
      norm_cast
    calc
      |errTerm K n| / (n : ℝ) ^ s.re
          ≤ (C / (n : ℝ) ^ (K + 1)) / (n : ℝ) ^ s.re :=
        div_le_div_of_nonneg_right h1 hpow_pos.le
      _ = C * ((n : ℝ) ^ ((K + 1 : ℝ) + s.re))⁻¹ := by
        rw [hadd]
        have ha : (0 : ℝ) < (n : ℝ) ^ (K + 1) := by positivity
        field_simp

private lemma analyticOnNhd_remSeries (K : ℕ) (hK : 1 ≤ K) :
    AnalyticOnNhd ℂ (remSeries K) {s : ℂ | -(K : ℝ) < s.re} := by
  have hopen : IsOpen {s : ℂ | -(K : ℝ) < s.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s hs
  have hs_re : -(K : ℝ) < s.re := hs
  obtain ⟨C, hC0, hC⟩ := harmonic_asymp_bound K hK
  set σ : ℝ := (-(K : ℝ) + s.re) / 2 with hσ_def
  have hσ_gt : -(K : ℝ) < σ := by linarith [hσ_def, hs_re]
  have hσ_lt : σ < s.re := by linarith [hσ_def, hs_re]
  let U : Set ℂ := {z : ℂ | σ < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hsU : s ∈ U := hσ_lt
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else C * ((n : ℝ) ^ ((K + 1 : ℝ) + σ))⁻¹
  have hu : Summable u := by
    have hp : 1 < (K + 1 : ℝ) + σ := by linarith
    have hm : Summable (fun n : ℕ => C * ((n : ℝ) ^ ((K + 1 : ℝ) + σ))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr hp).mul_left C
    refine Summable.of_nonneg_of_le (fun n => by dsimp [u]; split_ifs <;> positivity)
      (fun n => by dsimp [u]; split_ifs <;> [positivity; exact le_rfl]) hm
  have hdiffU : DifferentiableOn ℂ (remSeries K) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu ?_ hU_open ?_
    · intro n z hz
      by_cases hn : n = 0
      · subst hn; simp [errTerm]; exact differentiableWithinAt_const 0
      · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        exact ((differentiableAt_const _).div
          ((differentiableAt_id.const_cpow (Or.inl hn_ne)))
          (Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))).differentiableWithinAt
    · intro n z hz
      by_cases hn : n = 0
      · subst hn; simp [errTerm, u]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hn_pos : (0 : ℝ) < n := by positivity
        simp only [u, hn, ↓reduceIte]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hn1]
        have h1 := hC n hn1
        have hpow_le : (n : ℝ) ^ σ ≤ (n : ℝ) ^ z.re :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (le_of_lt hz)
        have hpow_pos : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hn_pos σ
        have hadd : (n : ℝ) ^ ((K + 1 : ℝ) + σ) = (n : ℝ) ^ (K + 1) * (n : ℝ) ^ σ := by
          rw [Real.rpow_add hn_pos]
          norm_cast
        calc
          |errTerm K n| / (n : ℝ) ^ z.re
              ≤ (C / (n : ℝ) ^ (K + 1)) / (n : ℝ) ^ σ := by gcongr
          _ = C * ((n : ℝ) ^ ((K + 1 : ℝ) + σ))⁻¹ := by
            rw [hadd]
            have ha : (0 : ℝ) < (n : ℝ) ^ (K + 1) := by positivity
            field_simp
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hsU)).differentiableWithinAt

private noncomputable def G_half (K : ℕ) (s : ℂ) : ℂ :=
  -deriv riemannZeta s + (Real.eulerMascheroniConstant : ℂ) * riemannZeta s +
    (∑ m ∈ Finset.range K, (seqC K m : ℂ) * riemannZeta (s + (m + 1 : ℂ))) +
    remSeries K s

private lemma G_half_eq_F (K : ℕ) (hK : 1 ≤ K) {s : ℂ} (hs : 1 < s.re) :
    G_half K s = ∑' n : ℕ, (harmonic n : ℂ) / (n : ℂ) ^ s := by
  have hs_harm : Summable (fun n : ℕ => (harmonic n : ℂ) / (n : ℂ) ^ s) :=
    (summable_harmonic_iff s).mpr hs
  have hs_zeta : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) := by
    refine (LSeriesSummable_one_iff.mpr hs).congr (fun n => ?_)
    by_cases hn : n = 0
    · subst hn
      have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
      simp [Complex.zero_cpow hs0]
    · simp [LSeries.term_of_ne_zero hn]
  have hs_log : Summable (fun n : ℕ => (Real.log n : ℂ) / (n : ℂ) ^ s) := by
    have hd : LSeries.abscissaOfAbsConv 1 < (s.re : EReal) := by
      rw [LSeries.abscissaOfAbsConv_one]
      exact EReal.coe_lt_coe_iff.mpr hs
    have hlog := LSeriesSummable_logMul_of_lt_re hd
    refine Summable.congr hlog (fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [LSeries.term_of_ne_zero hn, LSeries.logMul, Pi.one_apply, mul_one]
      have hlg : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
      rw [hlg]
  have hs_shift : ∀ m : ℕ, Summable (fun n : ℕ => (seqC K m : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ))) := by
    intro m
    have hre : 1 < (s + (m + 1 : ℂ)).re := by
      simp only [add_re, natCast_re, one_re]; linarith
    have hsm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ))) := by
      refine (LSeriesSummable_one_iff.mpr hre).congr (fun n => ?_)
      by_cases hn : n = 0
      · subst hn
        have hsm0 : s + (m + 1 : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h
          simp only [add_re, natCast_re, one_re, zero_re] at this; linarith
        simp [Complex.zero_cpow hsm0]
      · simp [LSeries.term_of_ne_zero hn]
    simpa [div_eq_mul_inv] using hsm.mul_left (seqC K m : ℂ)
  have hs_rem : Summable (fun n : ℕ => (errTerm K n : ℂ) / (n : ℂ) ^ s) :=
    remSeries_summable K hK (by linarith)
  have hzeta_eq : riemannZeta s = ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
  have hzeta_shift : ∀ m : ℕ, riemannZeta (s + (m + 1 : ℂ)) =
      ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ)) := fun m =>
    zeta_eq_tsum_one_div_nat_cpow (by simp only [add_re, natCast_re, one_re]; linarith)
  rw [G_half, deriv_riemannZeta_eq_neg_tsum hs, neg_neg, hzeta_eq]
  simp_rw [hzeta_shift, remSeries]
  have hγ : (Real.eulerMascheroniConstant : ℂ) * ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s =
      ∑' n : ℕ, (if n = 0 then 0 else (Real.eulerMascheroniConstant : ℂ) / (n : ℂ) ^ s) := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    by_cases hn : n = 0
    · subst hn
      have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
      simp [Complex.zero_cpow hs0]
    · simp [hn, div_eq_mul_inv]
  have hlog' : ∑' n : ℕ, (Real.log n : ℂ) / (n : ℂ) ^ s =
      ∑' n : ℕ, (if n = 0 then 0 else (Real.log n : ℂ) / (n : ℂ) ^ s) := by
    refine tsum_congr (fun n => ?_)
    by_cases hn : n = 0 <;> simp [hn]
  have hshift_sum : ∑ m ∈ Finset.range K, (seqC K m : ℂ) *
      ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ)) =
      ∑' n : ℕ, (if n = 0 then 0 else
        ∑ m ∈ Finset.range K, (seqC K m : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ))) := by
    have hterm_eq : ∀ m, (seqC K m : ℂ) * ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ)) =
        ∑' n : ℕ, (if n = 0 then 0 else (seqC K m : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ))) := by
      intro m
      rw [← tsum_mul_left]
      refine tsum_congr (fun n => ?_)
      by_cases hn : n = 0
      · subst hn
        have hsm0 : s + (m + 1 : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h
          simp only [add_re, natCast_re, one_re, zero_re] at this; linarith
        simp [Complex.zero_cpow hsm0]
      · simp [hn, div_eq_mul_inv]
    simp_rw [hterm_eq]
    rw [← Summable.tsum_finsetSum ?_]
    · refine tsum_congr (fun n => ?_)
      by_cases hn : n = 0 <;> simp [hn]
    · intro m _
      refine Summable.congr (hs_shift m) (fun n => ?_)
      by_cases hn : n = 0
      · subst hn
        have hsm0 : s + (m + 1 : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h
          simp only [add_re, natCast_re, one_re, zero_re] at this; linarith
        simp [Complex.zero_cpow hsm0]
      · simp [hn]
  rw [hγ, hlog', hshift_sum]
  have hs1 : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else (Real.log n : ℂ) / (n : ℂ) ^ s) :=
    hs_log.congr (fun n => by by_cases hn : n = 0 <;> simp [hn])
  have hs2 : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
      (Real.eulerMascheroniConstant : ℂ) / (n : ℂ) ^ s) := by
    refine (hs_zeta.mul_left (Real.eulerMascheroniConstant : ℂ)).congr (fun n => ?_)
    by_cases hn : n = 0
    · subst hn
      have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
      simp [Complex.zero_cpow hs0]
    · simp [hn, div_eq_mul_inv]
  have hs3 : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else
      ∑ m ∈ Finset.range K, (seqC K m : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ))) := by
    have hsum_s : ∀ S : Finset ℕ,
        Summable (fun n : ℕ => ∑ m ∈ S, (seqC K m : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ))) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hs_shift a).add ih
    refine (hsum_s (Finset.range K)).congr (fun n => ?_)
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      have hsm0 : s + (m + 1 : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h
        simp only [add_re, natCast_re, one_re, zero_re] at this; linarith
      simp [Complex.zero_cpow hsm0]
    · simp [hn]
  rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3, ← ((hs1.add hs2).add hs3).tsum_add hs_rem]
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp [errTerm]
  · have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [hn, ↓reduceIte, errTerm]
    push_cast
    have hdiv_pow : ∀ m : ℕ, (seqC K m : ℂ) / (n : ℂ) ^ (s + (m + 1 : ℂ)) =
        ((seqC K m : ℂ) / (n : ℂ) ^ (m + 1)) / (n : ℂ) ^ s := by
      intro m
      rw [Complex.cpow_add _ _ hn_ne, Complex.cpow_add _ _ hn_ne,
        Complex.cpow_natCast, Complex.cpow_one]
      ring
    simp_rw [hdiv_pow, ← Finset.sum_div]
    ring

private lemma analyticOnNhd_G_half (K : ℕ) (hK : 1 ≤ K) :
    AnalyticOnNhd ℂ (G_half K)
      ({s : ℂ | -(K : ℝ) < s.re} ∩ {s : ℂ | ∀ m : ℕ, s ≠ 1 - (m : ℂ)}) := by
  intro s hs
  have hs_re : -(K : ℝ) < s.re := hs.1
  have hs_ne : ∀ m : ℕ, s ≠ 1 - (m : ℂ) := hs.2
  have hs1 : s ≠ 1 := by simpa using hs_ne 0
  have h1 : AnalyticAt ℂ (fun z => -deriv riemannZeta z) s := by
    exact (analyticOnNhd_riemannZeta_compl s hs1).deriv.neg
  have h2 : AnalyticAt ℂ (fun z => (Real.eulerMascheroniConstant : ℂ) * riemannZeta z) s :=
    analyticAt_const.mul (analyticOnNhd_riemannZeta_compl s hs1)
  have h3 : AnalyticAt ℂ
      (fun z => ∑ m ∈ Finset.range K, (seqC K m : ℂ) * riemannZeta (z + (m + 1 : ℂ))) s := by
    refine Finset.analyticAt_fun_sum _ (fun m _ => ?_)
    refine analyticAt_const.mul ?_
    have hsm : s + (m + 1 : ℂ) ≠ 1 := by
      intro h; apply hs_ne (m + 1)
      push_cast; linear_combination h
    exact AnalyticAt.comp (g := riemannZeta) (f := fun z : ℂ => z + (m + 1 : ℂ))
      (analyticOnNhd_riemannZeta_compl (s + (m + 1 : ℂ)) hsm)
      (analyticAt_id.fun_add analyticAt_const)
  have h4 : AnalyticAt ℂ (remSeries K) s := analyticOnNhd_remSeries K hK s hs_re
  exact ((h1.add h2).add h3).add h4

private lemma meromorphicOn_G_half (K : ℕ) (hK : 1 ≤ K) :
    MeromorphicOn (G_half K) {s : ℂ | -(K : ℝ) < s.re} := by
  intro s hs
  have h1 : MeromorphicAt (fun z => -deriv riemannZeta z) s :=
    (meromorphicOn_deriv_riemannZeta s (Set.mem_univ s)).neg
  have h2 : MeromorphicAt (fun z => (Real.eulerMascheroniConstant : ℂ) * riemannZeta z) s :=
    analyticAt_const.meromorphicAt.mul (meromorphicOn_riemannZeta s (Set.mem_univ s))
  have h3 : MeromorphicAt
      (fun z => ∑ m ∈ Finset.range K, (seqC K m : ℂ) * riemannZeta (z + (m + 1 : ℂ))) s := by
    refine MeromorphicAt.fun_sum (fun m _ => ?_)
    refine analyticAt_const.meromorphicAt.mul ?_
    exact MeromorphicAt.comp_analyticAt (f := riemannZeta) (g := fun z : ℂ => z + (m + 1 : ℂ))
      (meromorphicOn_riemannZeta (s + (m + 1 : ℂ)) (Set.mem_univ _))
      (analyticAt_id.fun_add analyticAt_const)
  have h4 : MeromorphicAt (remSeries K) s :=
    (analyticOnNhd_remSeries K hK s hs).meromorphicAt
  exact ((h1.add h2).add h3).add h4

private lemma isPreconnected_halfPlane_diff (K : ℕ) :
    IsPreconnected ({s : ℂ | -(K : ℝ) < s.re} ∩ {s : ℂ | ∀ m : ℕ, s ≠ 1 - (m : ℂ)}) := by
  let U : Set ℂ := {s : ℂ | -(K : ℝ) < s.re} ∩ {s : ℂ | ∀ m : ℕ, s ≠ 1 - (m : ℂ)}
  have h2I : (2 + I : ℂ) ∈ U := by
    refine ⟨by simp; linarith, fun m hm => ?_⟩
    have := congrArg Complex.im hm
    simp at this
  have hpath : IsPathConnected U := by
    refine ⟨2 + I, h2I, fun z hz => ?_⟩
    have hline_pos : ∀ w ∈ U, 0 < w.im → JoinedIn U w (2 + I) := by
      intro w hw hwim
      refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • w + (t : ℝ) • (2 + I), by continuity⟩,
        by simp, by simp⟩, fun t => ?_⟩
      rcases t with ⟨t, ht0, ht1⟩
      have hre : -(K : ℝ) < ((1 - t) • w + t • (2 + I)).re := by
        simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          I_re, add_zero]
        have h2 : ((2 : ℂ)).re = 2 := by simp
        rw [h2]
        have hwre : -(K : ℝ) < w.re := hw.1
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        by_cases ht : t = 1
        · subst ht; linarith
        · have hpos : 0 < (1 - t) * (w.re + K) :=
            mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) (by linarith)
          have hnonneg : 0 ≤ t * (2 + K) := mul_nonneg ht0 (by linarith)
          linarith
      have him : 0 < ((1 - t) • w + t • (2 + I)).im := by
        simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_im]
        have h2 : ((2 : ℂ)).im = 0 := by simp
        rw [h2, zero_add, mul_one]
        by_cases ht : t = 1
        · subst ht; linarith
        · have hpos : 0 < (1 - t) * w.im :=
            mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) hwim
          linarith
      refine ⟨hre, fun m hm => ?_⟩
      have him0 := congrArg Complex.im hm
      change ((1 - t) • w + t • (2 + I)).im = (1 - (m : ℂ)).im at him0
      simp only [sub_im, one_im, natCast_im, sub_self] at him0
      linarith
    have hline_neg : ∀ w ∈ U, w.im < 0 → JoinedIn U w (2 - I) := by
      intro w hw hwim
      refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • w + (t : ℝ) • (2 - I), by continuity⟩,
        by simp, by simp⟩, fun t => ?_⟩
      rcases t with ⟨t, ht0, ht1⟩
      have hre : -(K : ℝ) < ((1 - t) • w + t • (2 - I)).re := by
        simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
          sub_re, I_re]
        have h2 : ((2 : ℂ)).re = 2 := by simp
        rw [h2]
        have hwre : -(K : ℝ) < w.re := hw.1
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        by_cases ht : t = 1
        · subst ht; linarith
        · have hpos : 0 < (1 - t) * (w.re + K) :=
            mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) (by linarith)
          have hnonneg : 0 ≤ t * (2 + K) := mul_nonneg ht0 (by linarith)
          linarith
      have him : ((1 - t) • w + t • (2 - I)).im < 0 := by
        simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
          sub_im, I_im]
        have h2 : ((2 : ℂ)).im = 0 := by simp
        rw [h2, zero_sub, mul_neg, mul_one]
        by_cases ht : t = 1
        · subst ht; linarith
        · have hneg : (1 - t) * w.im < 0 :=
            mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) hwim
          linarith
      refine ⟨hre, fun m hm => ?_⟩
      have him0 := congrArg Complex.im hm
      change ((1 - t) • w + t • (2 - I)).im = (1 - (m : ℂ)).im at him0
      simp only [sub_im, one_im, natCast_im, sub_self] at him0
      linarith
    have hbridge : JoinedIn U (2 - I) (2 + I) := by
      refine ⟨⟨⟨fun t => 2 + ((2 * (t : ℝ) - 1 : ℝ) : ℂ) * I, by continuity⟩,
        by simp; ring, by simp; ring⟩, fun t => ?_⟩
      refine ⟨by simp; linarith, fun m hm => ?_⟩
      have hre0 := congrArg Complex.re hm
      change (2 + ((2 * (t : ℝ) - 1 : ℝ) : ℂ) * I).re = (1 - (m : ℂ)).re at hre0
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        sub_re, one_re, natCast_re] at hre0
      have h2 : ((2 : ℂ)).re = 2 := by simp
      rw [h2] at hre0
      have hm0 : (0 : ℝ) ≤ m := by positivity
      linarith
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · exact (hline_neg z hz hlt).trans hbridge |>.symm
    · have hzI : z + I ∈ U := by
        refine ⟨by simpa using hz.1, fun m hm => ?_⟩
        have := congrArg Complex.im hm
        simp [heq] at this
      have hj1 : JoinedIn U z (z + I) := by
        refine ⟨⟨⟨fun t => z + (t : ℝ) * I, by continuity⟩, by simp, by simp⟩, fun t => ?_⟩
        rcases t with ⟨t, ht0, ht1⟩
        refine ⟨by simpa using hz.1, fun m hm => ?_⟩
        have him := congrArg Complex.im hm
        change (z + (t : ℝ) * I).im = (1 - (m : ℂ)).im at him
        simp [heq] at him
        subst him
        change z + ((0 : ℝ) : ℂ) * I = 1 - (m : ℂ) at hm
        simp only [ofReal_zero, zero_mul, add_zero] at hm
        exact hz.2 m hm
      exact ((hj1.trans (hline_pos (z + I) hzI (by simp [heq])))).symm
    · exact (hline_pos z hz hgt).symm
  exact hpath.isConnected.isPreconnected

private lemma G_half_eqOn (K₁ K₂ : ℕ) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hK : K₁ ≤ K₂) :
    Set.EqOn (G_half K₁) (G_half K₂)
      ({s : ℂ | -(K₁ : ℝ) < s.re} ∩ {s : ℂ | ∀ m : ℕ, s ≠ 1 - (m : ℂ)}) := by
  let U : Set ℂ := {s : ℂ | -(K₁ : ℝ) < s.re} ∩ {s : ℂ | ∀ m : ℕ, s ≠ 1 - (m : ℂ)}
  have hana1 : AnalyticOnNhd ℂ (G_half K₁) U := analyticOnNhd_G_half K₁ hK₁
  have hana2 : AnalyticOnNhd ℂ (G_half K₂) U :=
    (analyticOnNhd_G_half K₂ hK₂).mono (fun s hs =>
      ⟨lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr hK : (K₁ : ℝ) ≤ K₂)) hs.1, hs.2⟩)
  have hz0 : (2 + I : ℂ) ∈ U := by
    refine ⟨by simp; linarith, fun m hm => ?_⟩
    have := congrArg Complex.im hm; simp at this
  have hev : G_half K₁ =ᶠ[nhds (2 + I)] G_half K₂ := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.eventually_mem (by simp : (1 : ℝ) < (2 + I : ℂ).re)] with s hs
    rw [G_half_eq_F K₁ hK₁ hs, G_half_eq_F K₂ hK₂ hs]
  exact hana1.eqOn_of_preconnected_of_eventuallyEq hana2 (isPreconnected_halfPlane_diff K₁) hz0 hev

private noncomputable def idxOf (s : ℂ) : ℕ :=
  max 1 (Nat.ceil (2 - s.re))

private noncomputable def G_ext (s : ℂ) : ℂ :=
  G_half (idxOf s) s

private lemma G_ext_eqOn_ball (s₀ : ℂ) :
    let K := max 1 (Nat.ceil (3 - s₀.re))
    ∀ s ∈ Metric.ball s₀ (1 / 2), (∀ m : ℕ, s ≠ 1 - (m : ℂ)) →
      G_ext s = G_half K s := by
  intro K s hs hne
  have hre : s₀.re - 1 / 2 < s.re := by
    have := (Complex.abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.mp hs)
    simp only [sub_re] at this
    linarith [abs_lt.mp this]
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKs : -(K : ℝ) < s.re := by
    have hk : 3 - s₀.re ≤ K :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (3 - s₀.re)))
    linarith
  have hi1 : 1 ≤ idxOf s := le_max_left _ _
  have his : -(idxOf s : ℝ) < s.re := by
    have hi : 2 - s.re ≤ idxOf s :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 - s.re)))
    linarith
  rcases le_total (idxOf s) K with hle | hle
  · exact G_half_eqOn (idxOf s) K hi1 hK1 hle ⟨his, hne⟩
  · exact (G_half_eqOn K (idxOf s) hK1 hi1 hle ⟨hKs, hne⟩).symm

private lemma poles_compl_nhdsWithin (s₀ : ℂ) :
    ∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, ∀ m : ℕ, s ≠ 1 - (m : ℂ) := by
  let N : ℕ := Nat.ceil (2 + ‖s₀‖)
  let U : Set ℂ := Metric.ball s₀ (1 / 2) ∩
    ⋂ m ∈ Finset.range N, if 1 - (m : ℂ) = s₀ then Set.univ else ({1 - (m : ℂ)}ᶜ : Set ℂ)
  have hU_open : IsOpen U := by
    refine Metric.isOpen_ball.inter (isOpen_biInter_finset (fun m _ => ?_))
    split_ifs
    · exact isOpen_univ
    · exact isOpen_compl_singleton
  have hs₀U : s₀ ∈ U := by
    refine ⟨Metric.mem_ball_self (by norm_num), Set.mem_iInter₂.mpr (fun m _ => ?_)⟩
    split_ifs with h
    · trivial
    · exact Ne.symm h
  filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hs₀U),
    eventually_nhdsWithin_of_forall (fun _ hs => hs)] with s hsU hsne m hm
  have hball : ‖s - s₀‖ < 1 / 2 := mem_ball_iff_norm.mp hsU.1
  have hm_lt : m < N := by
    have hm_le : (m : ℝ) ≤ 1 + ‖s‖ := by
      have hre := congrArg Complex.re hm
      simp only [sub_re, one_re, natCast_re] at hre
      have : (m : ℝ) = 1 - s.re := by linarith
      have habs : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
      linarith [abs_le.mp habs]
    have hs_le : ‖s‖ < ‖s₀‖ + 1 / 2 := by
      calc
        ‖s‖ = ‖(s - s₀) + s₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ < 1 / 2 + ‖s₀‖ := by linarith
        _ = ‖s₀‖ + 1 / 2 := by ring
    have hlt : (m : ℝ) < N := by
      have hceil : 2 + ‖s₀‖ ≤ N := Nat.le_ceil _
      linarith
    exact_mod_cast hlt
  have hmem := Set.mem_iInter₂.mp hsU.2 m (Finset.mem_range.mpr hm_lt)
  split_ifs at hmem with h1
  · exact hsne (hm.trans h1)
  · exact hmem hm

private lemma isOpen_poles_compl : IsOpen {s : ℂ | ∀ m : ℕ, s ≠ 1 - (m : ℂ)} := by
  rw [Metric.isOpen_iff]
  intro s₀ hs₀
  let N : ℕ := Nat.ceil (2 + ‖s₀‖)
  let U : Set ℂ := Metric.ball s₀ (1 / 2) ∩
    ⋂ m ∈ Finset.range N, ({1 - (m : ℂ)}ᶜ : Set ℂ)
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset (fun _ _ => isOpen_compl_singleton))
  have hs₀U : s₀ ∈ U := by
    refine ⟨Metric.mem_ball_self (by norm_num), Set.mem_iInter₂.mpr (fun m _ => hs₀ m)⟩
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hU_open s₀ hs₀U
  refine ⟨r, hr0, fun s hs m hm => ?_⟩
  have hsU := hr hs
  have hball : ‖s - s₀‖ < 1 / 2 := mem_ball_iff_norm.mp hsU.1
  have hm_lt : m < N := by
    have hm_le : (m : ℝ) ≤ 1 + ‖s‖ := by
      have hre := congrArg Complex.re hm
      simp only [sub_re, one_re, natCast_re] at hre
      have habs : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
      linarith [abs_le.mp habs]
    have hs_le : ‖s‖ < ‖s₀‖ + 1 / 2 := by
      calc
        ‖s‖ = ‖(s - s₀) + s₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ < 1 / 2 + ‖s₀‖ := by linarith
        _ = ‖s₀‖ + 1 / 2 := by ring
    exact_mod_cast (by linarith [Nat.le_ceil (2 + ‖s₀‖)] : (m : ℝ) < N)
  exact Set.mem_iInter₂.mp hsU.2 m (Finset.mem_range.mpr hm_lt) hm

private lemma meromorphicOn_G_ext : MeromorphicOn G_ext Set.univ := by
  intro s₀ _
  let K := max 1 (Nat.ceil (3 - s₀.re))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKs0 : -(K : ℝ) < s₀.re := by
    have hk : 3 - s₀.re ≤ K :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (3 - s₀.re)))
    linarith
  have hm : MeromorphicAt (G_half K) s₀ := meromorphicOn_G_half K hK1 s₀ hKs0
  refine hm.congr ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 2)),
    poles_compl_nhdsWithin s₀] with s hs_ball hne
  exact (G_ext_eqOn_ball s₀ s hs_ball hne).symm

private lemma analyticOnNhd_G_ext :
    AnalyticOnNhd ℂ G_ext {s : ℂ | ∀ m : ℕ, s ≠ 1 - (m : ℂ)} := by
  intro s₀ hs₀
  let K := max 1 (Nat.ceil (3 - s₀.re))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKs0 : -(K : ℝ) < s₀.re := by
    have hk : 3 - s₀.re ≤ K :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (3 - s₀.re)))
    linarith
  have hana : AnalyticAt ℂ (G_half K) s₀ := analyticOnNhd_G_half K hK1 s₀ ⟨hKs0, hs₀⟩
  refine hana.congr ?_
  filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 2),
    isOpen_poles_compl.mem_nhds hs₀] with s hs_ball hne
  exact (G_ext_eqOn_ball s₀ s hs_ball hne).symm

private lemma G_ext_eq_F {s : ℂ} (hs : 1 < s.re) :
    G_ext s = ∑' n : ℕ, (harmonic n : ℂ) / (n : ℂ) ^ s :=
  G_half_eq_F (idxOf s) (le_max_left _ _) hs

private lemma G_ext_asymp_at_one :
    Filter.Tendsto (fun s : ℂ => (s - 1) ^ 2 * G_ext s) (nhdsWithin 1 {1}ᶜ) (nhds 1) ∧
    Filter.Tendsto (fun s : ℂ => (s - 1) * (G_ext s - ((s - 1) ^ 2)⁻¹))
      (nhdsWithin 1 {1}ᶜ) (nhds (Real.eulerMascheroniConstant : ℂ)) := by
  obtain ⟨r, hr_ana, hr_ev⟩ := riemannZeta_sub_pole_analyticAt_one
  have hball_nhds : Metric.ball (1 : ℂ) (1 / 2) ∈ nhdsWithin 1 {1}ᶜ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 (by norm_num))
  have hG_ev : G_ext =ᶠ[nhdsWithin 1 {1}ᶜ] G_half 2 := by
    have hK : max 1 (Nat.ceil (3 - (1 : ℂ).re)) = 2 := by norm_num
    filter_upwards [hball_nhds, poles_compl_nhdsWithin 1] with s hs_ball hne
    have h := G_ext_eqOn_ball 1 s hs_ball hne
    simpa [hK] using h
  have hzeta_deriv_ev :
      (fun s : ℂ => -deriv riemannZeta s) =ᶠ[nhdsWithin 1 {1}ᶜ]
        (fun s => ((s - 1) ^ 2)⁻¹ - deriv r s) := by
    have hne1 : ∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, s ≠ 1 :=
      eventually_nhdsWithin_of_forall (fun _ hs => hs)
    have h_open : ∃ U : Set ℂ, IsOpen U ∧ (1 : ℂ) ∈ U ∧
        ∀ s ∈ U \ {1}, riemannZeta s = r s + (s - 1)⁻¹ := by
      rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hr_ev
      obtain ⟨U, hU_sub, hU_open, h1U⟩ := hr_ev
      exact ⟨U, hU_open, h1U, fun s hs => hU_sub s hs.1 hs.2⟩
    obtain ⟨U, hU_open, h1U, hU_eq⟩ := h_open
    have hr_diff_ev : ∀ᶠ s in nhds (1 : ℂ), DifferentiableAt ℂ r s :=
      Complex.analyticAt_iff_eventually_differentiableAt.mp hr_ana
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds h1U),
      nhdsWithin_le_nhds hr_diff_ev, hne1] with s hsU hr_diff hs1
    have hev_s : riemannZeta =ᶠ[nhds s] (fun z => r z + (z - 1)⁻¹) := by
      have hopen' : IsOpen (U \ {1}) := hU_open.sdiff isClosed_singleton
      filter_upwards [hopen'.mem_nhds ⟨hsU, hs1⟩] with z hz
      exact hU_eq z hz
    rw [hev_s.deriv_eq]
    have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hinv_deriv : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-((s - 1) ^ 2)⁻¹) s := by
      have hid : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
      simpa [neg_div, one_div] using hid.fun_inv hsub1
    rw [(hr_diff.hasDerivAt.fun_add hinv_deriv).deriv]
    ring
  have hsub_tend :
      Filter.Tendsto (fun s : ℂ => (s - 1) * (G_ext s - ((s - 1) ^ 2)⁻¹))
        (nhdsWithin 1 {1}ᶜ) (nhds (Real.eulerMascheroniConstant : ℂ)) := by
    let rest : ℂ → ℂ := fun s =>
      -deriv r s +
        (∑ m ∈ Finset.range 2, (seqC 2 m : ℂ) * riemannZeta (s + (m + 1 : ℂ))) +
        remSeries 2 s
    have hrest_cont : ContinuousAt rest 1 := by
      have h1 : ContinuousAt (fun s => -deriv r s) 1 :=
        (hr_ana.deriv.continuousAt).neg
      have h2 : ContinuousAt
          (fun s => ∑ m ∈ Finset.range 2, (seqC 2 m : ℂ) * riemannZeta (s + (m + 1 : ℂ))) 1 := by
        change Filter.Tendsto _ (nhds 1) (nhds _)
        refine tendsto_finsetSum _ (fun m _ => ?_)
        refine (tendsto_const_nhds.mul ?_)
        have hsm : (1 : ℂ) + (m + 1 : ℂ) ≠ 1 := by
          intro h; have := congrArg Complex.re h
          simp only [add_re, one_re, natCast_re] at this; linarith
        exact ContinuousAt.comp (g := riemannZeta) (f := fun z : ℂ => z + (m + 1 : ℂ))
          ((differentiableAt_riemannZeta hsm).continuousAt)
          (continuousAt_id.add_const (m + 1 : ℂ))
      have h3 : ContinuousAt (remSeries 2) 1 :=
        (analyticOnNhd_remSeries 2 (by omega) 1 (by norm_num)).continuousAt
      exact (h1.add h2).add h3
    have ht1 : Filter.Tendsto (fun s : ℂ => (s - 1) * rest s) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
      have hsub : Filter.Tendsto (fun s : ℂ => s - 1) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
        have hcont : ContinuousAt (fun s : ℂ => s - 1) 1 := continuousAt_id.sub_const 1
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hsub.mul (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)
    have ht2 : Filter.Tendsto
        (fun s : ℂ => (Real.eulerMascheroniConstant : ℂ) * ((s - 1) * riemannZeta s))
        (nhdsWithin 1 {1}ᶜ) (nhds (Real.eulerMascheroniConstant : ℂ)) := by
      simpa using (tendsto_const_nhds.mul riemannZeta_residue_one)
    have ht_sum := ht2.add ht1
    rw [add_zero] at ht_sum
    refine ht_sum.congr' ?_
    filter_upwards [hG_ev, hzeta_deriv_ev] with s hGs hdz
    rw [hGs, G_half, hdz]
    simp only [rest]
    ring
  refine ⟨?_, hsub_tend⟩
  have hsub0 : Filter.Tendsto (fun s : ℂ => s - 1) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
    have hcont : ContinuousAt (fun s : ℂ => s - 1) 1 := continuousAt_id.sub_const 1
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht_mul := (tendsto_const_nhds (x := (1 : ℂ))).add (hsub0.mul hsub_tend)
  rw [zero_mul, add_zero] at ht_mul
  refine ht_mul.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_forall (fun _ hs => hs)] with s hs1
  have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hsub1]
  ring

end OMA.Mo457508

theorem OMA.solution : type_of% @OMA.S_mo_457508.main := by
  refine ⟨OMA.Mo457508.summable_harmonic_iff,
    ⟨OMA.Mo457508.G_ext, OMA.Mo457508.meromorphicOn_G_ext, OMA.Mo457508.analyticOnNhd_G_ext,
      fun s hs => OMA.Mo457508.G_ext_eq_F hs,
      OMA.Mo457508.G_ext_asymp_at_one.1, OMA.Mo457508.G_ext_asymp_at_one.2⟩, ?_⟩
  have ht_map : Filter.Tendsto (fun s : ℝ => (s : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 {1}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_nhdsWithin_of_forall (fun _ hs => hs)] with s hs
      intro h1
      have : s = 1 := Complex.ofReal_injective h1
      exact ne_of_gt hs this
  have hcomp := (OMA.Mo457508.G_ext_asymp_at_one.1.comp ht_map)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hcomp
  simp only [Function.comp_def, Complex.one_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_forall (fun _ hs => hs)] with s (hs : 1 < s)
  have hG := OMA.Mo457508.G_ext_eq_F (by simpa using hs : 1 < (s : ℂ).re)
  rw [hG]
  have hcast : ∑' n : ℕ, (harmonic n : ℂ) / (n : ℂ) ^ (s : ℂ) =
      ((∑' n : ℕ, (harmonic n : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr (fun n => ?_)
    rw [Complex.ofReal_div, Complex.ofReal_ratCast, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  rw [hcast]
  have hmul : (((s : ℂ) - 1) ^ 2 * ((∑' n : ℕ, (harmonic n : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ)) =
      (((s - 1) ^ 2 * ∑' n : ℕ, (harmonic n : ℝ) / (n : ℝ) ^ s : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmul, Complex.ofReal_re]

