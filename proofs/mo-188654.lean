import OMAStatements.S_mo_188654

open Polynomial

namespace OMA.SendovSqrtTwo

/-- Inversion about `x` takes the exterior of the radius-`r` disk to a disk. -/
private lemma inv_disk_iff {r : ℝ} (hr : 0 ≤ r) {x w : ℂ} (hw : w ≠ x) :
    ‖((↑(r ^ 2 - ‖x‖ ^ 2) : ℂ) * (x - w)⁻¹ + (starRingEnd ℂ) x)‖ ≤ r ↔
      0 ≤ (r ^ 2 - ‖x‖ ^ 2) * (‖w‖ ^ 2 - r ^ 2) := by
  have hn : x - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hpos : 0 < ‖x - w‖ := norm_pos_iff.mpr hn
  have he :
      ((↑(r ^ 2 - ‖x‖ ^ 2) : ℂ) * (x - w)⁻¹ + (starRingEnd ℂ) x) * (x - w) =
        (↑(r ^ 2) : ℂ) - (starRingEnd ℂ) x * w := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one, mul_sub,
      Complex.conj_mul']
    push_cast
    ring
  rw [← mul_le_mul_iff_left₀ hpos, ← norm_mul, he,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr hpos.le)]
  simp only [mul_pow, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal,
    Complex.normSq_conj, map_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, neg_neg, zero_mul, sub_zero]
  constructor <;> intro h <;> nlinarith only [h]

/-- Fixing one entry of the polarization of a polynomial of degree at most `m`
preserves the absence of zeros in an open disk. -/
private lemma polar_ne_zero {r : ℝ} {m : ℕ} (hm : 0 < m) {P : ℂ[X]}
    (hdeg : P.natDegree ≤ m) (hP : ∀ x : ℂ, ‖x‖ < r → P.eval x ≠ 0)
    {x y : ℂ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    P.eval x + ((y - x) / (m : ℂ)) * P.derivative.eval x ≠ 0 := by
  classical
  intro hzero
  have hPx := hP x hx
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hPx
  have hxy : x ≠ y := by
    rintro rfl
    exact hPx (by simpa using hzero)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : 0 ≤ r := (norm_nonneg x).trans hx.le
  let d : ℂ := ↑(r ^ 2 - ‖x‖ ^ 2)
  let f : ℂ → ℂ := fun w => d * (x - w)⁻¹ + (starRingEnd ℂ) x
  let s := P.roots
  have hcard : s.card = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hcardm : s.card ≤ m := hcard.trans_le hdeg
  have hnorm (w : ℂ) (hw : w ∈ s) : ‖f w‖ ≤ r := by
    have hwr : r ≤ ‖w‖ := le_of_not_gt fun h => hP w h ((mem_roots hP0).mp hw)
    have hne : w ≠ x := fun h => (not_lt_of_ge hwr) (h ▸ hx)
    apply (inv_disk_iff hr hne).2
    exact mul_nonneg (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg w])
  have hs : P.derivative.eval x / P.eval x =
      (s.map (fun w : ℂ => (x - w)⁻¹)).sum := by
    simpa [s, one_div] using
      (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hPx
  have hs' : (s.map (fun w : ℂ => (x - w)⁻¹)).sum = (m : ℂ) * (x - y)⁻¹ := by
    rw [← hs]
    field_simp [hPx, hmC, sub_ne_zero.mpr hxy] at hzero ⊢
    linear_combination -hzero
  have hsum : (s.map f).sum + ((m - s.card : ℕ) : ℂ) * (starRingEnd ℂ) x =
      (m : ℂ) * f y := by
    simp only [f, Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul, hs', Nat.cast_sub hcardm]
    ring
  have hsum_le : ‖(s.map f).sum‖ ≤ (s.card : ℝ) * r := by
    refine (norm_multiset_sum_le _).trans ?_
    have h (t : Multiset ℂ) (ht : ∀ w ∈ t, ‖f w‖ ≤ r) :
        (t.map fun w => ‖f w‖).sum ≤ (t.card : ℝ) * r := by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons w t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul]
        exact add_le_add (ht w (by simp)) (ih fun u hu => ht u (by simp [hu])) |>.trans_eq
          (add_comm _ _)
    simpa [Multiset.map_map, Function.comp_def] using h s hnorm
  have hfy : ‖f y‖ ≤ r := by
    apply le_of_mul_le_mul_left ?_ hmR
    calc
      (m : ℝ) * ‖f y‖ = ‖(m : ℂ) * f y‖ := by rw [norm_mul, Complex.norm_natCast]
      _ ≤ ‖(s.map f).sum‖ + ‖((m - s.card : ℕ) : ℂ) * (starRingEnd ℂ) x‖ := by
        rw [← hsum]
        exact norm_add_le _ _
      _ ≤ (s.card : ℝ) * r + ((m - s.card : ℕ) : ℝ) * r := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_conj]
        exact add_le_add hsum_le (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _))
      _ = (m : ℝ) * r := by rw [Nat.cast_sub hcardm]; ring
  have h := (inv_disk_iff hr hxy.symm).1 hfy
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg
    (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg y]))

open MeasureTheory

private noncomputable def average : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := ∫ t : ℝ in 0..1, p.eval (t : ℂ)
  map_add' p q := by
    simp only [eval_add]
    exact intervalIntegral.integral_add
      ((p.continuous.comp Complex.continuous_ofReal).intervalIntegrable 0 1)
      ((q.continuous.comp Complex.continuous_ofReal).intervalIntegrable 0 1)
  map_smul' c p := by
    change (∫ t : ℝ in 0..1, (c • p).eval (t : ℂ)) = c * _
    simp only [smul_eq_C_mul, eval_mul, eval_C, intervalIntegral.integral_const_mul]

private lemma average_C_mul (c : ℂ) (p : ℂ[X]) :
    average (C c * p) = c * average p := by
  simpa only [smul_eq_C_mul, smul_eq_mul] using average.map_smul c p

private lemma average_derivative (p : ℂ[X]) :
    average p.derivative = p.eval 1 - p.eval 0 := by
  simpa [average] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (fun t _ => (p.hasDerivAt (t : ℂ)).comp_ofReal)
      ((p.derivative.continuous.comp Complex.continuous_ofReal).intervalIntegrable 0 1))

private noncomputable def averageCoeffs (p : Polynomial (ℂ[X])) : ℂ[X] :=
  p.sum fun i q => monomial i (average q)

@[simp] private lemma averageCoeffs_monomial (i : ℕ) (q : ℂ[X]) :
    averageCoeffs (monomial i q) = monomial i (average q) :=
  sum_monomial_index _ _ (by simp)

@[simp] private lemma averageCoeffs_add (p q : Polynomial (ℂ[X])) :
    averageCoeffs (p + q) = averageCoeffs p + averageCoeffs q :=
  sum_add_index _ _ _ (by simp) (by simp)

@[simp] private lemma coeff_averageCoeffs (p : Polynomial (ℂ[X])) (i : ℕ) :
    (averageCoeffs p).coeff i = average (p.coeff i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial j q => by_cases h : j = i <;> simp [coeff_monomial, h]

private lemma natDegree_averageCoeffs_le (p : Polynomial (ℂ[X])) :
    (averageCoeffs p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coeff_eq_zero_of_natDegree_lt hi]

private lemma eval_averageCoeffs (p : Polynomial (ℂ[X])) (x : ℂ) :
    (averageCoeffs p).eval x = average (p.eval (C x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial j q =>
    simp only [averageCoeffs_monomial, eval_monomial, ← map_pow]
    rw [mul_comm q, average_C_mul, mul_comm]

private lemma derivative_averageCoeffs (p : Polynomial (ℂ[X])) :
    (averageCoeffs p).derivative = averageCoeffs p.derivative := by
  ext i
  simp only [coeff_derivative, coeff_averageCoeffs]
  rw [show (↑i + 1 : ℂ[X]) = C ((i : ℂ) + 1) by simp,
    mul_comm (p.coeff _), average_C_mul, mul_comm]

private noncomputable def blend (v : ℂ) : ℂ[X] := 1 + C (v - 1) * X

private noncomputable def blendPoly : Polynomial (ℂ[X]) := C (1 - X) + C X * X

private lemma eval_blendPoly (x : ℂ) : blendPoly.eval (C x) = blend x := by
  simp only [blendPoly, blend, eval_add, eval_sub, eval_one, eval_C, eval_mul, eval_X, map_sub, map_one]
  ring

private lemma natDegree_blendPoly_le : blendPoly.natDegree ≤ 1 := by
  rw [blendPoly, add_comm]
  exact natDegree_linear_le

private noncomputable def polarized (n : ℕ) (b : ℂ) (s : Multiset ℂ) (k : ℕ) : ℂ[X] :=
  C (n : ℂ) * averageCoeffs (C (s.map blend).prod * blendPoly ^ k) - C b

private lemma natDegree_polarized_le (n : ℕ) (b : ℂ) (s : Multiset ℂ) (k : ℕ) :
    (polarized n b s k).natDegree ≤ k := by
  apply (natDegree_sub_le_iff_left (show (C b).natDegree ≤ k by simp)).mpr
  have hpow : (blendPoly ^ k).natDegree ≤ k := by
    simpa only [mul_one] using natDegree_pow_le_of_le k natDegree_blendPoly_le
  exact (natDegree_C_mul_le _ _).trans ((natDegree_averageCoeffs_le _).trans
    ((natDegree_C_mul_le _ _).trans hpow))

private lemma eval_polarized (n : ℕ) (b : ℂ) (s : Multiset ℂ) (k : ℕ) (x : ℂ) :
    (polarized n b s k).eval x =
      (n : ℂ) * average ((s.map blend).prod * blend x ^ k) - b := by
  simp [polarized, eval_averageCoeffs, eval_blendPoly]

private lemma eval_polarized_cons (n : ℕ) (b : ℂ) (s : Multiset ℂ) (k : ℕ) (x y : ℂ) :
    (polarized n b (y ::ₘ s) k).eval x =
      (polarized n b s (k + 1)).eval x +
        ((y - x) / ((k + 1 : ℕ) : ℂ)) * (polarized n b s (k + 1)).derivative.eval x := by
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  let Q : ℂ[X] := (s.map blend).prod * blend x ^ k
  have hd : (polarized n b s (k + 1)).derivative.eval x =
      (n : ℂ) * ((k + 1 : ℕ) : ℂ) * average (Q * X) := by
    simp only [polarized, derivative_sub, derivative_C, sub_zero, derivative_mul, zero_mul,
      zero_add, derivative_averageCoeffs, derivative_pow, Nat.add_sub_cancel,
      show blendPoly.derivative = C (X : ℂ[X]) by simp [blendPoly],
      eval_mul, eval_C, eval_averageCoeffs, eval_pow, eval_blendPoly]
    have he : (s.map blend).prod * ((↑(k + 1) : Polynomial ℂ) * blend x ^ k * X) =
        C ((k + 1 : ℕ) : ℂ) * (Q * X) := by
      rw [C_eq_natCast]
      dsimp [Q]
      ring
    rw [he, average_C_mul]
    ring
  have hblend : blend y = blend x + C (y - x) * X := by
    simp only [blend, map_sub, map_one]
    ring
  have hq : (blend y * (s.map blend).prod) * blend x ^ k =
      (s.map blend).prod * blend x ^ (k + 1) + C (y - x) * (Q * X) := by
    rw [hblend, pow_succ]
    dsimp [Q]
    ring
  rw [hd, eval_polarized, eval_polarized, Multiset.map_cons, Multiset.prod_cons, hq, map_add,
    average_C_mul]
  field_simp [hk]
  ring

private lemma eval_polarized_ne_zero {r : ℝ} (n : ℕ) (b : ℂ) (s : Multiset ℂ) (k : ℕ)
    (hs : ∀ y ∈ s, ‖y‖ < r)
    (hbase : ∀ x : ℂ, ‖x‖ < r → (polarized n b 0 (s.card + k)).eval x ≠ 0)
    (x : ℂ) (hx : ‖x‖ < r) : (polarized n b s k).eval x ≠ 0 := by
  induction s using Multiset.induction_on generalizing k x with
  | empty => exact (by simpa only [Multiset.card_zero, zero_add] using hbase x hx)
  | cons y s ih =>
    rw [eval_polarized_cons]
    apply polar_ne_zero (Nat.succ_pos k) (natDegree_polarized_le _ _ _ _) _ hx
      (hs y (Multiset.mem_cons_self _ _))
    intro z hz
    exact ih (k + 1) (fun w hw => hs w (Multiset.mem_cons_of_mem hw))
      (by simpa only [Multiset.card_cons, Nat.add_right_comm, Nat.add_assoc] using hbase) z hz

/-- On the diagonal, the normalized average is the geometric sum. -/
private lemma average_blend_pow (x : ℂ) (m : ℕ) :
    (x - 1) * ((m + 1 : ℕ) : ℂ) * average (blend x ^ m) = x ^ (m + 1) - 1 := by
  have hb : (blend x).derivative = C (x - 1) := by simp [blend]
  have hd : (blend x ^ (m + 1)).derivative =
      C ((x - 1) * ((m + 1 : ℕ) : ℂ)) * blend x ^ m := by
    rw [derivative_pow, hb, Nat.add_sub_cancel, C_mul, C_eq_natCast]
    ring
  have h := average_derivative (blend x ^ (m + 1))
  rw [hd, average_C_mul] at h
  simpa [blend] using h

private lemma eval_polarized_empty_ne_zero {m : ℕ} (hm : 2 ≤ m)
    {b x : ℂ} (hb : ‖b‖ ≤ 1 / 4) (hx : ‖x‖ < 3 / 4) :
    (polarized (m + 1) b 0 m).eval x ≠ 0 := by
  rw [eval_polarized]
  simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, sub_ne_zero]
  intro h
  have he : x ^ (m + 1) - 1 = (x - 1) * b := by
    rw [← average_blend_pow, ← h, mul_assoc]
  have hp : ‖x‖ ^ (m + 1) ≤ (3 / 4 : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg _) hx.le _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hl := norm_sub_norm_le (1 : ℂ) (x ^ (m + 1))
  rw [norm_one, norm_pow, norm_sub_rev (1 : ℂ) _, he] at hl
  have hbound : ‖x - 1‖ ≤ (3 / 4 : ℝ) + 1 := by
    exact (norm_sub_le _ _).trans (by simpa using hx.le)
  have hu : ‖(x - 1) * b‖ ≤ ((3 / 4 : ℝ) + 1) * (1 / 4) := by
    rw [norm_mul]
    exact mul_le_mul hbound hb (norm_nonneg _) (by norm_num)
  linarith

private lemma norm_prod_le {α : Type*} (s : Multiset α) (f : α → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ a ∈ s, ‖f a‖ ≤ r) :
    ‖(s.map f).prod‖ ≤ r ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    exact mul_le_mul (hf a (by simp)) (ih fun b hb => hf b (by simp [hb]))
      (norm_nonneg _) hr

private lemma pow_le_norm_prod {α : Type*} (s : Multiset α) (f : α → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ a ∈ s, r ≤ ‖f a‖) :
    r ^ s.card ≤ ‖(s.map f).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    exact mul_le_mul (hf a (by simp)) (ih fun b hb => hf b (by simp [hb]))
      (pow_nonneg hr _) (norm_nonneg _)

private lemma small_degree_bound {m : ℕ} (hm : 0 < m) (hm' : m < 4) :
    (2 : ℝ) ^ m < ((m : ℝ) + 1) * (Real.sqrt 2) ^ m := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hpos := Real.sqrt_nonneg 2
  have hlt : 1 < Real.sqrt 2 := by nlinarith
  have hcube : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hsq]
  interval_cases m <;> norm_num [hsq, hcube] <;> linarith

/-- Integrating the factored derivative along the segment from `a` to zero
expresses the constant term through factors `1 + (v - 1) * t`, where `v = -w / (a - w)`. -/
private lemma eval_at_zero_identity (p : ℂ[X]) {a : ℂ} (ha : p.eval a = 0)
    (hne : ∀ w ∈ p.derivative.roots, a - w ≠ 0) :
    let s := p.derivative.roots
    let d := (s.map (fun w => a - w)).prod
    let v : ℂ → ℂ := fun w => -w / (a - w)
    p.eval 0 = (-a * p.leadingCoeff * d) *
      ((p.natDegree : ℂ) * average ((s.map v).map blend).prod) := by
  dsimp only
  let s := p.derivative.roots
  let d := (s.map (fun w => a - w)).prod
  let v : ℂ → ℂ := fun w => -w / (a - w)
  let F := p.comp (C a * (1 - X))
  have hd : F.derivative = C (-a * p.leadingCoeff * (p.natDegree : ℂ) * d) *
      ((s.map v).map blend).prod := by
    apply Polynomial.funext
    intro t
    have he (w : ℂ) (hw : w ∈ s) :
        a * (1 - t) - w = (a - w) * (blend (v w)).eval t := by
      simp only [blend, v, eval_add, eval_one, eval_mul, eval_C, eval_X]
      field_simp [hne w hw]
      ring
    simp only [F, derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_one, derivative_X, zero_sub, mul_neg, mul_one, eval_mul,
      eval_neg, eval_C, eval_comp, eval_sub, eval_one, eval_X,
      (IsAlgClosed.splits p.derivative).eval_eq_prod_roots, leadingCoeff_derivative,
      eval_multiset_prod, Multiset.map_map, Function.comp_def]
    have hprod :
        (s.map (fun w => a * (1 - t) - w)).prod =
          d * (s.map (fun w => (blend (v w)).eval t)).prod := by
      rw [← Multiset.prod_map_mul]
      exact congrArg Multiset.prod (Multiset.map_congr rfl he)
    rw [hprod]
    ring
  have hi := average_derivative F
  rw [hd, average_C_mul] at hi
  simp only [F, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X, sub_self,
    mul_zero, sub_zero, mul_one, ha] at hi
  rw [← hi]
  dsimp only [s, d, v]
  ring

private lemma exists_critical (p : ℂ[X]) (hdeg : 2 ≤ p.natDegree)
    (hroots : ∀ z ∈ p.roots, ‖z‖ ≤ 1) (a : ℂ) (ha : a ∈ p.roots) :
    ∃ w ∈ p.derivative.roots, ‖a - w‖ ≤ Real.sqrt 2 := by
  classical
  by_contra! hfar
  let s := p.derivative.roots
  let m := p.natDegree - 1
  let d := (s.map (fun w => a - w)).prod
  have hm : 0 < m := by dsimp [m]; omega
  have hn : m + 1 = p.natDegree := by dsimp [m]; omega
  have hs : s.card = m := by
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, natDegree_derivative]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq0 := Real.sqrt_nonneg 2
  have hsq1 : 1 < Real.sqrt 2 := by nlinarith
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hpa : p.eval a = 0 := (mem_roots hp).mp ha
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hdlo : (Real.sqrt 2) ^ m ≤ ‖d‖ := by
    rw [← hs]
    exact pow_le_norm_prod s _ hsq0 (fun w hw => (hfar w hw).le)
  have herase : (p.roots.erase a).card = m := by
    rw [Multiset.card_erase_of_mem ha, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    rfl
  by_cases hsmall : m < 4
  · have hder : p.derivative.eval a =
        p.leadingCoeff * ((p.roots.erase a).map (fun w => a - w)).prod := by
      conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
      simp [derivative_mul, eval_multiset_prod_X_sub_C_derivative ha]
    have hder' : p.derivative.eval a = p.leadingCoeff * ((p.natDegree : ℂ) * d) := by
      rw [(IsAlgClosed.splits p.derivative).eval_eq_prod_roots, leadingCoeff_derivative,
        mul_assoc]
    have hprod : (p.roots.erase a |>.map (fun w => a - w)).prod =
        (p.natDegree : ℂ) * d :=
      mul_left_cancel₀ hc (hder.symm.trans hder')
    have hup : ‖((p.roots.erase a).map (fun w => a - w)).prod‖ ≤ (2 : ℝ) ^ m := by
      rw [← herase]
      refine norm_prod_le _ _ (by norm_num) fun w hw => (norm_sub_le _ _).trans ?_
      have hw' := hroots w (Multiset.mem_of_mem_erase hw)
      have ha' := hroots a ha
      linarith
    rw [hprod, norm_mul, Complex.norm_natCast, ← hn, Nat.cast_add, Nat.cast_one] at hup
    have h := mul_le_mul_of_nonneg_left hdlo (by positivity : 0 ≤ (m : ℝ) + 1)
    exact (not_lt_of_ge (h.trans hup)) (small_degree_bound hm hsmall)
  have hdp : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hdisk : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro w hw
    rw [mem_rootSet, coe_aeval_eq_eval] at hw
    simpa [Metric.mem_closedBall, dist_eq_norm] using hroots w ((mem_roots hp).2 hw.2)
  have hcrit (w : ℂ) (hw : w ∈ s) : ‖w‖ ≤ 1 := by
    have hw' : w ∈ p.derivative.rootSet ℂ := by
      rw [mem_rootSet, coe_aeval_eq_eval]
      exact ⟨hdp, (mem_roots hdp).mp hw⟩
    have hdeg' : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have hw'' := (convexHull_min hdisk (convex_closedBall (0 : ℂ) 1))
      (rootSet_derivative_subset_convexHull_rootSet hdeg' hw')
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw''
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hpos : 0 < s.card := hs.symm ▸ hm
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    have h := hfar w hw
    simp only [zero_sub, norm_neg] at h
    linarith [hcrit w hw]
  let v : ℂ → ℂ := fun w => -w / (a - w)
  have hv (w : ℂ) (hw : w ∈ s) : ‖v w‖ < 3 / 4 := by
    dsimp only [v]
    rw [norm_div, norm_neg]
    have hf := hfar w hw
    have hlow : (4 / 3 : ℝ) < Real.sqrt 2 := by nlinarith
    apply (div_lt_iff₀ (by linarith : 0 < ‖a - w‖)).2
    linarith [hcrit w hw]
  have hne (w : ℂ) (hw : w ∈ s) : a - w ≠ 0 := by
    exact norm_pos_iff.mp (by linarith [hfar w hw])
  let b := (p.natDegree : ℂ) * average ((s.map v).map blend).prod
  have heb : p.eval 0 = (-a * p.leadingCoeff * d) * b :=
    eval_at_zero_identity p hpa hne
  have hzero : ‖p.eval 0‖ ≤ ‖a‖ * ‖p.leadingCoeff‖ := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots, ← Multiset.cons_erase ha,
      Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_mul, zero_sub, norm_neg]
    have h := norm_prod_le (p.roots.erase a) (fun w => (0 : ℂ) - w) (r := 1)
      (by norm_num) fun w hw => by simpa using hroots w (Multiset.mem_of_mem_erase hw)
    simp only [one_pow] at h
    calc
      ‖p.leadingCoeff‖ * (‖a‖ * ‖((p.roots.erase a).map (fun w => 0 - w)).prod‖) ≤
          ‖p.leadingCoeff‖ * (‖a‖ * 1) := by gcongr
      _ = ‖a‖ * ‖p.leadingCoeff‖ := by ring
  have hlarge : 4 ≤ ‖d‖ := by
    have h4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show 4 = 2 * 2 by decide, pow_mul, hsq]; norm_num
    calc
      4 = (Real.sqrt 2) ^ 4 := h4.symm
      _ ≤ (Real.sqrt 2) ^ m := pow_le_pow_right₀ hsq1.le (by omega)
      _ ≤ ‖d‖ := hdlo
  have hb : ‖b‖ ≤ 1 / 4 := by
    have hpos : 0 < ‖a‖ * ‖p.leadingCoeff‖ :=
      mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hc)
    rw [heb, norm_mul, norm_mul, norm_mul, norm_neg, mul_assoc] at hzero
    have hb' : ‖d‖ * ‖b‖ ≤ 1 := by
      apply le_of_mul_le_mul_left _ hpos
      simpa only [mul_assoc, mul_one] using hzero
    nlinarith [mul_le_mul_of_nonneg_right hlarge (norm_nonneg b)]
  have hsmap : (s.map v).card + 0 = m := by simpa using hs
  have hpol := eval_polarized_ne_zero (m + 1) b (s.map v) 0
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
      exact hv w hw)
    (fun x hx => by
      rw [hsmap]
      exact eval_polarized_empty_ne_zero (by omega) hb hx)
    0 (by norm_num)
  apply hpol
  rw [eval_polarized, pow_zero, mul_one, hn]
  exact sub_self _

end OMA.SendovSqrtTwo

theorem OMA.solution : type_of% @OMA.S_mo_188654.main :=
  OMA.SendovSqrtTwo.exists_critical
