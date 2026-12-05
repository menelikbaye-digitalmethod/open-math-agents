import OMAStatements.S_arxiv_2004_06232

open scoped Topology
open MeasureTheory Filter Set Real

namespace OMA.Arxiv200406232Proof

/-! ### Part 1: Basic definitions, zeta(3), Li2, Li3, continuity, duplication, derivatives -/
-- Change note (shortening): The separate defs Li2 and Li3 named in this header were removed: they
-- are now the single clamped series Li p (used as Li 1, Li 2 and Li 3; continuous on R for p ≥ 2). Removed:
-- Li2, Li3, summable_one_div_add_one_sq, summable_one_div_add_one_cube, summable_Li2_term,
-- summable_Li3_term, continuousOn_Li2, continuousOn_Li3, continuousAt_Li2, continuousAt_Li3,
-- tendsto_one_sub_nhdsGT_zero, Li2_zero, Li3_zero, Li2_one, Li3_one, Li2_duplication,
-- Li3_duplication, Li2_neg_one, tendsto_Li2_nhdsLT_one, tendsto_Li3_nhdsLT_one,
-- tendsto_Li3_nhdsGT_neg_one, eq_of_continuousOn_of_hasDerivAt_zero,
-- tendsto_mul_log_pow_nhdsGT_zero, tendsto_log_one_sub_mul_log_nhdsGT_zero,
-- tendsto_log_one_sub_sq_mul_log_nhdsGT_zero. Rewritten: Z2, Z3, riemannZeta_three_re, Li3_neg_one,
-- hasDerivAt_Li2, hasDerivAt_Li3. Added: Li, summable_inv_pow, norm_term_le, Li_eq, continuous_Li,
-- Li_zero, Li_duplication, hasDerivAt_Li, Li_one_eq, cL2, cL3, tendsto_of_cont, tendsto_of_eq,
-- hasDerivAt_log_one_sub, eq_of_hasDerivAt_zero, tendsto_log_mul_log_one_sub,
-- tendsto_log_mul_log_one_sub_sq.

noncomputable def Li (p : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, max (-1) (min x 1) ^ (n + 1) / ((n : ℝ) + 1) ^ p

noncomputable def Z2 : ℝ := Li 2 1

noncomputable def Z3 : ℝ := Li 3 1

private lemma summable_inv_pow {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ p) := by
  simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)

private lemma norm_term_le {p n m : ℕ} {x : ℝ} (hx : |x| ≤ 1) :
    ‖x ^ m / ((n : ℝ) + 1) ^ p‖ ≤ 1 / ((n : ℝ) + 1) ^ p := by
  rw [norm_div, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  gcongr
  exact pow_le_one₀ (abs_nonneg x) hx

private lemma Li_eq {p : ℕ} {x : ℝ} (hx : |x| ≤ 1) :
    Li p x = ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ p := by
  rw [Li, min_eq_left (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]

private lemma continuous_Li {p : ℕ} (hp : 2 ≤ p) : Continuous (Li p) :=
  continuous_tsum (fun n => by fun_prop) (summable_inv_pow hp) fun n x =>
    norm_term_le (abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩)

private lemma riemannZeta_three_re : (riemannZeta 3).re = Z3 := by
  have h : riemannZeta (3 : ℕ) = ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 :=
    zeta_nat_eq_tsum_of_gt_one (by norm_num)
  have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
  rw [h3, h]
  have hs_real : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hcast : (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ 3) =
      fun n : ℕ => (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    ext n; simp
  rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [Z3, Li_eq (by norm_num), hs_real.tsum_eq_zero_add]
  simp [Nat.cast_add, Nat.cast_one]

private lemma Li_zero (p : ℕ) : Li p 0 = 0 := by simp [Li_eq]

private lemma Li_duplication {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : |x| ≤ 1) :
    2 ^ p * (Li p x + Li p (-x)) = 2 * Li p (x ^ 2) := by
  have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have hs := fun y (hy : |y| ≤ 1) => (summable_inv_pow hp).of_norm_bounded fun n => norm_term_le (m := n + 1) hy
  rw [Li_eq hx, Li_eq (by simpa using hx), Li_eq hx2, ← (hs x hx).tsum_add (hs _ (by simpa using hx)),
    ← tsum_mul_left, ← tsum_mul_left]
  set f : ℕ → ℝ := fun n => x ^ (n + 1) / ((n : ℝ) + 1) ^ p + (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ p
  have heven_eq : (fun k : ℕ => 2 ^ p * f (2 * k)) = fun _ => 0 := by
    ext k
    simp only [f]
    rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add, pow_mul]]
    ring
  have hodd_eq : (fun k : ℕ => 2 ^ p * f (2 * k + 1)) =
      fun k : ℕ => 2 * ((x ^ 2) ^ (k + 1) / ((k : ℝ) + 1) ^ p) := by
    ext k
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    simp only [f]
    rw [h2, neg_pow, pow_mul (-1 : ℝ), neg_one_sq, one_pow, one_mul, pow_mul]
    push_cast
    rw [show 2 * (k : ℝ) + 1 + 1 = 2 * (k + 1) by ring, mul_pow]
    field_simp
    ring
  rw [← tsum_even_add_odd (by rw [heven_eq]; exact summable_zero)
    (by rw [hodd_eq]; exact ((hs _ hx2).mul_left 2)), heven_eq, hodd_eq, tsum_zero, zero_add]

private lemma Li3_neg_one : Li 3 (-1) = -(3 / 4) * Z3 := by
  have h := Li_duplication (by norm_num : 2 ≤ 3) (x := 1) (by norm_num)
  rw [one_pow] at h
  rw [Z3]; linarith

private lemma hasDerivAt_Li {p : ℕ} {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt (Li (p + 1)) (Li p x / x) x := by
  obtain ⟨r, hxr, hr1⟩ : ∃ r : ℝ, |x| < r ∧ r < 1 := exists_between hx
  have hr0 : 0 ≤ r := le_trans (abs_nonneg x) hxr.le
  have hderiv := hasDerivAt_tsum_of_isPreconnected
      (g := fun n z => z ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1))
      (g' := fun n z => z ^ n / ((n : ℝ) + 1) ^ p)
      (u := fun n : ℕ => r ^ n) (t := Ioo (-r) r) (y₀ := 0) (summable_geometric_of_lt_one hr0 hr1) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => ?_) (fun n y hy => ?_)
      ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩
      (by simp) (abs_lt.mp hxr)
  · refine hderiv.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2] with z hz
      exact Li_eq (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
    · rw [Li_eq hx.le, ← tsum_div_const]
      congr 1; ext n
      field_simp
      ring
  · refine ((hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ (p + 1))).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  · simp only [norm_div, norm_pow, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    calc |y| ^ n / ((n : ℝ) + 1) ^ p ≤ |y| ^ n :=
          div_le_self (by positivity) (one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)]))
      _ ≤ r ^ n := by gcongr; exact (abs_lt.mpr hy).le

private lemma Li_one_eq {x : ℝ} (hx : |x| < 1) : Li 1 x = -Real.log (1 - x) := by
  rw [Li_eq hx.le, ← (Real.hasSum_pow_div_log_of_abs_lt_one hx).tsum_eq]
  simp

private lemma hasDerivAt_Li2 {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt (Li 2) (-Real.log (1 - x) / x) x := by
  rw [← Li_one_eq hx]; exact hasDerivAt_Li hx hx0


private lemma hasDerivAt_Li3 {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt (Li 3) (Li 2 x / x) x :=
  hasDerivAt_Li hx hx0

private lemma cL2 : Continuous (Li 2) := continuous_Li le_rfl

private lemma cL3 : Continuous (Li 3) := continuous_Li (by norm_num)

private lemma tendsto_of_cont {f : ℝ → ℝ} {s : Set ℝ} {a c : ℝ} (hf : ContinuousAt f a)
    (h : f a = c) : Tendsto f (𝓝[s] a) (𝓝 c) :=
  h ▸ hf.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_of_eq {f g : ℝ → ℝ} {l : Filter ℝ} {c d : ℝ} (h : Tendsto g l (𝓝 d))
    (hfg : ∀ x, g x = f x) (hd : d = c) : Tendsto f l (𝓝 c) :=
  hd ▸ h.congr hfg

private lemma hasDerivAt_log_one_sub {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t :=
  ((hasDerivAt_id' t).const_sub 1).log (by linarith)

/-- Mean-value constancy helper: continuous on [a, b] with zero derivative on (a, b) implies f a = f b. -/
private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ x ∈ Icc a b, ContinuousAt f x) (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f a = f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  obtain ⟨c, -, h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
    (continuousOn_of_forall_continuousAt hc) hd
  rw [eq_comm, div_eq_zero_iff, sub_eq_zero] at h
  exact (h.resolve_right (sub_ne_zero.2 hlt.ne')).symm

/-- Limit log x * log(1 - x) -> 0 as x -> 0+. -/
private lemma tendsto_log_mul_log_one_sub :
    Tendsto (fun x : ℝ => Real.log x * Real.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((hasDerivAt_log_one_sub one_pos).tendsto_slope_zero.mono_left
    (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')).mul
    ((Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds)
  refine tendsto_of_eq h (fun x => ?_) (by simp)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp
    field_simp

/-- Limit log x * (log(1 - x))^2 -> 0 as x -> 0+. -/
private lemma tendsto_log_mul_log_one_sub_sq :
    Tendsto (fun x : ℝ => Real.log x * (Real.log (1 - x)) ^ 2) (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_eq (tendsto_log_mul_log_one_sub.mul
    (tendsto_of_cont (hasDerivAt_log_one_sub one_pos).continuousAt rfl)) (fun x => by ring)
    (by simp)

/-! ### Part 2: Polylogarithm functional equations (Euler, Landen, Spence-Kummer) -/
-- Change note (shortening): Removed: none. Rewritten: hasDerivAt_Li2_comp, hasDerivAt_Li3_comp,
-- eq_of_tendsto_nhdsGT_of_hasDerivAt_zero, Li2_euler_reflection, Li2_half, Li2_landen, Li3_landen,
-- Li3_half. Added: none.

private lemma hasDerivAt_Li2_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x)
    (habs : |g x| < 1) (hne : g x ≠ 0) :
    HasDerivAt (fun t => Li 2 (g t)) (-Real.log (1 - g x) * (g' / g x)) x :=
  ((hasDerivAt_Li2 habs hne).comp x hg).congr_deriv (by ring)

private lemma hasDerivAt_Li3_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x)
    (habs : |g x| < 1) (hne : g x ≠ 0) :
    HasDerivAt (fun t => Li 3 (g t)) (Li 2 (g x) * (g' / g x)) x :=
  ((hasDerivAt_Li3 habs hne).comp x hg).congr_deriv (by ring)

/-- Constancy on (a, b] given right-hand limit fa at a and zero derivative on (a, b). -/
private lemma eq_of_tendsto_nhdsGT_of_hasDerivAt_zero {f : ℝ → ℝ} {a b fa : ℝ} (hab : a < b)
    (hlim : Tendsto f (𝓝[>] a) (𝓝 fa)) (hc : ∀ x ∈ Ioc a b, ContinuousAt f x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f b = fa := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  exact (eq_of_hasDerivAt_zero hx.2.le (fun t ht => hc t ⟨hx.1.trans_le ht.1, ht.2⟩)
    fun t ht => hd t ⟨hx.1.trans ht.1, ht.2⟩).symm

/-- Euler reflection identity for Li2 on (0, 1). -/
private lemma Li2_euler_reflection {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Li 2 x + Li 2 (1 - x) + Real.log x * Real.log (1 - x) = Z2 := by
  have := cL2
  refine eq_of_tendsto_nhdsGT_of_hasDerivAt_zero (b := x) hx.1
    (tendsto_of_eq ((tendsto_of_cont (f := fun t => Li 2 t + Li 2 (1 - t)) (by fun_prop) rfl).add
      tendsto_log_mul_log_one_sub) (fun _ => rfl) (by simp [Li_zero, Z2]))
    (fun t ht => by fun_prop (disch := exact ne_of_gt (by linarith [ht.1, ht.2, hx.2])))
    fun t ht => ?_
  have ht1 : t < 1 := ht.2.trans hx.2
  refine (((hasDerivAt_Li2 (abs_lt.mpr ⟨by linarith [ht.1], ht1⟩) ht.1.ne').add
    (hasDerivAt_Li2_comp ((hasDerivAt_id' t).const_sub 1)
      (abs_lt.mpr ⟨by linarith, by linarith [ht.1]⟩) (by linarith))).add
    ((Real.hasDerivAt_log ht.1.ne').mul (hasDerivAt_log_one_sub ht1))).congr_deriv ?_
  rw [sub_sub_cancel]
  field_simp [ht.1.ne', (by linarith : 1 - t ≠ 0)]
  ring

private lemma Li2_half : Li 2 (1 / 2) = (1 / 2) * Z2 - (1 / 2) * (Real.log 2) ^ 2 := by
  have h := Li2_euler_reflection (x := 1 / 2) (by norm_num)
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h12, hlog] at h
  linarith

/-- Landen identity for Li2 on (-1, 1/2]. -/
private lemma Li2_landen {x : ℝ} (hx1 : -1 < x) (hx2 : x ≤ 1 / 2) :
    Li 2 x + Li 2 (-x / (1 - x)) + (1 / 2) * (Real.log (1 - x)) ^ 2 = 0 := by
  have := cL2
  have hd : ∀ t, -1 < t → t < 1 / 2 → t ≠ 0 → HasDerivAt
      (fun t => Li 2 t + Li 2 (-t / (1 - t)) + (1 / 2) * (Real.log (1 - t)) ^ 2) 0 t := by
    intro t ht1 ht2 ht0
    have h1mt : 0 < 1 - t := by linarith
    refine (((hasDerivAt_Li2 (abs_lt.mpr ⟨ht1, by linarith⟩) ht0).add
      (hasDerivAt_Li2_comp ((hasDerivAt_id' t).fun_neg.fun_div ((hasDerivAt_id' t).const_sub 1) h1mt.ne')
        (abs_lt.mpr ⟨by rw [lt_div_iff₀ h1mt]; linarith, by rw [div_lt_one h1mt]; linarith⟩)
        (div_ne_zero (neg_ne_zero.mpr ht0) h1mt.ne'))).add
      (((hasDerivAt_log_one_sub (by linarith)).fun_pow 2).const_mul (1 / 2))).congr_deriv ?_
    have h1mu : 1 - (-t / (1 - t)) = (1 - t)⁻¹ := by field_simp; ring
    rw [h1mu, Real.log_inv]
    norm_num
    field_simp
    ring
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h := eq_of_hasDerivAt_zero h.le
      (fun t ht => by fun_prop (disch := exact ne_of_gt (by linarith [ht.2])))
      fun t ht => hd t (by linarith [ht.1]) (by linarith [ht.2]) ht.2.ne
    norm_num [Li_zero] at h ⊢
    linarith
  · simp [Li_zero]
  · have h := eq_of_hasDerivAt_zero h.le
      (fun t ht => by fun_prop (disch := exact ne_of_gt (by linarith [ht.2])))
      fun t ht => hd t (by linarith [ht.1]) (by linarith [ht.2]) ht.1.ne'
    norm_num [Li_zero] at h ⊢
    linarith

/-- Landen identity for Li3 on (0, 1/2]. -/
private lemma Li3_landen {x : ℝ} (hx1 : 0 < x) (hx2 : x ≤ 1 / 2) :
    Li 3 x + Li 3 (1 - x) + Li 3 (-x / (1 - x))
      - (1 / 6) * (Real.log (1 - x)) ^ 3
      + (1 / 2) * Real.log x * (Real.log (1 - x)) ^ 2
      - Z2 * Real.log (1 - x) = Z3 := by
  have := cL3
  apply eq_of_tendsto_nhdsGT_of_hasDerivAt_zero (b := x) hx1
  · exact tendsto_of_eq ((tendsto_of_cont (f := fun t => Li 3 t + Li 3 (1 - t) + Li 3 (-t / (1 - t))
      - (1 / 6) * (Real.log (1 - t)) ^ 3 - Z2 * Real.log (1 - t)) (by fun_prop (disch := norm_num))
      rfl).add (tendsto_log_mul_log_one_sub_sq.const_mul (1 / 2))) (fun _ => by ring)
      (by simp [Li_zero, Z3])
  · exact fun t ht => by fun_prop (disch := exact ne_of_gt (by linarith [ht.1, ht.2]))
  intro t ht
  have ht12 : t < 1 / 2 := ht.2.trans_le hx2
  have h1mt : 0 < 1 - t := by linarith
  have hl1 := hasDerivAt_log_one_sub (by linarith : t < 1)
  refine ((((((hasDerivAt_Li3 (abs_lt.mpr ⟨by linarith [ht.1], by linarith⟩) ht.1.ne').add
    (hasDerivAt_Li3_comp ((hasDerivAt_id' t).const_sub 1)
      (abs_lt.mpr ⟨by linarith, by linarith [ht.1]⟩) h1mt.ne')).add
    (hasDerivAt_Li3_comp ((hasDerivAt_id' t).fun_neg.fun_div ((hasDerivAt_id' t).const_sub 1) h1mt.ne')
      (abs_lt.mpr ⟨by rw [lt_div_iff₀ h1mt]; linarith, by rw [div_lt_one h1mt]; linarith [ht.1]⟩)
      (div_ne_zero (neg_ne_zero.mpr ht.1.ne') h1mt.ne'))).sub
    ((hl1.fun_pow 3).const_mul (1 / 6))).add
    (((Real.hasDerivAt_log ht.1.ne').const_mul (1 / 2)).mul (hl1.fun_pow 2))).sub
    (hl1.const_mul Z2)).congr_deriv ?_
  have hE := Li2_euler_reflection ⟨ht.1, by linarith⟩
  have hL := Li2_landen (x := t) (by linarith [ht.1]) ht12.le
  rw [show Li 2 (1 - t) = Z2 - Li 2 t - Real.log t * Real.log (1 - t) by linarith,
    show Li 2 (-t / (1 - t)) = -Li 2 t - (1 / 2) * (Real.log (1 - t)) ^ 2 by linarith]
  field_simp [ht.1.ne']
  ring


private lemma Li3_half :
    Li 3 (1 / 2) = (7 / 8) * Z3 - (1 / 2) * Z2 * Real.log 2 + (1 / 6) * (Real.log 2) ^ 3 := by
  have h := Li3_landen (x := 1 / 2) (by norm_num) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h2, h1, hlog, Li3_neg_one] at h
  linarith

/-! #### Spence-Kummer 1-variable specialization at x = 1/2 on [1/2, 2/3] -/
-- Change note (shortening): Removed: sk_arg_Icc. Rewritten: skA, skB, skS, skA_eq_zero,
-- skB_eq_zero, skS_eq_skR, Li3_third_relation. Added: sk_cont, hasDerivAt_log_two_mul.

private noncomputable def skA (y : ℝ) : ℝ :=
  -Li 2 (2 * (1 - y) ^ 2 / y) + Li 2 (y / 2) - Li 2 (1 / (2 * y))
    + 2 * Li 2 ((1 - y) / y) - 2 * Li 2 (-y / (2 * (1 - y))) - 2 * Li 2 y
    - (Real.log (2 * (1 - y))) ^ 2

private noncomputable def skB (y : ℝ) : ℝ :=
  -2 * Li 2 (2 * (1 - y) ^ 2 / y) + 2 * Li 2 (2 * (1 - y)) + 2 * Li 2 ((1 - y) / y)
    + 2 * Li 2 (-(1 - y)) - 2 * Li 2 (-y / (2 * (1 - y)))
    - (2 * Z2 - 2 * Real.log y * Real.log (2 * (1 - y)) + (Real.log (2 * (1 - y))) ^ 2)

private noncomputable def skS (y : ℝ) : ℝ :=
  Li 3 (2 * (1 - y) ^ 2 / y) + Li 3 (y / 2) + Li 3 (1 / (2 * y))
    - 2 * Li 3 (2 * (1 - y)) - 2 * Li 3 ((1 - y) / y)
    - 2 * Li 3 (-(1 - y)) - 2 * Li 3 (-y / (2 * (1 - y)))
    - 2 * Li 3 (1 / 2) - 2 * Li 3 y

private noncomputable def skR (y : ℝ) : ℝ :=
  -2 * Z3 - 2 * Z2 * Real.log (2 * (1 - y))
    + Real.log y * (Real.log (2 * (1 - y))) ^ 2
    - (1 / 3) * (Real.log (2 * (1 - y))) ^ 3

private lemma sk_cont {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (2 / 3)) :
    ContinuousAt (fun s => g (2 * (1 - s) ^ 2 / s)) t ∧ ContinuousAt (fun s => g (s / 2)) t ∧
    ContinuousAt (fun s => g (1 / (2 * s))) t ∧ ContinuousAt (fun s => g (2 * (1 - s))) t ∧
    ContinuousAt (fun s => g ((1 - s) / s)) t ∧ ContinuousAt (fun s => g (-(1 - s))) t ∧
    ContinuousAt (fun s => g (-s / (2 * (1 - s)))) t ∧
    ContinuousAt (fun s => g (Real.log (2 * (1 - s)))) t ∧ ContinuousAt (fun s => g (Real.log s)) t := by
  have h0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
  have h1 : 2 * t ≠ 0 := ne_of_gt (by linarith [ht.1])
  have h2 : 2 * (1 - t) ≠ 0 := ne_of_gt (by linarith [ht.2])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop (disch := assumption)

private lemma sk_arg_bounds {y : ℝ} (hy : y ∈ Ioo (1 / 2 : ℝ) (2 / 3)) :
    0 < y ∧ 0 < 1 - y ∧ 0 < 2 * y - 1 ∧ 0 < 2 - y ∧
    |2 * (1 - y) ^ 2 / y| < 1 ∧ |y / 2| < 1 ∧ |1 / (2 * y)| < 1 ∧
    |2 * (1 - y)| < 1 ∧ |(1 - y) / y| < 1 ∧ |-(1 - y)| < 1 ∧
    |-y / (2 * (1 - y))| < 1 ∧ |y| < 1 := by
  have hy1 : 1 / 2 < y := hy.1
  have hy2 : y < 2 / 3 := hy.2
  have h1 : 0 < y := by linarith
  have h2 : 0 < 1 - y := by linarith
  have h3 : 0 < 2 * y - 1 := by linarith
  have h4 : 0 < 2 - y := by linarith
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (by positivity), div_lt_one h1]
    nlinarith
  · rw [abs_of_pos (by positivity)]; linarith
  · rw [abs_of_pos (by positivity), div_lt_one (by positivity)]; linarith
  · rw [abs_of_pos (by positivity)]; linarith
  · rw [abs_of_pos (by positivity), div_lt_one h1]; linarith
  · rw [abs_neg, abs_of_pos h2]; linarith
  · rw [abs_div, abs_neg, abs_of_pos h1, abs_of_pos (by positivity : 0 < 2 * (1 - y)),
        div_lt_one (by positivity)]; linarith
  · rw [abs_of_pos h1]; linarith

private lemma hasDerivAt_log_two_mul {t : ℝ} (ht : 0 < 1 - t) :
    HasDerivAt (fun s => Real.log (2 * (1 - s))) (-1 / (1 - t)) t :=
  ((((hasDerivAt_id' t).const_sub 1).const_mul 2).log (mul_pos two_pos ht).ne').congr_deriv
    (mul_div_mul_left _ _ two_ne_zero)

private lemma hasDerivAt_sk_args {y : ℝ} (hy : y ∈ Ioo (1 / 2 : ℝ) (2 / 3)) :
    HasDerivAt (fun t : ℝ => 2 * (1 - t) ^ 2 / t)
      (2 * (1 - y) ^ 2 / y * (-2 / (1 - y) - 1 / y)) y ∧
    HasDerivAt (fun t : ℝ => t / 2) (y / 2 * (1 / y)) y ∧
    HasDerivAt (fun t : ℝ => 1 / (2 * t)) (1 / (2 * y) * (-1 / y)) y ∧
    HasDerivAt (fun t : ℝ => 2 * (1 - t)) (2 * (1 - y) * (-1 / (1 - y))) y ∧
    HasDerivAt (fun t : ℝ => (1 - t) / t) ((1 - y) / y * (-1 / (1 - y) - 1 / y)) y ∧
    HasDerivAt (fun t : ℝ => -(1 - t)) (-(1 - y) * (-1 / (1 - y))) y ∧
    HasDerivAt (fun t : ℝ => -t / (2 * (1 - t)))
      (-y / (2 * (1 - y)) * (1 / y + 1 / (1 - y))) y := by
  have hy0 : y ≠ 0 := by linarith [hy.1]
  have h1y : 1 - y ≠ 0 := by linarith [hy.2]
  have hd1y : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnum : HasDerivAt (fun t : ℝ => 2 * (1 - t) ^ 2) (2 * (2 * (1 - y) * (-1))) y :=
      ((hd1y.pow 2).const_mul (2 : ℝ)).congr_deriv (by ring)
    exact (hnum.div (hasDerivAt_id y) hy0).congr_deriv
      (by simp only [id_eq]; field_simp [hy0, h1y])
  · exact ((hasDerivAt_id y).div_const (2 : ℝ)).congr_deriv (by field_simp [hy0])
  · have hden : HasDerivAt (fun t : ℝ => 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    exact ((hasDerivAt_const y (1 : ℝ)).div hden (by positivity : 2 * y ≠ 0)).congr_deriv
      (by field_simp [hy0]; ring)
  · exact (hd1y.const_mul (2 : ℝ)).congr_deriv (by field_simp [h1y])
  · exact (hd1y.div (hasDerivAt_id y) hy0).congr_deriv
      (by simp only [id_eq]; field_simp [hy0, h1y])
  · exact hd1y.neg.congr_deriv (by field_simp [h1y])
  · have hden : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) y := by
      simpa using hd1y.const_mul (2 : ℝ)
    exact ((hasDerivAt_id y).neg.div hden (by positivity : 2 * (1 - y) ≠ 0)).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; field_simp [hy0, h1y]; ring)

private lemma skA_eq_zero {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) (2 / 3)) : skA y = 0 := by
  have := cL2
  have hd : ∀ t ∈ Ioo (1 / 2 : ℝ) (2 / 3), HasDerivAt skA 0 t := by
    intro t ht
    obtain ⟨ht0, h1t, h2t1, h2mt, hb1, hb2, hb3, _, hb5, _, hb7, hb9⟩ := sk_arg_bounds ht
    obtain ⟨ha1, ha2, ha3, _, ha5, _, ha7⟩ := hasDerivAt_sk_args ht
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t
    have h2t1_ne : 2 * t - 1 ≠ 0 := ne_of_gt h2t1
    have h2mt_ne : 2 - t ≠ 0 := ne_of_gt h2mt
    have hd1 := (hasDerivAt_Li2_comp ha1 hb1 (by positivity)).neg
    have hd2 := hasDerivAt_Li2_comp ha2 hb2 (by positivity)
    have hd3 := hasDerivAt_Li2_comp ha3 hb3 (by positivity)
    have hd5 := (hasDerivAt_Li2_comp ha5 hb5 (by positivity)).const_mul (2 : ℝ)
    have hd7 := (hasDerivAt_Li2_comp ha7 hb7
      (div_ne_zero (neg_ne_zero.mpr ht_ne) (by positivity))).const_mul (2 : ℝ)
    have hd9 := (hasDerivAt_Li2 hb9 ht_ne).const_mul (2 : ℝ)
    have hdv := hasDerivAt_log_two_mul h1t
    have hdlog : HasDerivAt (fun s : ℝ => (Real.log (2 * (1 - s))) ^ 2)
        (2 * Real.log (2 * (1 - t)) * (-1 / (1 - t))) t :=
      (hdv.pow 2).congr_deriv (by ring)
    refine ((((((hd1.add hd2).sub hd3).add hd5).sub hd7).sub hd9).sub hdlog).congr_deriv ?_
    have e1 : 1 - 2 * (1 - t) ^ 2 / t = (2 * t - 1) * (2 - t) / t := by field_simp [ht_ne]; ring
    have e2 : 1 - t / 2 = (2 - t) / 2 := by ring
    have e3 : 1 - 1 / (2 * t) = (2 * t - 1) / (2 * t) := by field_simp [ht_ne]
    have e5 : 1 - (1 - t) / t = (2 * t - 1) / t := by field_simp [ht_ne]; ring
    have e7 : 1 - -t / (2 * (1 - t)) = (2 - t) / (2 * (1 - t)) := by field_simp [h1t_ne]; ring
    rw [e1, e2, e3, e5, e7]
    rw [Real.log_div (by positivity) ht_ne, Real.log_mul h2t1_ne h2mt_ne,
        Real.log_div h2mt_ne (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_div h2t1_ne (by positivity : 2 * t ≠ 0), Real.log_mul (by norm_num) ht_ne,
        Real.log_div h2t1_ne ht_ne,
        Real.log_div h2mt_ne (by positivity : 2 * (1 - t) ≠ 0),
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h1t_ne]
    field_simp [ht_ne, h1t_ne]
    ring
  rw [← eq_of_hasDerivAt_zero hy.1 (fun t ht => by
    obtain ⟨c1, c2, c3, -, c5, -, c7, -, -⟩ := sk_cont cL2 ⟨ht.1, ht.2.trans hy.2⟩
    obtain ⟨-, -, -, -, -, -, -, l1, -⟩ := sk_cont continuous_id ⟨ht.1, ht.2.trans hy.2⟩
    exact (((((c1.neg.add c2).sub c3).add (c5.const_mul 2)).sub (c7.const_mul 2)).sub
      (cL2.continuousAt.const_mul 2)).sub (l1.pow 2))
    fun t ht => hd t ⟨ht.1, ht.2.trans_le hy.2⟩]
  have hdup := Li_duplication le_rfl (x := 1 / 2) (by norm_num)
  norm_num [skA] at hdup ⊢
  linarith

private lemma skB_eq_zero {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) (2 / 3)) : skB y = 0 := by
  have := cL2
  have hd : ∀ t ∈ Ioo (1 / 2 : ℝ) (2 / 3), HasDerivAt skB 0 t := by
    intro t ht
    obtain ⟨ht0, h1t, h2t1, h2mt, hb1, _, _, hb4, hb5, hb6, hb7, _⟩ := sk_arg_bounds ht
    obtain ⟨ha1, _, _, ha4, ha5, ha6, ha7⟩ := hasDerivAt_sk_args ht
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t
    have h2t1_ne : 2 * t - 1 ≠ 0 := ne_of_gt h2t1
    have h2mt_ne : 2 - t ≠ 0 := ne_of_gt h2mt
    have hd1 := (hasDerivAt_Li2_comp ha1 hb1 (by positivity)).const_mul (-2 : ℝ)
    have hd4 := (hasDerivAt_Li2_comp ha4 hb4 (by positivity)).const_mul (2 : ℝ)
    have hd5 := (hasDerivAt_Li2_comp ha5 hb5 (by positivity)).const_mul (2 : ℝ)
    have hd6 := (hasDerivAt_Li2_comp ha6 hb6 (by linarith)).const_mul (2 : ℝ)
    have hd7 := (hasDerivAt_Li2_comp ha7 hb7
      (div_ne_zero (neg_ne_zero.mpr ht_ne) (by positivity))).const_mul (2 : ℝ)
    have hdv := hasDerivAt_log_two_mul h1t
    have hdy : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht_ne
    have hdtail : HasDerivAt (fun s : ℝ => 2 * Z2 - 2 * Real.log s * Real.log (2 * (1 - s))
        + (Real.log (2 * (1 - s))) ^ 2)
        (0 - ((2 * t⁻¹) * Real.log (2 * (1 - t)) + (2 * Real.log t) * (-1 / (1 - t)))
          + 2 * Real.log (2 * (1 - t)) * (-1 / (1 - t))) t := by
      have hm1 := (hdy.const_mul (2 : ℝ)).mul hdv
      have hp1 : HasDerivAt (fun s : ℝ => (Real.log (2 * (1 - s))) ^ 2)
          (2 * Real.log (2 * (1 - t)) * (-1 / (1 - t))) t := (hdv.pow 2).congr_deriv (by ring)
      exact ((hasDerivAt_const t (2 * Z2)).sub hm1).add hp1
    refine ((((((hd1.add hd4).add hd5).add hd6).sub hd7)).sub hdtail).congr_deriv ?_
    have e1 : 1 - 2 * (1 - t) ^ 2 / t = (2 * t - 1) * (2 - t) / t := by field_simp [ht_ne]; ring
    have e4 : 1 - 2 * (1 - t) = 2 * t - 1 := by ring
    have e5 : 1 - (1 - t) / t = (2 * t - 1) / t := by field_simp [ht_ne]; ring
    have e6 : 1 - -(1 - t) = 2 - t := by ring
    have e7 : 1 - -t / (2 * (1 - t)) = (2 - t) / (2 * (1 - t)) := by field_simp [h1t_ne]; ring
    rw [e1, e4, e5, e6, e7]
    rw [Real.log_div (by positivity) ht_ne, Real.log_mul h2t1_ne h2mt_ne,
        Real.log_div h2t1_ne ht_ne,
        Real.log_div h2mt_ne (by positivity : 2 * (1 - t) ≠ 0),
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h1t_ne]
    field_simp [ht_ne, h1t_ne]
    ring
  rw [← eq_of_hasDerivAt_zero hy.1 (fun t ht => by
    obtain ⟨c1, -, -, c4, c5, c6, c7, -, -⟩ := sk_cont cL2 ⟨ht.1, ht.2.trans hy.2⟩
    obtain ⟨-, -, -, -, -, -, -, l1, l2⟩ := sk_cont continuous_id ⟨ht.1, ht.2.trans hy.2⟩
    exact (((((c1.const_mul (-2)).add (c4.const_mul 2)).add (c5.const_mul 2)).add
      (c6.const_mul 2)).sub (c7.const_mul 2)).sub ((continuousAt_const.sub ((l2.const_mul 2).mul
      l1)).add (l1.pow 2)))
    fun t ht => hd t ⟨ht.1, ht.2.trans_le hy.2⟩]
  norm_num [skB, Z2]

private lemma skS_eq_skR : skS (2 / 3) = skR (2 / 3) := by
  have := cL3
  have hd : ∀ t ∈ Ioo (1 / 2 : ℝ) (2 / 3), HasDerivAt (fun s => skS s - skR s) 0 t := by
    intro t ht
    obtain ⟨ht0, h1t, _, _, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb9⟩ := sk_arg_bounds ht
    obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := hasDerivAt_sk_args ht
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t
    have hd1 := hasDerivAt_Li3_comp ha1 hb1 (by positivity)
    have hd2 := hasDerivAt_Li3_comp ha2 hb2 (by positivity)
    have hd3 := hasDerivAt_Li3_comp ha3 hb3 (by positivity)
    have hd4 := (hasDerivAt_Li3_comp ha4 hb4 (by positivity)).const_mul (2 : ℝ)
    have hd5 := (hasDerivAt_Li3_comp ha5 hb5 (by positivity)).const_mul (2 : ℝ)
    have hd6 := (hasDerivAt_Li3_comp ha6 hb6 (by linarith)).const_mul (2 : ℝ)
    have hd7 := (hasDerivAt_Li3_comp ha7 hb7
      (div_ne_zero (neg_ne_zero.mpr ht_ne) (by positivity))).const_mul (2 : ℝ)
    have hd8 := hasDerivAt_const t (2 * Li 3 (1 / 2))
    have hd9 := (hasDerivAt_Li3 hb9 ht_ne).const_mul (2 : ℝ)
    have hdS := (((((((hd1.add hd2).add hd3).sub hd4).sub hd5).sub hd6).sub hd7).sub hd8).sub hd9
    have hdv := hasDerivAt_log_two_mul h1t
    have hdy : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht_ne
    have hdR1 := (hasDerivAt_const t (-2 * Z3)).sub (hdv.const_mul (2 * Z2))
    have hdR2 : HasDerivAt (fun s : ℝ => Real.log s * (Real.log (2 * (1 - s))) ^ 2)
        (t⁻¹ * (Real.log (2 * (1 - t))) ^ 2
          + Real.log t * (2 * Real.log (2 * (1 - t)) * (-1 / (1 - t)))) t :=
      (hdy.mul (hdv.pow 2)).congr_deriv (by dsimp only [Pi.pow_apply]; ring)
    have hdR3 : HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) * (Real.log (2 * (1 - s))) ^ 3)
        ((1 / 3 : ℝ) * (3 * (Real.log (2 * (1 - t))) ^ 2 * (-1 / (1 - t)))) t :=
      ((hdv.pow 3).const_mul (1 / 3 : ℝ)).congr_deriv (by ring)
    have hdR := (hdR1.add hdR2).sub hdR3
    refine (hdS.sub hdR).congr_deriv ?_
    have hcomb : skA t / t + skB t / (1 - t) = 0 := by
      rw [skA_eq_zero (Ioo_subset_Icc_self ht), skB_eq_zero (Ioo_subset_Icc_self ht)]; ring
    dsimp [skA, skB] at hcomb
    have r1 : (2 * (1 - t) ^ 2 / t * (-2 / (1 - t) - 1 / t)) / (2 * (1 - t) ^ 2 / t) =
        -2 / (1 - t) - 1 / t := by field_simp [ht_ne, h1t_ne]
    have r2 : (t / 2 * (1 / t)) / (t / 2) = 1 / t := by field_simp [ht_ne]
    have r3 : (1 / (2 * t) * (-1 / t)) / (1 / (2 * t)) = -1 / t := by field_simp [ht_ne]
    have r4 : (2 * (1 - t) * (-1 / (1 - t))) / (2 * (1 - t)) = -1 / (1 - t) := by field_simp [h1t_ne]
    have r5 : ((1 - t) / t * (-1 / (1 - t) - 1 / t)) / ((1 - t) / t) =
        -1 / (1 - t) - 1 / t := by field_simp [ht_ne, h1t_ne]
    have r6 : (-(1 - t) * (-1 / (1 - t))) / -(1 - t) = -1 / (1 - t) := by field_simp [h1t_ne]
    have r7 : (-t / (2 * (1 - t)) * (1 / t + 1 / (1 - t))) / (-t / (2 * (1 - t))) =
        1 / t + 1 / (1 - t) := by field_simp [ht_ne, h1t_ne]
    rw [r1, r2, r3, r4, r5, r6, r7]
    have hdiff :
      (Li 2 (2 * (1 - t) ^ 2 / t) * (-2 / (1 - t) - 1 / t) + Li 2 (t / 2) * (1 / t) +
        Li 2 (1 / (2 * t)) * (-1 / t) - 2 * (Li 2 (2 * (1 - t)) * (-1 / (1 - t))) -
        2 * (Li 2 ((1 - t) / t) * (-1 / (1 - t) - 1 / t)) -
        2 * (Li 2 (-(1 - t)) * (-1 / (1 - t))) -
        2 * (Li 2 (-t / (2 * (1 - t))) * (1 / t + 1 / (1 - t))) - 0 - 2 * (Li 2 t / t) -
      (0 - 2 * Z2 * (-1 / (1 - t)) +
        (t⁻¹ * Real.log (2 * (1 - t)) ^ 2 + Real.log t * (2 * Real.log (2 * (1 - t)) * (-1 / (1 - t)))) -
        1 / 3 * (3 * Real.log (2 * (1 - t)) ^ 2 * (-1 / (1 - t)))))
      = ((-Li 2 (2 * (1 - t) ^ 2 / t) + Li 2 (t / 2) - Li 2 (1 / (2 * t))
          + 2 * Li 2 ((1 - t) / t) - 2 * Li 2 (-t / (2 * (1 - t))) - 2 * Li 2 t
          - (Real.log (2 * (1 - t))) ^ 2) / t
        + (-2 * Li 2 (2 * (1 - t) ^ 2 / t) + 2 * Li 2 (2 * (1 - t)) + 2 * Li 2 ((1 - t) / t)
          + 2 * Li 2 (-(1 - t)) - 2 * Li 2 (-t / (2 * (1 - t)))
          - (2 * Z2 - 2 * Real.log t * Real.log (2 * (1 - t)) + (Real.log (2 * (1 - t))) ^ 2)) / (1 - t)) := by
      field_simp [ht_ne, h1t_ne]
      ring
    linarith [hcomb, hdiff]
  have h := eq_of_hasDerivAt_zero (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3) (fun t ht => by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, -, -⟩ := sk_cont cL3 ht
    obtain ⟨-, -, -, -, -, -, -, l1, l2⟩ := sk_cont continuous_id ht
    exact ((((((((c1.add c2).add c3).sub (c4.const_mul 2)).sub (c5.const_mul 2)).sub (c6.const_mul 2)).sub (c7.const_mul 2)).sub continuousAt_const).sub (cL3.continuousAt.const_mul 2)).sub (((continuousAt_const.sub (l1.const_mul _)).add (l2.mul (l1.pow 2))).sub ((l1.pow 3).const_mul _))) hd
  have hdup := Li_duplication (by norm_num : 2 ≤ 3) (x := 1 / 2) (by norm_num)
  have h0 : skS (1 / 2) - skR (1 / 2) = 0 := by
    norm_num [skS, skR, Z3] at hdup ⊢
    linarith
  linarith

/-- Key trilogarithm relation: 2 * Li 3(1/3) - Li 3(-1/3) = (13/6)*Z3 - Z2*log 3 + (1/6)*(log 3)^3. -/
private lemma Li3_third_relation :
    2 * Li 3 (1 / 3) - Li 3 (-1 / 3) = (13 / 6) * Z3 - Z2 * Real.log 3 + (1 / 6) * (Real.log 3) ^ 3 := by
  have hSK := skS_eq_skR
  dsimp [skS, skR] at hSK
  have hL3 := Li3_landen (x := 1 / 3) (by norm_num) (by norm_num)
  have hL4 := Li3_landen (x := 1 / 4) (by norm_num) (by norm_num)
  have hdup := Li_duplication (by norm_num : 2 ≤ 3) (x := 1 / 2) (by norm_num)
  have hhalf := Li3_half
  have hlog23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  norm_num [Li3_neg_one] at hSK hL3 hL4 hdup
  rw [hlog23] at hSK hL3
  rw [hlog13] at hL3
  rw [hlog34, hlog14] at hL4
  linarith [hSK, hL3, hL4, hdup, hhalf]

/-! ### Part 3: Explicit antiderivatives G, H and evaluation of doubleSum -/
-- Change note (shortening): Removed: continuousAt_antiderivG, continuousAt_antiderivH. Rewritten:
-- F1, F2, F3, antiderivH, antiderivH_half_sub, hasDerivAt_F1, hasDerivAt_F2, hasDerivAt_F3,
-- hasDerivAt_antiderivG, hasDerivAt_antiderivH, tendsto_F1_nhdsGT_zero, tendsto_F2_nhdsLT_one,
-- tendsto_F3_nhdsLT_one, tendsto_antiderivG_nhdsGT_zero, tendsto_antiderivH_nhdsGT_zero,
-- dsIntegrand, dsIntegrand_eq, continuousOn_dsIntegrand, integral_dsIntegrand,
-- doubleSum_eq_integral. Added: none.

private noncomputable def F1 (u : ℝ) : ℝ :=
  Real.log u * (Real.log (1 - u)) ^ 2 + 2 * Li 2 (1 - u) * Real.log (1 - u) - 2 * Li 3 (1 - u)

private noncomputable def F2 (v : ℝ) : ℝ :=
  -(Real.log v) ^ 2 * Real.log (1 - v) - 2 * Real.log v * Li 2 v + 2 * Li 3 v

private noncomputable def F3 (v : ℝ) : ℝ :=
  (Real.log v) ^ 2 * Real.log (1 + v) + 2 * Real.log v * Li 2 (-v) - 2 * Li 3 (-v)

private noncomputable def antiderivG (t : ℝ) : ℝ :=
  (1 / 4) * (-F2 ((1 - t) / (1 + t)) - F3 ((1 - t) / (1 + t)) - (1 / 2) * F1 (t ^ 2))

private noncomputable def antiderivH (t : ℝ) : ℝ :=
  -Li 3 (-t) + Li 2 (-t) * Real.log (1 - t) - antiderivG t

private lemma antiderivH_half_sub :
    antiderivH (1 / 2) - (5 / 8) * Z3 = (13 / 24) * Z3 := by
  have l12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have l13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have l14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have l23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have l32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have l34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have l43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have d2 := Li_duplication le_rfl (x := 1 / 2) (by norm_num)
  have d3 := Li_duplication (by norm_num : 2 ≤ 3) (x := 1 / 2) (by norm_num)
  have e4 := Li2_euler_reflection (x := 1 / 4) (by norm_num)
  have m2 := Li2_landen (x := -1 / 2) (by norm_num) (by norm_num)
  have q4 := Li2_landen (x := 1 / 4) (by norm_num) (by norm_num)
  have t4 := Li3_landen (x := 1 / 4) (by norm_num) (by norm_num)
  have h3 := Li3_third_relation
  have h2h := Li2_half
  norm_num at d2 d3 e4 m2 q4 t4 h3
  rw [l14, l34] at e4 t4
  rw [l34] at q4
  rw [l32] at m2
  rw [show antiderivH (1 / 2) = -Li 3 (-(1 / 2)) - Real.log 2 * Li 2 (-(1 / 2)) + 1 / 4 * F2 (1 / 3)
      + 1 / 4 * F3 (1 / 3) + 1 / 8 * F1 (1 / 4) by
    rw [antiderivH, antiderivG, show (1 - 1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 by norm_num,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, l12]
    ring,
    F1, F2, F3, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, l13, l14, l23, l34, l43,
    show Li 2 (1 / 3) = -Li 2 (-(1 / 2)) - 1 / 2 * (Real.log 3 - Real.log 2) ^ 2 by linarith,
    show Li 2 (-(1 / 3)) = -Z2 + Real.log 2 ^ 2 - 2 * Li 2 (-(1 / 2))
      - 1 / 2 * (Real.log 3 - 2 * Real.log 2) ^ 2 by linarith,
    show Li 2 (3 / 4) = Real.log 2 ^ 2 - 2 * Li 2 (-(1 / 2))
      + 2 * Real.log 2 * (Real.log 3 - 2 * Real.log 2) by linarith,
    show Li 3 (3 / 4) = Z3 - 4 * Li 3 (1 / 2) - 4 * Li 3 (-(1 / 2)) - Li 3 (-(1 / 3))
      + 1 / 6 * (Real.log 3 - 2 * Real.log 2) ^ 3 + Real.log 2 * (Real.log 3 - 2 * Real.log 2) ^ 2
      + Z2 * (Real.log 3 - 2 * Real.log 2) by linarith, Li3_half]
  linear_combination (1 / 4 : ℝ) * h3

private lemma hasDerivAt_F1 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt F1 ((Real.log (1 - u)) ^ 2 / u) u := by
  have hu0 : u ≠ 0 := ne_of_gt hu.1
  have h1u : 1 - u ≠ 0 := by linarith [hu.2]
  have h1u_abs : |1 - u| < 1 := abs_lt.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hlu : HasDerivAt (fun s => Real.log s) u⁻¹ u := Real.hasDerivAt_log hu0
  have hl1u := hasDerivAt_log_one_sub hu.2
  have hLi2 := hasDerivAt_Li2_comp ((hasDerivAt_id' u).const_sub 1) h1u_abs h1u
  have hLi3 := hasDerivAt_Li3_comp ((hasDerivAt_id' u).const_sub 1) h1u_abs h1u
  have hd1 := hlu.mul (hl1u.pow 2)
  have hd2 := (hLi2.const_mul (2 : ℝ)).mul hl1u
  have hd3 := hLi3.const_mul (2 : ℝ)
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  have hsub : 1 - (1 - u) = u := by ring
  rw [hsub]
  dsimp only [Pi.pow_apply]
  field_simp [hu0, h1u]
  ring

private lemma hasDerivAt_F2 {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt F2 ((Real.log v) ^ 2 / (1 - v)) v := by
  have hv0 : v ≠ 0 := ne_of_gt hv.1
  have h1v : 1 - v ≠ 0 := by linarith [hv.2]
  have hv_abs : |v| < 1 := abs_lt.mpr ⟨by linarith [hv.1], hv.2⟩
  have hlv : HasDerivAt (fun s => Real.log s) v⁻¹ v := Real.hasDerivAt_log hv0
  have hl1v := hasDerivAt_log_one_sub hv.2
  have hLi2 : HasDerivAt (Li 2) (-Real.log (1 - v) / v) v := hasDerivAt_Li2 hv_abs hv0
  have hLi3 : HasDerivAt (Li 3) (Li 2 v / v) v := hasDerivAt_Li3 hv_abs hv0
  have hd1 := (hlv.pow 2).neg.mul hl1v
  have hd2 := (hlv.const_mul (2 : ℝ)).mul hLi2
  have hd3 := hLi3.const_mul (2 : ℝ)
  refine ((hd1.sub hd2).add hd3).congr_deriv ?_
  dsimp only [Pi.neg_apply, Pi.pow_apply]
  field_simp [hv0, h1v]
  ring

private lemma hasDerivAt_F3 {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt F3 ((Real.log v) ^ 2 / (1 + v)) v := by
  have hv0 : v ≠ 0 := ne_of_gt hv.1
  have h1v : 1 + v ≠ 0 := by linarith [hv.1]
  have hmv_abs : |-v| < 1 := by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith [hv.1], hv.2⟩
  have hlv : HasDerivAt (fun s => Real.log s) v⁻¹ v := Real.hasDerivAt_log hv0
  have hl1v := ((hasDerivAt_id' v).const_add 1).log h1v
  have hLi2 := hasDerivAt_Li2_comp (hasDerivAt_id' v).fun_neg hmv_abs (neg_ne_zero.mpr hv0)
  have hLi3 := hasDerivAt_Li3_comp (hasDerivAt_id' v).fun_neg hmv_abs (neg_ne_zero.mpr hv0)
  have hd1 := (hlv.pow 2).mul hl1v
  have hd2 := (hlv.const_mul (2 : ℝ)).mul hLi2
  have hd3 := hLi3.const_mul (2 : ℝ)
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  have hadd : 1 - -v = 1 + v := by ring
  rw [hadd]
  dsimp only [Pi.pow_apply]
  field_simp [hv0, h1v]
  ring

private lemma hasDerivAt_antiderivG {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt antiderivG (-Real.log (1 - t) * Real.log (1 + t) / t) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt
  have h1pt_ne : 1 + t ≠ 0 := ne_of_gt h1pt
  set w : ℝ := (1 - t) / (1 + t)
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨div_pos h1mt h1pt, (div_lt_one h1pt).mpr (by linarith)⟩
  have ht2I : t ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos ht0, by nlinarith⟩
  have hdw := ((hasDerivAt_id' t).const_sub 1).fun_div ((hasDerivAt_id' t).const_add 1) h1pt_ne
  have hF2 := ((hasDerivAt_F2 hwI).comp t hdw).neg
  have hF3 := (hasDerivAt_F3 hwI).comp t hdw
  have hF1 := ((hasDerivAt_F1 ht2I).comp (h := fun s : ℝ => s ^ 2) t (hasDerivAt_pow 2 t)).const_mul (1 / 2 : ℝ)
  refine (((hF2.sub hF3).sub hF1).const_mul (1 / 4 : ℝ)).congr_deriv ?_
  have h1mw : 1 - w = 2 * t / (1 + t) := by dsimp [w]; field_simp [h1pt_ne]; ring
  have h1pw : 1 + w = 2 / (1 + t) := by dsimp [w]; field_simp [h1pt_ne]; ring
  have h1mt2 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have hlogw : Real.log w = Real.log (1 - t) - Real.log (1 + t) :=
    Real.log_div h1mt_ne h1pt_ne
  have hlog1mt2 : Real.log (1 - t ^ 2) = Real.log (1 - t) + Real.log (1 + t) := by
    rw [h1mt2, Real.log_mul h1mt_ne h1pt_ne]
  rw [h1mw, h1pw, hlogw, hlog1mt2]
  field_simp [ht_ne, h1pt_ne]
  ring

private lemma hasDerivAt_antiderivH {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt antiderivH (-Li 2 (-t) / (t * (1 - t))) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have h1mt_ne : 1 - t ≠ 0 := by linarith
  have hmt_abs : |-t| < 1 := by rw [abs_neg, abs_of_pos ht0]; exact ht1
  have h1 := (hasDerivAt_Li3_comp (hasDerivAt_id' t).fun_neg hmt_abs (neg_ne_zero.mpr ht_ne)).fun_neg
  have h2 := (hasDerivAt_Li2_comp (hasDerivAt_id' t).fun_neg hmt_abs (neg_ne_zero.mpr ht_ne)).mul
    (hasDerivAt_log_one_sub ht1)
  refine ((h1.add h2).sub (hasDerivAt_antiderivG ht)).congr_deriv ?_
  have hadd : 1 - -t = 1 + t := by ring
  rw [hadd]
  field_simp [ht_ne, h1mt_ne]
  ring

private lemma tendsto_F1_nhdsGT_zero : Tendsto F1 (𝓝[>] 0) (𝓝 (-2 * Z3)) := by
  have := cL2
  have := cL3
  exact tendsto_of_eq (tendsto_log_mul_log_one_sub_sq.add (tendsto_of_cont (f := fun u =>
    2 * Li 2 (1 - u) * Real.log (1 - u) - 2 * Li 3 (1 - u)) (by fun_prop (disch := norm_num)) rfl))
    (fun u => by simp only [F1]; ring) (by simp [Z3])

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun v : ℝ => (1 : ℝ) - v) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun v : ℝ => (1 : ℝ) - v) (𝓝 1) (𝓝 ((1 : ℝ) - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with v hv
    show 0 < 1 - v
    linarith [show v < 1 from hv]

private lemma tendsto_F2_nhdsLT_one : Tendsto F2 (𝓝[<] 1) (𝓝 (2 * Z3)) := by
  have := cL2
  have := cL3
  exact tendsto_of_eq ((tendsto_log_mul_log_one_sub_sq.comp tendsto_one_sub_nhdsLT_one).neg.add
    (tendsto_of_cont (f := fun v => -2 * Real.log v * Li 2 v + 2 * Li 3 v)
      (by fun_prop (disch := norm_num)) rfl))
    (fun v => by simp only [F2, Function.comp, sub_sub_cancel]; ring) (by simp [Z3])

private lemma tendsto_F3_nhdsLT_one : Tendsto F3 (𝓝[<] 1) (𝓝 ((3 / 2) * Z3)) := by
  have := cL2
  have := cL3
  exact tendsto_of_cont (by unfold F3; fun_prop (disch := norm_num))
    (by simp [F3, Li3_neg_one]; ring)

private lemma tendsto_antiderivG_nhdsGT_zero :
    Tendsto antiderivG (𝓝[>] 0) (𝓝 (-(5 / 8) * Z3)) := by
  have hw : Tendsto (fun t : ℝ => (1 - t) / (1 + t)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_cont (by fun_prop (disch := norm_num)) (by norm_num)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show (1 - t) / (1 + t) < 1
    rw [div_lt_one (by linarith)]; linarith
  have ht2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_cont (by fun_prop) (by norm_num))
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact pow_pos (show (0 : ℝ) < t from ht) 2)
  exact tendsto_of_eq ((((tendsto_F2_nhdsLT_one.comp hw).neg.sub (tendsto_F3_nhdsLT_one.comp hw)).sub
    ((tendsto_F1_nhdsGT_zero.comp ht2).const_mul (1 / 2))).const_mul (1 / 4)) (fun _ => rfl) (by ring)

private lemma tendsto_antiderivH_nhdsGT_zero :
    Tendsto antiderivH (𝓝[>] 0) (𝓝 ((5 / 8) * Z3)) := by
  have := cL2
  have := cL3
  exact tendsto_of_eq ((tendsto_of_cont (f := fun t => -Li 3 (-t) + Li 2 (-t) * Real.log (1 - t))
    (by fun_prop (disch := norm_num)) rfl).sub tendsto_antiderivG_nhdsGT_zero) (fun _ => rfl)
    (by simp [Li_zero])

/-- Smooth integrand on [0, 1/2] agreeing with -Li 2(-t) / (t * (1 - t)) on (0, 1/2]. -/
private noncomputable def dsIntegrand (t : ℝ) : ℝ :=
  (∑' k : ℕ, (-t) ^ k / ((k : ℝ) + 1) ^ 2) / (1 - t)

private lemma dsIntegrand_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    dsIntegrand t = -Li 2 (-t) / (t * (1 - t)) := by
  rw [dsIntegrand, Li_eq (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2.le),
    show (∑' k : ℕ, (-t) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) = -t * ∑' k : ℕ, (-t) ^ k / ((k : ℝ) + 1) ^ 2 by
      rw [← tsum_mul_left]; congr 1; ext k; rw [pow_succ]; ring]
  field_simp [ht.1.ne', (by linarith [ht.2] : 1 - t ≠ 0)]

private lemma continuousOn_dsIntegrand : ContinuousOn dsIntegrand (Icc (0 : ℝ) (1 / 2)) :=
  (continuousOn_tsum (fun k => by fun_prop) (summable_inv_pow le_rfl) fun k t ht =>
    norm_term_le (by rw [abs_neg, abs_of_nonneg ht.1]; linarith [ht.2])).div (by fun_prop)
    fun t ht => ne_of_gt (by linarith [ht.2])

private lemma integral_dsIntegrand :
    ∫ t in (0 : ℝ)..(1 / 2), dsIntegrand t = (13 / 24) * Z3 := by
  have hint : IntervalIntegrable dsIntegrand volume (0 : ℝ) (1 / 2) :=
    continuousOn_dsIntegrand.intervalIntegrable_of_Icc (by norm_num)
  have hFTC : ∫ t in (0 : ℝ)..(1 / 2), dsIntegrand t = antiderivH (1 / 2) - (5 / 8) * Z3 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num)
      (fun t ht => ?_) hint tendsto_antiderivH_nhdsGT_zero ?_
    · rw [dsIntegrand_eq ⟨ht.1, by linarith [ht.2]⟩]
      exact hasDerivAt_antiderivH ⟨ht.1, by linarith [ht.2]⟩
    · exact (hasDerivAt_antiderivH (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hFTC, antiderivH_half_sub]

private lemma doubleSum_eq_integral :
    OMA.S_arxiv_2004_06232.doubleSum = ∫ t in (0 : ℝ)..(1 / 2), dsIntegrand t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  set μ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
  -- Step 1: For each k, evaluate inner sum via dominated convergence on Ioc 0 (1/2)
  have hinner : ∀ k : ℕ,
      (∑' i : ℕ, (1 : ℝ) / (((k : ℝ) + 1 + i) * (2 : ℝ) ^ (k + 1 + i))) =
      ∫ t, t ^ k / (1 - t) ∂μ := by
    intro k
    have hsum : HasSum (fun i : ℕ => ∫ t, t ^ (k + i) ∂μ) (∫ t, t ^ k / (1 - t) ∂μ) := by
      refine MeasureTheory.hasSum_integral_of_dominated_convergence
        (bound := fun i _ => (1 / 2 : ℝ) ^ i)
        (fun i => (continuous_pow (k + i)).aestronglyMeasurable)
        (fun i => ?_) ?_ ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_pow, abs_of_pos ht.1, pow_add]
        have htk : t ^ k ≤ 1 := pow_le_one₀ ht.1.le (by linarith [ht.2])
        have hti : t ^ i ≤ (1 / 2 : ℝ) ^ i := pow_le_pow_left₀ ht.1.le ht.2 i
        nlinarith [pow_nonneg ht.1.le i, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i]
      · exact ae_of_all _ (fun _ => summable_geometric_of_lt_one (by norm_num) (by norm_num))
      · exact integrable_const _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hg := (hasSum_geometric_of_lt_one ht.1.le (by linarith [ht.2])).mul_left (t ^ k)
        have heq : (fun i : ℕ => t ^ (k + i)) = fun i => t ^ k * t ^ i := by ext i; rw [pow_add]
        rw [heq, div_eq_mul_inv]
        exact hg
    have hterm : ∀ i : ℕ, ∫ t, t ^ (k + i) ∂μ =
        (1 : ℝ) / (((k : ℝ) + 1 + i) * (2 : ℝ) ^ (k + 1 + i)) := by
      intro i
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_pow]
      have hne : ((k + i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hexp : k + i + 1 = k + 1 + i := by omega
      rw [zero_pow (by omega), sub_zero, hexp, one_div_pow]
      push_cast
      field_simp
      ring
    rw [← hsum.tsum_eq]
    congr 1; ext i
    exact (hterm i).symm
  -- Step 2: Outer sum via dominated convergence on Ioc 0 (1/2)
  have houter : HasSum
      (fun k : ℕ => ∫ t, ((-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) * (t ^ k / (1 - t)) ∂μ)
      (∫ t, dsIntegrand t ∂μ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (bound := fun k _ => (2 : ℝ) / ((k : ℝ) + 1) ^ 2)
      (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · refine ((continuousOn_const.mul ((continuousOn_pow k).div
        (continuousOn_const.sub continuousOn_id) (fun t ht => by dsimp; linarith [ht.2])))).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_pow, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
          abs_of_pos ht.1, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
      have htk : t ^ k ≤ 1 := pow_le_one₀ ht.1.le (by linarith [ht.2])
      have h1mt : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      have hdiv : t ^ k / (1 - t) ≤ 2 := by
        rw [div_le_iff₀ (by linarith [ht.2])]; linarith
      calc 1 / ((k : ℝ) + 1) ^ 2 * (t ^ k / (1 - t))
          ≤ 1 / ((k : ℝ) + 1) ^ 2 * 2 := by gcongr
        _ = 2 / ((k : ℝ) + 1) ^ 2 := by ring
    · refine ae_of_all _ (fun _ => ?_)
      have heq : (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 1) ^ 2) =
          fun k : ℕ => (2 : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := by ext k; ring
      rw [heq]
      exact (summable_inv_pow le_rfl).mul_left (2 : ℝ)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have heq : (fun k : ℕ => (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 * (t ^ k / (1 - t))) =
          fun k : ℕ => (-t) ^ k / ((k : ℝ) + 1) ^ 2 / (1 - t) := by ext k; rw [neg_pow]; ring
      rw [heq]
      exact ((summable_inv_pow le_rfl).of_norm_bounded fun k => norm_term_le
        (by rw [abs_neg, abs_of_pos ht.1]; linarith [ht.2])).hasSum.div_const (1 - t)
  rw [OMA.S_arxiv_2004_06232.doubleSum, ← houter.tsum_eq]
  congr 1; ext k
  rw [tsum_mul_left, hinner k, integral_const_mul]

private lemma doubleSum_eval :
    OMA.S_arxiv_2004_06232.doubleSum = (13 / 24) * Z3 := by
  rw [doubleSum_eq_integral, integral_dsIntegrand]

/-! ### Part 4: Evaluation of tripleIntegral via Tonelli/Fubini and FTC -/
-- Change note (shortening): Removed: tendsto_K1_nhdsGT_one. Rewritten: K1, hasDerivAt_K1,
-- integral_part1, triple_inner_z, integrableOn_swappedH, integral_swappedH, tripleIntegral_eval.
-- Added: continuousOn_part1.

private noncomputable def K1 (u : ℝ) : ℝ :=
  Real.log u * Li 2 (-1 / u) + Li 3 (-1 / u)

private lemma hasDerivAt_K1 {u : ℝ} (hu : 1 < u) :
    HasDerivAt K1 (Real.log u * (Real.log (u + 1) - Real.log u) / u) u := by
  have hu0 : 0 < u := by linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1u : 0 < u + 1 := by linarith
  have h1u_ne : u + 1 ≠ 0 := ne_of_gt h1u
  have harg_abs : |-1 / u| < 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos hu0, div_lt_one hu0]; exact hu
  have harg_ne : -1 / u ≠ 0 := div_ne_zero (by norm_num) hu_ne
  have harg := (hasDerivAt_const u (-1 : ℝ)).fun_div (hasDerivAt_id' u) hu_ne
  refine (((Real.hasDerivAt_log hu_ne).mul (hasDerivAt_Li2_comp harg harg_abs harg_ne)).add
    (hasDerivAt_Li3_comp harg harg_abs harg_ne)).congr_deriv ?_
  have h1m : 1 - -1 / u = (u + 1) / u := by field_simp [hu_ne]; ring
  rw [h1m, Real.log_div h1u_ne hu_ne]
  field_simp [hu_ne]
  ring

private lemma continuousOn_part1 :
    ContinuousOn (fun u : ℝ => Real.log u * (Real.log (u + 1) - Real.log u) / u) (Icc 1 2) :=
  continuousOn_of_forall_continuousAt fun u hu => by
    fun_prop (disch := exact ne_of_gt (by linarith [hu.1]))

private lemma integral_part1 :
    ∫ u in Ioc (1 : ℝ) 2, Real.log u * (Real.log (u + 1) - Real.log u) / u =
      Real.log 2 * Li 2 (-1 / 2) + Li 3 (-1 / 2) - Li 3 (-1) := by
  have := cL2
  have := cL3
  rw [← intervalIntegral.integral_of_le one_le_two,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le one_le_two
      (continuousOn_of_forall_continuousAt fun u hu => by
        unfold K1; fun_prop (disch := exact ne_of_gt (by linarith [hu.1])))
      (fun u hu => hasDerivAt_K1 hu.1) (continuousOn_part1.intervalIntegrable_of_Icc one_le_two)]
  norm_num [K1]

private lemma hasDerivAt_neg_antiderivG_inv {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun s : ℝ => -antiderivG (1 / s))
      ((Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u) u := by
  have hu0 : 0 < u := by linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have hum1 : 0 < u - 1 := by linarith
  have hup1 : 0 < u + 1 := by linarith
  have hinvI : 1 / u ∈ Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hu0, (div_lt_one hu0).mpr hu⟩
  have hdinv : HasDerivAt (fun s : ℝ => (1 : ℝ) / s) (-1 / u ^ 2) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) hu_ne
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hcomp := ((hasDerivAt_antiderivG hinvI).comp (h := fun s : ℝ => (1 : ℝ) / s) u hdinv).neg
  refine hcomp.congr_deriv ?_
  have e1 : 1 - 1 / u = (u - 1) / u := by field_simp [hu_ne]
  have e2 : 1 + 1 / u = (u + 1) / u := by field_simp [hu_ne]
  rw [e1, e2, Real.log_div (ne_of_gt hum1) hu_ne, Real.log_div (ne_of_gt hup1) hu_ne]
  field_simp [hu_ne]
  ring

private lemma tendsto_neg_antiderivG_inv_atTop :
    Tendsto (fun u : ℝ => -antiderivG (1 / u)) atTop (𝓝 ((5 / 8) * Z3)) := by
  have hinv : Tendsto (fun u : ℝ => (1 : ℝ) / u) atTop (𝓝[>] 0) := by
    simpa [one_div] using (tendsto_inv_atTop_nhdsGT_zero : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝[>] 0))
  have h := (tendsto_antiderivG_nhdsGT_zero.comp hinv).neg
  rw [show -(-(5 / 8) * Z3) = (5 / 8) * Z3 by ring] at h
  exact h

private lemma part2_nonneg {u : ℝ} (hu : 1 < u) :
    0 ≤ (Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u := by
  have h1 : 0 ≤ Real.log u - Real.log (u - 1) :=
    sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have h2 : 0 ≤ Real.log (u + 1) - Real.log u :=
    sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  positivity

private lemma integrableOn_part2 :
    IntegrableOn
      (fun u : ℝ => (Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u)
      (Ioi 2) volume :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_neg_antiderivG_inv (by norm_num : (1 : ℝ) < 2)).continuousAt.continuousWithinAt
    (fun u hu => hasDerivAt_neg_antiderivG_inv (by linarith [show (2 : ℝ) < u from hu]))
    (fun u hu => part2_nonneg (by linarith [show (2 : ℝ) < u from hu]))
    tendsto_neg_antiderivG_inv_atTop

private lemma integral_part2 :
    ∫ u in Ioi (2 : ℝ), (Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u =
      (5 / 8) * Z3 + antiderivG (1 / 2) := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_neg_antiderivG_inv (by norm_num : (1 : ℝ) < 2)).continuousAt.continuousWithinAt
    (fun u hu => hasDerivAt_neg_antiderivG_inv (by linarith [show (2 : ℝ) < u from hu]))
    (fun u hu => part2_nonneg (by linarith [show (2 : ℝ) < u from hu]))
    tendsto_neg_antiderivG_inv_atTop
  linarith

private noncomputable def kernelK (x u : ℝ) : ℝ :=
  if x < u ∧ u ≤ x + 1 then (Real.log (u + 1) - Real.log u) / (x * u) else 0

private noncomputable def swappedH (u : ℝ) : ℝ :=
  if u ≤ 2 then Real.log u * (Real.log (u + 1) - Real.log u) / u
  else (Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u

private lemma kernelK_nonneg {x u : ℝ} (hx : 1 < x) (hu : 1 < u) : 0 ≤ kernelK x u := by
  dsimp [kernelK]
  split_ifs
  · have hlog : 0 ≤ Real.log (u + 1) - Real.log u :=
      sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
    positivity
  · exact le_rfl

private lemma triple_inner_z {x y : ℝ} (hx : 1 < x) (hy : 0 ≤ y) :
    ∫ z in (0 : ℝ)..1, 1 / (x * (x + y) * (x + y + z)) =
      (Real.log (x + y + 1) - Real.log (x + y)) / (x * (x + y)) := by
  have hx0 : 0 < x := by linarith
  have hxy : 0 < x + y := by linarith
  have hc : ContinuousOn (fun z : ℝ => 1 / (x * (x + y) * (x + y + z))) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun z hz =>
      (mul_pos (mul_pos hx0 hxy) (by linarith [hz.1])).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ => Real.log (x + y + z) / (x * (x + y)))
    (a := 0) (b := 1) (fun z hz => ?_) (hc.intervalIntegrable_of_Icc (by norm_num))
  · simpa [add_zero, sub_div] using hFTC
  · rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    have hxyz : 0 < x + y + z := by linarith [hz.1]
    have hd : HasDerivAt (fun s : ℝ => x + y + s) 1 z := by
      simpa using (hasDerivAt_id z).const_add (x + y)
    have hlog := (hd.log (ne_of_gt hxyz)).div_const (x * (x + y))
    exact hlog.congr_deriv (by field_simp [ne_of_gt hx0, ne_of_gt hxy, ne_of_gt hxyz])

private lemma triple_inner_yz {x : ℝ} (hx : 1 < x) :
    (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, 1 / (x * (x + y) * (x + y + z))) =
      ∫ u in Ioi (1 : ℝ), kernelK x u := by
  have hcongr : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, 1 / (x * (x + y) * (x + y + z))) =
      ∫ y in (0 : ℝ)..1, (Real.log (x + y + 1) - Real.log (x + y)) / (x * (x + y)) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact triple_inner_z hx hy.1
  rw [hcongr]
  have hshift := intervalIntegral.integral_comp_add_left
    (fun u : ℝ => (Real.log (u + 1) - Real.log u) / (x * u)) x (a := 0) (b := 1)
  simp only [add_zero] at hshift
  rw [hshift, intervalIntegral.integral_of_le (by linarith : x ≤ x + 1)]
  have hsub : Ioi (1 : ℝ) ∩ Ioc x (x + 1) = Ioc x (x + 1) :=
    inter_eq_right.mpr (fun u hu => lt_trans hx hu.1)
  rw [← hsub, ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp [kernelK, Set.indicator, Set.mem_Ioc]

private lemma integral_kernelK_x {u : ℝ} (hu : 1 < u) :
    ∫ x in Ioi (1 : ℝ), kernelK x u = swappedH u := by
  have hlog_eq : ∀ x : ℝ, (Real.log (u + 1) - Real.log u) / (x * u) =
      ((Real.log (u + 1) - Real.log u) / u) * x⁻¹ := by
    intro x; ring
  by_cases hu2 : u ≤ 2
  · have hset : Ioi (1 : ℝ) ∩ {x : ℝ | x < u ∧ u ≤ x + 1} = Ioo 1 u := by
      ext x
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by linarith⟩
    have hind : (fun x : ℝ => kernelK x u) =
        ({x : ℝ | x < u ∧ u ≤ x + 1}).indicator
          (fun x => (Real.log (u + 1) - Real.log u) / (x * u)) := by
      ext x; simp [kernelK, Set.indicator]
    have hmeas : MeasurableSet {x : ℝ | x < u ∧ u ≤ x + 1} :=
      (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))
    rw [hind, MeasureTheory.setIntegral_indicator hmeas, hset,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hu.le]
    simp_rw [hlog_eq]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith)]
    simp only [div_one, swappedH, hu2, ite_true]
    ring
  · have hu2' : 2 < u := not_le.mp hu2
    have hset : Ioi (1 : ℝ) ∩ {x : ℝ | x < u ∧ u ≤ x + 1} = Ico (u - 1) u := by
      ext x
      constructor
      · rintro ⟨_, h2, h3⟩; exact ⟨by linarith, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨show (1 : ℝ) < x by linarith, h2, by linarith⟩
    have hind : (fun x : ℝ => kernelK x u) =
        ({x : ℝ | x < u ∧ u ≤ x + 1}).indicator
          (fun x => (Real.log (u + 1) - Real.log u) / (x * u)) := by
      ext x; simp [kernelK, Set.indicator]
    have hmeas : MeasurableSet {x : ℝ | x < u ∧ u ≤ x + 1} :=
      (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))
    rw [hind, MeasureTheory.setIntegral_indicator hmeas, hset,
        MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : u - 1 ≤ u)]
    simp_rw [hlog_eq]
    rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by linarith : 0 < u - 1) (by linarith : 0 < u),
        Real.log_div (by linarith) (by linarith)]
    simp only [swappedH, not_le.mpr hu2', ite_false]
    ring

private lemma integrableOn_swappedH :
    IntegrableOn swappedH (Ioc (1 : ℝ) 2) ∧ IntegrableOn swappedH (Ioi 2) :=
  ⟨(continuousOn_part1.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun u hu => by simp [swappedH, hu.2]) measurableSet_Ioc,
    integrableOn_part2.congr_fun (fun u (hu : 2 < u) => by simp [swappedH, not_le.mpr hu])
      measurableSet_Ioi⟩

private lemma integral_swappedH :
    ∫ u in Ioi (1 : ℝ), swappedH u =
      (Real.log 2 * Li 2 (-1 / 2) + Li 3 (-1 / 2) - Li 3 (-1))
        + ((5 / 8) * Z3 + antiderivG (1 / 2)) := by
  rw [← Ioc_union_Ioi_eq_Ioi one_le_two, setIntegral_union
    Ioc_disjoint_Ioi_same measurableSet_Ioi
    integrableOn_swappedH.1 integrableOn_swappedH.2, ← integral_part1, ← integral_part2]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioc fun u hu => by simp [swappedH, hu.2]
  · exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 2 < u) => by
      simp [swappedH, not_le.mpr hu]

private lemma tripleIntegral_eval :
    OMA.S_arxiv_2004_06232.tripleIntegral = (5 / 24) * Z3 := by
  rw [OMA.S_arxiv_2004_06232.tripleIntegral]
  have hstep1 : (∫ x in Ioi (1 : ℝ), ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
      1 / (x * (x + y) * (x + y + z))) =
      ∫ x in Ioi (1 : ℝ), ∫ u in Ioi (1 : ℝ), kernelK x u :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => triple_inner_yz hx)
  rw [hstep1]
  set μ := volume.restrict (Ioi (1 : ℝ))
  have hmeasK : Measurable (Function.uncurry kernelK) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
    · exact (((measurable_snd.add measurable_const).log.sub measurable_snd.log).div
        (measurable_fst.mul measurable_snd))
  have hint_prod : Integrable (Function.uncurry kernelK) (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hmeasK.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := hu
      have hmeas_x : Measurable (fun x : ℝ => kernelK x u) :=
        hmeasK.comp (measurable_id.prodMk measurable_const)
      refine Integrable.mono' (g := (Ioc (1 : ℝ) u).indicator (fun _ =>
          (Real.log (u + 1) - Real.log u) / u)) ?_ hmeas_x.aestronglyMeasurable ?_
      · exact ((integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))).mono_measure Measure.restrict_le_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : 1 < x := hx
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (kernelK_nonneg hx1 hu1)]
        dsimp [kernelK, Set.indicator]
        split_ifs with h1 h2
        · have hlog : 0 ≤ Real.log (u + 1) - Real.log u :=
            sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hlog (by linarith : (0 : ℝ) ≤ u)]
        · exact False.elim (h2 ⟨hx1, h1.1.le⟩)
        · have hlog : 0 ≤ Real.log (u + 1) - Real.log u :=
            sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
          positivity
        · exact le_rfl
    · refine (Ioc_union_Ioi_eq_Ioi (one_le_two : (1 : ℝ) ≤ 2) ▸
        integrableOn_swappedH.1.union integrableOn_swappedH.2).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      dsimp only [Function.uncurry]
      have hnorm : (∫ x, ‖kernelK x u‖ ∂μ) = ∫ x, kernelK x u ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (kernelK_nonneg hx hu)]
      rw [hnorm, integral_kernelK_x hu]
  have hswap := MeasureTheory.integral_integral_swap hint_prod
  change (∫ x, ∫ u, kernelK x u ∂μ ∂μ) = (5 / 24) * Z3
  rw [hswap]
  have hcongr : (∫ u, ∫ x, kernelK x u ∂μ ∂μ) = ∫ u in Ioi (1 : ℝ), swappedH u := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact integral_kernelK_x hu
  rw [hcongr, integral_swappedH]
  have hH := antiderivH_half_sub
  dsimp [antiderivH] at hH
  have hl12 : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hl12] at hH
  have hLi3m1 := Li3_neg_one
  linarith [hH, hLi3m1]

end OMA.Arxiv200406232Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_06232.main := by
  rw [OMA.Arxiv200406232Proof.riemannZeta_three_re]
  exact ⟨OMA.Arxiv200406232Proof.tripleIntegral_eval, OMA.Arxiv200406232Proof.doubleSum_eval⟩

