import OMAStatements.S_mo_462540
import Mathlib

open OMA.S_mo_462540
open scoped BoundedContinuousFunction

namespace OMA.P_mo_462540

noncomputable section

private theorem two_mul_le_two_pow (n : ℕ) (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    generalize 2 ^ n = X at *
    omega

private theorem tower_ge (k : ℕ) : k + 1 ≤ tower k ∧ tower k + (k + 1) ≤ tower (k + 1) := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    have h1 : k + 2 ≤ tower (k + 1) := by omega
    have h2 := two_mul_le_two_pow (tower (k + 1)) (by omega)
    refine ⟨h1, ?_⟩
    show tower (k + 1) + (k + 1 + 1) ≤ 2 ^ tower (k + 1)
    omega

private theorem tower_mono : Monotone tower :=
  monotone_nat_of_le_succ (fun k => by have := tower_ge k; omega)

private def Tw (k : ℕ) : ℝ := (tower k : ℝ)
private def mm (k : ℕ) : ℝ := (Tw k + Tw (k + 1)) / 2
private def sig (u : ℝ) : ℝ := 1 / (1 + Real.exp (-u))
private def sg (k : ℕ) (x : ℝ) : ℝ := sig (4 * (x - mm k))
private def Mm (j k : ℕ) : ℝ := sg k (Tw (j + 1)) - sg k (Tw j)
private def Ee (j k : ℕ) : ℝ := (if j = k then 1 else 0) - Mm j k
private def rr : ℝ := Real.exp (-2)
private def bb (k : ℕ) : ℝ := 2 * rr ^ (k + 1)
private def qq : ℝ := 2 * rr / (1 - rr)

private theorem T_gap (k : ℕ) : (k : ℝ) + 1 ≤ Tw (k + 1) - Tw k := by
  have h := (tower_ge k).2
  have h' : ((tower k + (k + 1) : ℕ) : ℝ) ≤ (tower (k + 1) : ℝ) := by exact_mod_cast h
  push_cast at h'
  unfold Tw
  linarith

private theorem T_ge (k : ℕ) : (k : ℝ) + 1 ≤ Tw k := by
  have h := (tower_ge k).1
  unfold Tw
  exact_mod_cast h

private theorem T_mono {j k : ℕ} (h : j ≤ k) : Tw j ≤ Tw k := by
  unfold Tw
  exact_mod_cast tower_mono h

private theorem m_ge (k : ℕ) : (k : ℝ) + 1 ≤ mm k := by
  unfold mm
  have := T_ge k
  have := T_gap k
  linarith

private theorem sig_pos (u : ℝ) : 0 < sig u := by
  unfold sig
  positivity

private theorem sig_lt_one (u : ℝ) : sig u < 1 := by
  unfold sig
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-u)]

private theorem sig_strictMono : StrictMono sig := by
  intro x y h
  unfold sig
  apply one_div_lt_one_div_of_lt (by positivity)
  have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.2 (by linarith)
  linarith

private theorem sig_le_exp (u : ℝ) : sig u ≤ Real.exp u := by
  unfold sig
  rw [div_le_iff₀ (by positivity)]
  have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos u]

private theorem one_sub_sig_le (u : ℝ) : 1 - sig u ≤ Real.exp (-u) := by
  unfold sig
  have h := Real.exp_pos (-u)
  rw [one_sub_div (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

private theorem M_nonneg (j k : ℕ) : 0 ≤ Mm j k := by
  unfold Mm sg
  have h1 := T_mono (Nat.le_succ j)
  have := sig_strictMono.monotone (show 4 * (Tw j - mm k) ≤ 4 * (Tw (j + 1) - mm k) by linarith)
  linarith

private theorem M_lt_one (j k : ℕ) : Mm j k < 1 := by
  unfold Mm sg
  have := sig_lt_one (4 * (Tw (j + 1) - mm k))
  have := sig_pos (4 * (Tw j - mm k))
  linarith

private theorem rr_nonneg : 0 ≤ rr := (Real.exp_pos _).le

private theorem rr_lt : rr < 1 / 5 := by
  unfold rr
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  have h4 := Real.exp_pos (-2)
  have h5 : (0 : ℝ) < Real.exp 2 - 5 := by nlinarith
  nlinarith [mul_pos h4 h5]

private theorem gap_exp (k : ℕ) : Real.exp (-2 * (Tw (k + 1) - Tw k)) ≤ rr ^ (k + 1) := by
  unfold rr
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have := T_gap k
  push_cast
  linarith

private theorem E_diag (k : ℕ) : |Ee k k| ≤ bb k := by
  have hg := gap_exp k
  have hr : 0 ≤ rr ^ (k + 1) := pow_nonneg rr_nonneg _
  have hM1 := M_lt_one k k
  have hmk : mm k = (Tw k + Tw (k + 1)) / 2 := rfl
  unfold Ee bb
  rw [if_pos rfl, abs_of_nonneg (by linarith)]
  have h2 := one_sub_sig_le (4 * (Tw (k + 1) - mm k))
  have h3 := sig_le_exp (4 * (Tw k - mm k))
  have h4 : Real.exp (-(4 * (Tw (k + 1) - mm k))) = Real.exp (-2 * (Tw (k + 1) - Tw k)) := by
    congr 1; rw [hmk]; ring
  have h5 : Real.exp (4 * (Tw k - mm k)) = Real.exp (-2 * (Tw (k + 1) - Tw k)) := by
    congr 1; rw [hmk]; ring
  unfold Mm sg
  linarith

private theorem E_bound (j k : ℕ) : |Ee j k| ≤ bb k := by
  have hg := gap_exp k
  have hr : 0 ≤ rr ^ (k + 1) := pow_nonneg rr_nonneg _
  have hM0 := M_nonneg j k
  have hmk : mm k = (Tw k + Tw (k + 1)) / 2 := rfl
  rcases lt_trichotomy j k with h | h | h
  · unfold Ee bb
    rw [if_neg h.ne, zero_sub, abs_neg, abs_of_nonneg hM0]
    have h1 : Tw (j + 1) ≤ Tw k := T_mono h
    have h2 := sig_le_exp (4 * (Tw (j + 1) - mm k))
    have h3 := sig_pos (4 * (Tw j - mm k))
    have h4 : Real.exp (4 * (Tw (j + 1) - mm k)) ≤ Real.exp (-2 * (Tw (k + 1) - Tw k)) :=
      Real.exp_le_exp.2 (by rw [hmk]; linarith)
    unfold Mm sg
    linarith
  · rw [h]
    exact E_diag k
  · unfold Ee bb
    rw [if_neg h.ne', zero_sub, abs_neg, abs_of_nonneg hM0]
    have h1 : Tw (k + 1) ≤ Tw j := T_mono h
    have h2 := one_sub_sig_le (4 * (Tw j - mm k))
    have h3 := sig_lt_one (4 * (Tw (j + 1) - mm k))
    have h4 : Real.exp (-(4 * (Tw j - mm k))) ≤ Real.exp (-2 * (Tw (k + 1) - Tw k)) :=
      Real.exp_le_exp.2 (by rw [hmk]; linarith)
    unfold Mm sg
    linarith

private theorem bb_summable : Summable bb := by
  have := (summable_geometric_of_lt_one rr_nonneg (by linarith [rr_lt])).mul_left (2 * rr)
  refine this.congr (fun k => ?_)
  unfold bb
  ring

private theorem bb_tsum : ∑' k, bb k = qq := by
  unfold qq
  rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one rr_nonneg (by linarith [rr_lt]), ← tsum_mul_left]
  congr 1
  funext k
  unfold bb
  ring

private theorem qq_nonneg : 0 ≤ qq := by
  unfold qq
  have := rr_lt
  have := rr_nonneg
  apply div_nonneg (by linarith) (by linarith)

private theorem qq_lt : qq < 1 / 2 := by
  unfold qq
  have := rr_lt
  rw [div_lt_iff₀ (by linarith)]
  linarith

private theorem E_row (j : ℕ) (d : ℕ →ᵇ ℝ) :
    Summable (fun k => Ee j k * d k) ∧ |∑' k, Ee j k * d k| ≤ qq * ‖d‖ := by
  have hs : Summable (fun k => bb k * ‖d‖) := bb_summable.mul_right _
  have hle : ∀ k, ‖Ee j k * d k‖ ≤ bb k * ‖d‖ := fun k => by
    rw [norm_mul, Real.norm_eq_abs (Ee j k)]
    exact mul_le_mul (E_bound j k) (d.norm_coe_le_norm k) (norm_nonneg _)
      (by unfold bb; have := rr_nonneg; positivity)
  have hn : Summable (fun k => ‖Ee j k * d k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
  refine ⟨Summable.of_norm_bounded hs hle, ?_⟩
  calc |∑' k, Ee j k * d k| = ‖∑' k, Ee j k * d k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖Ee j k * d k‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, bb k * ‖d‖ := Summable.tsum_le_tsum hle hn hs
    _ = qq * ‖d‖ := by rw [tsum_mul_right, bb_tsum]

private def Op (c : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun j => 1 + ∑' k, Ee j k * c k)
    (1 + qq * ‖c‖) (fun j => by
      have := (E_row j c).2
      calc ‖1 + ∑' k, Ee j k * c k‖ ≤ ‖(1 : ℝ)‖ + ‖∑' k, Ee j k * c k‖ := norm_add_le _ _
        _ ≤ 1 + qq * ‖c‖ := by rw [norm_one, Real.norm_eq_abs]; linarith)

private theorem Op_apply (c : ℕ →ᵇ ℝ) (j : ℕ) : Op c j = 1 + ∑' k, Ee j k * c k := rfl

private theorem Op_contr : ContractingWith qq.toNNReal Op := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun c d => ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ qq_nonneg, NNReal.coe_one]
    linarith [qq_lt]
  · rw [Real.coe_toNNReal _ qq_nonneg]
    rw [BoundedContinuousFunction.dist_le (mul_nonneg qq_nonneg dist_nonneg)]
    intro j
    rw [Op_apply, Op_apply, Real.dist_eq, dist_eq_norm]
    have h1 := (E_row j c).1
    have h2 := (E_row j d).1
    have h3 := (E_row j (c - d)).2
    have e : ∑' k, Ee j k * c k - ∑' k, Ee j k * d k = ∑' k, Ee j k * (c - d) k := by
      rw [← Summable.tsum_sub h1 h2]
      congr 1
      funext k
      simp [mul_sub]
    calc |1 + ∑' k, Ee j k * c k - (1 + ∑' k, Ee j k * d k)| = |∑' k, Ee j k * (c - d) k| := by
          rw [← e]; congr 1; ring
      _ ≤ qq * ‖c - d‖ := h3

private def cc : ℕ →ᵇ ℝ := ContractingWith.fixedPoint Op Op_contr

private theorem cc_fix (j : ℕ) : cc j = 1 + ∑' k, Ee j k * cc k := by
  have h := ContractingWith.fixedPoint_isFixedPt (f := Op) Op_contr
  have h' := congrArg (fun g : ℕ →ᵇ ℝ => g j) h
  simp only [Op_apply] at h'
  exact h'.symm

private theorem cc_norm : ‖cc‖ ≤ 1 + qq * ‖cc‖ := by
  rw [BoundedContinuousFunction.norm_le (by have := qq_nonneg; positivity)]
  intro j
  rw [cc_fix j]
  have := (E_row j cc).2
  calc ‖1 + ∑' k, Ee j k * cc k‖ ≤ ‖(1 : ℝ)‖ + ‖∑' k, Ee j k * cc k‖ := norm_add_le _ _
    _ ≤ 1 + qq * ‖cc‖ := by rw [norm_one, Real.norm_eq_abs]; linarith

private theorem cc_pos (j : ℕ) : 0 < cc j := by
  have h1 := cc_norm
  have h2 := qq_lt
  have h3 := qq_nonneg
  have h4 := norm_nonneg cc
  have hN2 : ‖cc‖ ≤ 2 := by nlinarith
  have h5 : qq * ‖cc‖ ≤ qq * 2 := mul_le_mul_of_nonneg_left hN2 h3
  have h6 := (E_row j cc).2
  have h7 := neg_abs_le (∑' k, Ee j k * cc k)
  rw [cc_fix j]
  linarith

private def Sc (k : ℕ) (z : ℂ) : ℂ := 1 / (1 + Complex.exp (-(4 * (z - (mm k : ℂ)))))
private def Ust (R : ℝ) : Set ℂ := {z | z.re < R ∧ |z.im| < 1 / 8}

private theorem Ust_open (R : ℝ) : IsOpen (Ust R) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

private theorem S_den (k : ℕ) (z : ℂ) (hz : |z.im| < 1 / 8) :
    1 + Real.exp (-(4 * (z.re - mm k))) / 2 ≤ (1 + Complex.exp (-(4 * (z - (mm k : ℂ))))).re := by
  have hre : (-(4 * (z - (mm k : ℂ)))).re = -(4 * (z.re - mm k)) := by simp
  have him : (-(4 * (z - (mm k : ℂ)))).im = -(4 * z.im) := by simp
  rw [Complex.add_re, Complex.one_re, Complex.exp_re, hre, him]
  have hc := Real.one_sub_sq_div_two_le_cos (x := -(4 * z.im))
  have h2 : (-(4 * z.im)) ^ 2 ≤ 1 / 4 := by
    have := abs_lt.1 hz
    nlinarith
  have he := Real.exp_pos (-(4 * (z.re - mm k)))
  have hc2 : (1 : ℝ) / 2 ≤ Real.cos (-(4 * z.im)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hc2 he.le]

private theorem S_ne (k : ℕ) (z : ℂ) (hz : |z.im| < 1 / 8) :
    1 + Complex.exp (-(4 * (z - (mm k : ℂ)))) ≠ 0 := by
  intro h
  have := S_den k z hz
  rw [h, Complex.zero_re] at this
  linarith [Real.exp_pos (-(4 * (z.re - mm k)))]

private theorem S_bound (k : ℕ) (z : ℂ) (hz : |z.im| < 1 / 8) :
    ‖Sc k z‖ ≤ 2 * Real.exp (4 * (z.re - mm k)) := by
  have h := S_den k z hz
  have he := Real.exp_pos (-(4 * (z.re - mm k)))
  have hn : Real.exp (-(4 * (z.re - mm k))) / 2 ≤ ‖1 + Complex.exp (-(4 * (z - (mm k : ℂ))))‖ :=
    le_trans (by linarith) (le_trans h (Complex.re_le_norm _))
  unfold Sc
  rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
  have h1 : Real.exp (4 * (z.re - mm k)) * Real.exp (-(4 * (z.re - mm k))) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left hn (Real.exp_pos (4 * (z.re - mm k))).le]

private def Fk (k : ℕ) (z : ℂ) : ℂ := (cc k : ℂ) * (Sc k z - Sc k 1)
private def uu (R : ℝ) (k : ℕ) : ℝ :=
  ‖cc‖ * (2 * Real.exp (4 * (R - mm k)) + 2 * Real.exp (4 * (1 - mm k)))

private theorem F_bound (R : ℝ) (k : ℕ) (z : ℂ) (hz : z ∈ Ust R) : ‖Fk k z‖ ≤ uu R k := by
  unfold Fk uu
  rw [norm_mul, Complex.norm_real]
  have h1 := S_bound k z hz.2
  have h2 := S_bound k 1 (by norm_num)
  have h3 : Real.exp (4 * (z.re - mm k)) ≤ Real.exp (4 * (R - mm k)) :=
    Real.exp_le_exp.2 (by linarith [hz.1])
  simp only [Complex.one_re] at h2
  have h4 : ‖Sc k z - Sc k 1‖ ≤ 2 * Real.exp (4 * (R - mm k)) + 2 * Real.exp (4 * (1 - mm k)) := by
    calc _ ≤ ‖Sc k z‖ + ‖Sc k 1‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  exact mul_le_mul (cc.norm_coe_le_norm k) h4 (norm_nonneg _) (norm_nonneg _)

private theorem sumexp (a : ℝ) : Summable (fun k : ℕ => Real.exp (4 * (a - mm k))) := by
  have hg := (summable_geometric_of_lt_one (Real.exp_pos (-4)).le
    (by simp)).mul_left (Real.exp (4 * a))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hg
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have := m_ge k
  linarith

private theorem uu_summable (R : ℝ) : Summable (uu R) :=
  (((sumexp R).mul_left 2).add ((sumexp 1).mul_left 2)).mul_left _

private theorem Fk_diff (R : ℝ) (k : ℕ) : DifferentiableOn ℂ (Fk k) (Ust R) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hne := S_ne k z hz.2
  unfold Fk Sc
  fun_prop (disch := exact hne)

private def fn (x : ℝ) : ℝ := ∑' k, cc k * (sg k x - sg k 1)

private theorem Fk_real (k : ℕ) (x : ℝ) : Fk k (x : ℂ) = ((cc k * (sg k x - sg k 1) : ℝ) : ℂ) := by
  unfold Fk Sc sg sig
  push_cast
  rfl

private theorem F_real (x : ℝ) : (∑' k, Fk k (x : ℂ)) = ((fn x : ℝ) : ℂ) := by
  unfold fn
  rw [Complex.ofReal_tsum]
  congr 1
  funext k
  exact Fk_real k x

private theorem fn_summable (x : ℝ) : Summable (fun k => cc k * (sg k x - sg k 1)) := by
  refine Summable.of_norm_bounded (uu_summable (x + 1)) (fun k => ?_)
  have h := F_bound (x + 1) k (x : ℂ) ⟨by simp, by norm_num⟩
  rw [Fk_real, Complex.norm_real] at h
  exact h

private theorem fn_strictMono : StrictMono fn := by
  intro x y hxy
  unfold fn
  refine Summable.tsum_lt_tsum (i := 0) (fun k => ?_) ?_ (fn_summable x) (fn_summable y)
  · have := sig_strictMono.monotone (show 4 * (x - mm k) ≤ 4 * (y - mm k) by linarith)
    exact mul_le_mul_of_nonneg_left (by unfold sg; linarith) (cc_pos k).le
  · have := sig_strictMono (show 4 * (x - mm 0) < 4 * (y - mm 0) by linarith)
    exact mul_lt_mul_of_pos_left (by unfold sg; linarith) (cc_pos 0)

private theorem fn_step (j : ℕ) : fn (Tw (j + 1)) - fn (Tw j) = 1 := by
  unfold fn
  rw [← Summable.tsum_sub (fn_summable _) (fn_summable _)]
  have hM : ∀ k, cc k * (sg k (Tw (j + 1)) - sg k 1) - cc k * (sg k (Tw j) - sg k 1)
      = (if k = j then cc j else 0) - Ee j k * cc k := fun k => by
    unfold Ee Mm
    by_cases h : k = j
    · subst h
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg h, if_neg (Ne.symm h)]
      ring
  simp_rw [hM]
  rw [Summable.tsum_sub (hasSum_ite_eq j (cc j)).summable (E_row j cc).1, tsum_ite_eq]
  have := cc_fix j
  linarith

private theorem fn_tower (n : ℕ) : fn (tower n : ℝ) = n := by
  induction n with
  | zero =>
    have h : ((tower 0 : ℕ) : ℝ) = 1 := by simp [tower]
    rw [h]
    unfold fn
    simp
  | succ n ih =>
    have := fn_step n
    unfold Tw at this
    push_cast
    linarith

private theorem fn_analytic : AnalyticOnNhd ℝ fn Set.univ := by
  intro x _
  have hU : (x : ℂ) ∈ Ust (x + 1) := ⟨by simp, by norm_num⟩
  have hd : DifferentiableOn ℂ (fun z => ∑' k, Fk k z) (Ust (x + 1)) :=
    Complex.differentiableOn_tsum_of_summable_norm (uu_summable (x + 1)) (Fk_diff (x + 1))
      (Ust_open (x + 1)) (fun k z hz => F_bound (x + 1) k z hz)
  have hA : AnalyticAt ℂ (fun z => ∑' k, Fk k z) (x : ℂ) :=
    hd.analyticAt ((Ust_open _).mem_nhds hU)
  have hA' : AnalyticAt ℝ (fun z => ∑' k, Fk k z) (x : ℂ) := hA.restrictScalars
  have h1 := hA'.comp_of_eq (Complex.ofRealCLM.analyticAt x) (by simp)
  have h2 := (Complex.reCLM.analyticAt _).comp h1
  refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
  simp [F_real]

end

end OMA.P_mo_462540

theorem OMA.solution : type_of% @OMA.S_mo_462540.main :=
  ⟨OMA.P_mo_462540.fn, OMA.P_mo_462540.fn_analytic, OMA.P_mo_462540.fn_strictMono,
    OMA.P_mo_462540.fn_tower⟩
