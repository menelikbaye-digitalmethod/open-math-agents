import OMAStatements.S_mo_146998
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped ContDiff ENNReal Topology

namespace OMA.P146998

private noncomputable def c (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (j ^ 2)

private noncomputable def m (j : ℕ) : ℝ := (2 : ℝ) ^ j

private noncomputable def L (j : ℕ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Complex.I * (m j : ℂ)) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * (m j : ℂ) ^ 2)

private noncomputable def term (j : ℕ) (p : ℝ × ℝ) : ℂ :=
  (c j : ℂ) * Complex.exp (L j p)

private noncomputable def u (p : ℝ × ℝ) : ℂ := ∑' j : ℕ, term j p

private noncomputable def v (k j : ℕ) : ℝ := c j * (2 * (4 : ℝ) ^ j) ^ k

private noncomputable def expMultilin (k : ℕ) (L₀ : (ℝ × ℝ) →L[ℝ] ℂ) :
    (ℝ × ℝ) [×k]→L[ℝ] ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℂ).compContinuousLinearMap fun _ => L₀

private lemma L_apply (j : ℕ) (p : ℝ × ℝ) :
    L j p = Complex.I * ↑(m j * p.1 - m j ^ 2 * p.2) := by
  simp only [L, FunLike.coe_sub, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.sub_apply, Complex.real_smul]
  push_cast
  ring

private lemma norm_cexp_L (j : ℕ) (p : ℝ × ℝ) : ‖Complex.exp (L j p)‖ = 1 := by
  rw [L_apply]
  exact Complex.norm_exp_I_mul_ofReal _

private lemma norm_term (j : ℕ) (p : ℝ × ℝ) : ‖term j p‖ = c j := by
  have hc : 0 ≤ c j := by unfold c; positivity
  rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, norm_cexp_L, mul_one]

private lemma norm_L_le (j : ℕ) : ‖L j‖ ≤ 2 * (4 : ℝ) ^ j := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  have hm : 0 ≤ m j := by unfold m; positivity
  have hm1 : 1 ≤ m j := one_le_pow₀ (by norm_num)
  have hsq : m j ^ 2 = (4 : ℝ) ^ j := by
    unfold m
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hmle : m j ≤ (4 : ℝ) ^ j := hsq ▸ le_self_pow₀ hm1 (by omega)
  calc
    ‖L j p‖ = ‖Complex.I * ↑(m j * p.1 - m j ^ 2 * p.2)‖ := by rw [L_apply]
    _ = |m j * p.1 - m j ^ 2 * p.2| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |m j * p.1| + |m j ^ 2 * p.2| := abs_sub _ _
    _ = m j * ‖p.1‖ + (4 : ℝ) ^ j * ‖p.2‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg (sq_nonneg (m j)), hsq]; rfl
    _ ≤ (4 : ℝ) ^ j * ‖p‖ + (4 : ℝ) ^ j * ‖p‖ := by
      gcongr
      · exact norm_fst_le p
      · exact norm_snd_le p
    _ = 2 * (4 : ℝ) ^ j * ‖p‖ := by ring

private lemma iteratedFDeriv_cexp_comp (k : ℕ) (L₀ : (ℝ × ℝ) →L[ℝ] ℂ) (p : ℝ × ℝ) :
    iteratedFDeriv ℝ k (fun q => Complex.exp (L₀ q)) p = Complex.exp (L₀ p) • expMultilin k L₀ := by
  induction k generalizing p with
  | zero =>
    ext w
    simp [expMultilin]
  | succ k ih =>
    have hfun : iteratedFDeriv ℝ k (fun q => Complex.exp (L₀ q)) =
        fun q => Complex.exp (L₀ q) • expMultilin k L₀ := funext ih
    have hexp := (L₀.hasFDerivAt (x := p)).cexp
    have hd : HasFDerivAt (iteratedFDeriv ℝ k (fun q => Complex.exp (L₀ q)))
        ((Complex.exp (L₀ p) • L₀).smulRight (expMultilin k L₀)) p := by
      rw [hfun]
      convert! hexp.smul (hasFDerivAt_const (expMultilin k L₀) p) using 1
      simp only [smul_zero, zero_add]
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hd.fderiv]
    ext w
    simp [continuousMultilinearCurryLeftEquiv_symm_apply, expMultilin, Fin.prod_univ_succ,
      Fin.tail]
    ring

private lemma norm_iteratedFDeriv_term (k j : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (term j) p‖ ≤ v k j := by
  have hc : 0 ≤ c j := by unfold c; positivity
  have hcd : ContDiff ℝ k (fun q => Complex.exp (L j q)) := (L j).contDiff.cexp
  have hsmul : term j = fun q => c j • Complex.exp (L j q) := by
    ext q
    simp [term, Complex.real_smul]
  rw [hsmul, iteratedFDeriv_const_smul_apply' hcd.contDiffAt, iteratedFDeriv_cexp_comp, norm_smul,
    norm_smul, Real.norm_of_nonneg hc, norm_cexp_L, one_mul]
  have hM : ‖expMultilin k (L j)‖ ≤ (2 * (4 : ℝ) ^ j) ^ k := by
    calc
      ‖expMultilin k (L j)‖ ≤
          ‖ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℂ‖ * ∏ _i : Fin k, ‖L j‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖L j‖ ^ k := by
        rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      _ ≤ (2 * (4 : ℝ) ^ j) ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_L_le j) k
  exact mul_le_mul_of_nonneg_left hM hc

private lemma summable_v (k : ℕ) : Summable (v k) := by
  rw [← summable_nat_add_iff (2 * k + 1)]
  have hgeom : Summable (fun n : ℕ => (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by unfold v c; positivity) (fun n => ?_) hgeom
  set j := n + (2 * k + 1)
  have hj : 2 * k * j + n ≤ j ^ 2 := by
    have hj_def : j = n + (2 * k + 1) := rfl
    nlinarith
  have h4 : (2 * (4 : ℝ) ^ j) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k * j) := by
    have h4eq : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_mul]
    rw [mul_pow, h4eq, ← pow_mul, show 2 * j * k = 2 * k * j by ring]
  have hsplit : c j * (2 : ℝ) ^ (2 * k * j) ≤ (2 : ℝ)⁻¹ ^ n := by
    unfold c
    have hexp : j ^ 2 = 2 * k * j + (j ^ 2 - 2 * k * j) := by omega
    rw [hexp, pow_add, mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ (j ^ 2 - 2 * k * j)), ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    v k j = (2 : ℝ) ^ k * (c j * (2 : ℝ) ^ (2 * k * j)) := by unfold v; rw [h4]; ring
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ n := mul_le_mul_of_nonneg_left hsplit (by positivity)

private lemma u_contDiff : ContDiff ℝ ∞ u := by
  refine contDiff_tsum (fun j => ?_) (fun k _ => summable_v k) (fun k j p _ => norm_iteratedFDeriv_term k j p)
  exact contDiff_const.mul (L j).contDiff.cexp

private lemma hasDerivAt_cexp_const_mul (w : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (w * (y : ℂ))) (w * Complex.exp (w * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun y : ℝ => w * (y : ℂ)) w x := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul w
  simpa only [mul_comm] using hlin.cexp

private lemma iteratedDeriv_cexp_const_mul_real (k : ℕ) (w : ℂ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => Complex.exp (w * (y : ℂ))) x =
      w ^ k * Complex.exp (w * (x : ℂ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun y : ℝ => Complex.exp (w * (y : ℂ))) =
        fun y : ℝ => w * Complex.exp (w * (y : ℂ)) :=
      funext fun y => (hasDerivAt_cexp_const_mul w y).deriv
    rw [hderiv, iteratedDeriv_const_mul_field, ih]
    ring

private lemma term_x_split (j : ℕ) (x t : ℝ) :
    term j (x, t) =
      ((c j : ℂ) * Complex.exp (-Complex.I * (m j : ℂ) ^ 2 * (t : ℂ))) *
        Complex.exp ((Complex.I * (m j : ℂ)) * (x : ℂ)) := by
  rw [term, L_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma term_t_split (j : ℕ) (x t : ℝ) :
    term j (x, t) =
      ((c j : ℂ) * Complex.exp (Complex.I * (m j : ℂ) * (x : ℂ))) *
        Complex.exp ((-Complex.I * (m j : ℂ) ^ 2) * (t : ℂ)) := by
  rw [term, L_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma iteratedDeriv_term_x (k j : ℕ) (x t : ℝ) :
    iteratedDeriv k (fun y : ℝ => term j (y, t)) x =
      (Complex.I * (m j : ℂ)) ^ k * term j (x, t) := by
  have hfun : (fun y : ℝ => term j (y, t)) =
      fun y : ℝ => ((c j : ℂ) * Complex.exp (-Complex.I * (m j : ℂ) ^ 2 * (t : ℂ))) *
        Complex.exp ((Complex.I * (m j : ℂ)) * (y : ℂ)) := funext fun y => term_x_split j y t
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul_real, term_x_split]
  ring

private lemma contDiff_term_x (j : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => term j (y, t)) := by
  have hfun : (fun y : ℝ => term j (y, t)) =
      fun y : ℝ => ((c j : ℂ) * Complex.exp (-Complex.I * (m j : ℂ) ^ 2 * (t : ℂ))) *
        Complex.exp ((Complex.I * (m j : ℂ)) * (y : ℂ)) := funext fun y => term_x_split j y t
  rw [hfun]
  exact contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private lemma norm_iteratedFDeriv_term_x (k j : ℕ) (x t : ℝ) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ => term j (y, t)) x‖ ≤ v k j := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_term_x, norm_mul, norm_pow,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold m; positivity),
    norm_term]
  have hc : 0 ≤ c j := by unfold c; positivity
  have hm : 0 ≤ m j := by unfold m; positivity
  have hmj : m j ≤ 2 * (4 : ℝ) ^ j := by
    have hm1 : 1 ≤ m j := one_le_pow₀ (by norm_num)
    have hsq : m j ^ 2 = (4 : ℝ) ^ j := by
      unfold m
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hle : m j ≤ m j ^ 2 := le_self_pow₀ hm1 (by omega)
    linarith [sq_nonneg (m j)]
  rw [mul_comm (m j ^ k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hmj k) hc

private lemma iteratedDeriv_u_x (k : ℕ) (x t : ℝ) :
    iteratedDeriv k (fun y : ℝ => u (y, t)) x =
      ∑' j : ℕ, (Complex.I * (m j : ℂ)) ^ k * term j (x, t) := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have htsum : iteratedFDeriv ℝ k (fun y : ℝ => u (y, t)) x =
      ∑' j : ℕ, iteratedFDeriv ℝ k (fun y : ℝ => term j (y, t)) x :=
    iteratedFDeriv_tsum_apply (fun j => contDiff_term_x j t) (fun r _ => summable_v r)
      (fun r j y _ => norm_iteratedFDeriv_term_x r j y t) le_top x
  rw [htsum]
  have hs : Summable (fun j : ℕ => iteratedFDeriv ℝ k (fun y : ℝ => term j (y, t)) x) :=
    .of_norm_bounded (summable_v k) fun j => norm_iteratedFDeriv_term_x k j x t
  have hev : (∑' j : ℕ, iteratedFDeriv ℝ k (fun y : ℝ => term j (y, t)) x) (fun _ => (1 : ℝ)) =
      ∑' j : ℕ, iteratedFDeriv ℝ k (fun y : ℝ => term j (y, t)) x (fun _ => (1 : ℝ)) :=
    ((hs.hasSum.map (ContinuousMultilinearMap.applyAddHom (fun _ : Fin k => (1 : ℝ)))
      (continuous_eval_const _)).tsum_eq).symm
  rw [hev]
  congr 1
  ext j
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_term_x]

private lemma deriv_u_t (x t : ℝ) :
    deriv (fun s : ℝ => u (x, s)) t =
      ∑' j : ℕ, (-Complex.I * (m j : ℂ) ^ 2) * term j (x, t) := by
  have hd : ∀ j s, HasDerivAt (fun r : ℝ => term j (x, r))
      ((-Complex.I * (m j : ℂ) ^ 2) * term j (x, s)) s := by
    intro j s
    have hfun : (fun r : ℝ => term j (x, r)) =
        fun r : ℝ => ((c j : ℂ) * Complex.exp (Complex.I * (m j : ℂ) * (x : ℂ))) *
          Complex.exp ((-Complex.I * (m j : ℂ) ^ 2) * (r : ℂ)) := funext fun r => term_t_split j x r
    rw [hfun]
    refine ((hasDerivAt_cexp_const_mul (-Complex.I * (m j : ℂ) ^ 2) s).const_mul
      ((c j : ℂ) * Complex.exp (Complex.I * (m j : ℂ) * (x : ℂ)))).congr_deriv ?_
    rw [term_t_split]
    ring
  have hb : ∀ j s, ‖(-Complex.I * (m j : ℂ) ^ 2) * term j (x, s)‖ ≤ v 1 j := by
    intro j s
    have hsq : m j ^ 2 = (4 : ℝ) ^ j := by
      unfold m
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by unfold m; positivity), norm_term]
    unfold v
    rw [pow_one, hsq]
    have hc : 0 ≤ c j := by unfold c; positivity
    linarith [mul_nonneg hc (show 0 ≤ (4 : ℝ) ^ j by positivity)]
  have hs0 : Summable (fun j => term j (x, 0)) :=
    .of_norm_bounded (summable_v 0) fun j => by rw [norm_term]; unfold v; simp
  exact (hasDerivAt_tsum (summable_v 1) hd hb hs0 t).deriv

private def coeff (k : Fin 3) : ℂ := if k = 2 then Complex.I else 0

private lemma u_solves_pde (p : ℝ × ℝ) :
    deriv (fun t => u (p.1, t)) p.2 -
      ∑ k : Fin 3, coeff k * iteratedDeriv k.val (fun x => u (x, p.2)) p.1 = 0 := by
  simp only [Fin.sum_univ_three, coeff, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add,
    Fin.val_two]
  rw [deriv_u_t, iteratedDeriv_u_x]
  have hs1 : Summable (fun j : ℕ => (-Complex.I * (m j : ℂ) ^ 2) * term j (p.1, p.2)) := by
    refine .of_norm_bounded (summable_v 1) fun j => ?_
    have hsq : m j ^ 2 = (4 : ℝ) ^ j := by
      unfold m; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by unfold m; positivity), norm_term]
    unfold v; rw [pow_one, hsq]
    linarith [show 0 ≤ c j * (4 : ℝ) ^ j by unfold c; positivity]
  have hs2 : Summable (fun j : ℕ => (Complex.I * (m j : ℂ)) ^ 2 * term j (p.1, p.2)) := by
    refine .of_norm_bounded (summable_v 2) fun j => ?_
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by unfold m; positivity), norm_term]
    have hc : 0 ≤ c j := by unfold c; positivity
    have hm : 0 ≤ m j := by unfold m; positivity
    have hmj : m j ≤ 2 * (4 : ℝ) ^ j := by
      have hm1 : 1 ≤ m j := one_le_pow₀ (by norm_num)
      have hsq : m j ^ 2 = (4 : ℝ) ^ j := by
        unfold m; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith [le_self_pow₀ hm1 (by omega : 2 ≠ 0), sq_nonneg (m j)]
    rw [mul_comm (m j ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hmj 2) hc
  rw [← tsum_mul_left, ← hs1.tsum_sub (hs2.mul_left Complex.I)]
  rw [show (fun b : ℕ =>
      -Complex.I * (m b : ℂ) ^ 2 * term b (p.1, p.2) -
        Complex.I * ((Complex.I * (m b : ℂ)) ^ 2 * term b (p.1, p.2))) = 0 from funext fun b => by
    calc
      -Complex.I * (m b : ℂ) ^ 2 * term b (p.1, p.2) -
          Complex.I * ((Complex.I * (m b : ℂ)) ^ 2 * term b (p.1, p.2))
        = (-Complex.I - Complex.I * Complex.I ^ 2) * (m b : ℂ) ^ 2 * term b (p.1, p.2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring]
  exact tsum_zero

private lemma sq_le_two_pow {q : ℕ} (hq : 4 ≤ q) : q ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    calc
      (q + 1) ^ 2 ≤ 2 * q ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (q + 1) := by rw [pow_succ']

private lemma not_analytic_u_zero : ¬ AnalyticAt ℝ (fun x => u (x, 0)) 0 := by
  intro ha
  obtain ⟨p, hp⟩ := ha
  obtain ⟨r, hpr⟩ := hp
  obtain ⟨r', hr'0, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpr.r_pos
  have hr'0' : 0 < r' := ENNReal.coe_pos.mp hr'0
  obtain ⟨C, hCpos, hC⟩ :=
    p.norm_le_div_pow_of_pos_of_lt_radius hr'0' (hr'.trans_le hpr.r_le)
  have hupper :
      ∀ N : ℕ, ‖iteratedDeriv N (fun x => u (x, 0)) 0‖ ≤ C * (N.factorial : ℝ) / (r' : ℝ) ^ N := by
    intro N
    have hsmul := hpr.factorial_smul (1 : ℝ) N
    rw [← iteratedDeriv_eq_iteratedFDeriv] at hsmul
    rw [← hsmul, nsmul_eq_mul, norm_mul, norm_natCast]
    have hpN : ‖p N (fun _ => (1 : ℝ))‖ ≤ ‖p N‖ := by
      simpa only [norm_one, Finset.prod_const_one, mul_one] using
        ContinuousMultilinearMap.le_opNorm (p N) (fun _ : Fin N => (1 : ℝ))
    calc
      (N.factorial : ℝ) * ‖p N (fun _ => (1 : ℝ))‖ ≤ (N.factorial : ℝ) * ‖p N‖ :=
        mul_le_mul_of_nonneg_left hpN (Nat.cast_nonneg _)
      _ ≤ (N.factorial : ℝ) * (C / (r' : ℝ) ^ N) := mul_le_mul_of_nonneg_left (hC N) (Nat.cast_nonneg _)
      _ = C * (N.factorial : ℝ) / (r' : ℝ) ^ N := by ring
  have hlower : ∀ k : ℕ, (2 : ℝ) ^ (k ^ 2) ≤ ‖iteratedDeriv (2 * k) (fun x => u (x, 0)) 0‖ := by
    intro k
    rw [iteratedDeriv_u_x]
    have hterm0 : ∀ j : ℕ,
        (Complex.I * (m j : ℂ)) ^ (2 * k) * term j (0, 0) =
          (-1 : ℂ) ^ k * ((c j * m j ^ (2 * k) : ℝ) : ℂ) := by
      intro j
      have hL0 : L j (0, 0) = 0 := by simp [L]
      rw [term, hL0, Complex.exp_zero, mul_one, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
      push_cast
      ring
    simp_rw [hterm0]
    have hsum_real : Summable (fun j : ℕ => c j * m j ^ (2 * k)) := by
      refine .of_norm_bounded (summable_v (2 * k)) fun j => ?_
      have hc : 0 ≤ c j := by unfold c; positivity
      have hm : 0 ≤ m j := by unfold m; positivity
      have hmj : m j ≤ 2 * (4 : ℝ) ^ j := by
        have hm1 : 1 ≤ m j := one_le_pow₀ (by norm_num)
        have hsq : m j ^ 2 = (4 : ℝ) ^ j := by
          unfold m; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith [le_self_pow₀ hm1 (by omega : 2 ≠ 0), sq_nonneg (m j)]
      rw [Real.norm_of_nonneg (mul_nonneg hc (pow_nonneg hm _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hmj _) hc
    have hofReal : (∑' j : ℕ, (-1 : ℂ) ^ k * ((c j * m j ^ (2 * k) : ℝ) : ℂ)) =
        (-1 : ℂ) ^ k * ((∑' j : ℕ, c j * m j ^ (2 * k) : ℝ) : ℂ) := by
      rw [tsum_mul_left]
      congr 1
      exact (Complex.ofRealCLM.map_tsum hsum_real).symm
    rw [hofReal, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun j => by unfold c m; positivity)]
    have hck : c k * m k ^ (2 * k) = (2 : ℝ) ^ (k ^ 2) := by
      unfold c m
      rw [← pow_mul, show k * (2 * k) = k ^ 2 + k ^ 2 by ring, pow_add, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
    rw [← hck]
    exact hsum_real.le_tsum k (fun j _ => by unfold c m; positivity)
  obtain ⟨M₁, hM₁⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  obtain ⟨M₂, hM₂⟩ := pow_unbounded_of_one_lt (4 / (r' : ℝ) ^ 2) (by norm_num : (1 : ℝ) < 2)
  set M := max M₁ M₂
  have hCM : C < (2 : ℝ) ^ M :=
    hM₁.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have hrM : 4 / (r' : ℝ) ^ 2 < (2 : ℝ) ^ M :=
    hM₂.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  set q := M + 4
  set k := 2 * q
  have h2k_bound : (2 : ℝ) ^ (k ^ 2) ≤ C * ((2 * k).factorial : ℝ) / (r' : ℝ) ^ (2 * k) := by
    have := (hlower k).trans (hupper (2 * k))
    linarith
  have hfact : ((2 * k).factorial : ℝ) ≤ (2 * k : ℝ) ^ (2 * k) := by
    exact_mod_cast Nat.factorial_le_pow (2 * k)
  have hqsq : (q : ℝ) ^ 2 ≤ (2 : ℝ) ^ q := by
    exact_mod_cast sq_le_two_pow (show 4 ≤ q by omega)
  have hmain : C * ((2 * k).factorial : ℝ) / (r' : ℝ) ^ (2 * k) < (2 : ℝ) ^ (k ^ 2) := by
    have hstep1 : C * ((2 * k).factorial : ℝ) / (r' : ℝ) ^ (2 * k) ≤
        C * ((4 / (r' : ℝ) ^ 2) * (4 * (q : ℝ) ^ 2)) ^ k := by
      have hdiv : (2 * k : ℝ) ^ (2 * k) / (r' : ℝ) ^ (2 * k) =
          ((4 / (r' : ℝ) ^ 2) * (4 * (q : ℝ) ^ 2)) ^ k := by
        have hk2 : (2 * k : ℝ) = 4 * q := by push_cast [k]; ring
        rw [hk2, pow_mul (4 * (q : ℝ)) 2 k, pow_mul (r' : ℝ) 2 k, ← div_pow]
        congr 1
        ring
      calc
        C * ((2 * k).factorial : ℝ) / (r' : ℝ) ^ (2 * k)
            ≤ C * ((2 * k : ℝ) ^ (2 * k) / (r' : ℝ) ^ (2 * k)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfact (by positivity)) hCpos.le
        _ = C * ((4 / (r' : ℝ) ^ 2) * (4 * (q : ℝ) ^ 2)) ^ k := by rw [hdiv]
    have hstep2 : ((4 / (r' : ℝ) ^ 2) * (4 * (q : ℝ) ^ 2)) ^ k ≤
        ((2 : ℝ) ^ M * (2 : ℝ) ^ (q + 2)) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have h4q : 4 * (q : ℝ) ^ 2 ≤ (2 : ℝ) ^ (q + 2) := by
        rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm ((2 : ℝ) ^ q) 4]
        exact mul_le_mul_of_nonneg_left hqsq (by norm_num)
      exact mul_le_mul hrM.le h4q (by positivity) (by positivity)
    have hstep3 : C * ((2 : ℝ) ^ M * (2 : ℝ) ^ (q + 2)) ^ k <
        (2 : ℝ) ^ (M + (M + (q + 2)) * k) := by
      rw [← pow_add, ← pow_mul]
      rw [pow_add]
      exact mul_lt_mul_of_pos_right hCM (by positivity)
    have hexp : M + (M + (q + 2)) * k < k ^ 2 := by
      dsimp [k, q]
      nlinarith
    have hstep4 : (2 : ℝ) ^ (M + (M + (q + 2)) * k) < (2 : ℝ) ^ (k ^ 2) :=
      pow_lt_pow_right₀ (by norm_num) hexp
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hCpos.le)).trans_lt (hstep3.trans hstep4)
  linarith

end OMA.P146998

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146998.main) := by
  intro hmain
  refine OMA.P146998.not_analytic_u_zero ?_
  exact hmain 2 (by norm_num) OMA.P146998.coeff (by simp [OMA.P146998.coeff]) 0 0 Set.univ
    OMA.P146998.u isOpen_univ (Set.mem_univ _) OMA.P146998.u_contDiff.contDiffOn
    fun p _ => OMA.P146998.u_solves_pde p
