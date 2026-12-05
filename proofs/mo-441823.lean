import OMAStatements.S_mo_441823

/-! The conditional Poisson–Gaussian score gives a pairwise expansion of the
missing Fisher information. Gaussian overlap bounds every pair and the first
two components give the matching exponential lower bound. The proof below
also checks the actual marginal log derivatives and all complete-data moments.
The question and its missing-information motivation are due to Aaron Hendrickson.
-/

section
open OMA.S_mo_441823
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace FelixFisher







def score (lam a b e : ℝ) (k : ℕ) (x : ℝ) : Fin 4 → ℝ :=
  let r := x - OMA.S_mo_441823.center a b k
  ![(k:ℝ)/lam - 1, -(k:ℝ)*r/(a^2*e^2), r/e^2, r^2/e^3-1/e]

def missingEntry (lam a b e : ℝ) (r s : Fin 4) : ℝ :=
  (1/2:ℝ) * ∑' i : ℕ, ∑' j : ℕ, ∫ x : ℝ,
    (joint lam a b e i x * joint lam a b e j x / marginal lam a b e x) *
    ((score lam a b e i x r-score lam a b e j x r) *
     (score lam a b e i x s-score lam a b e j x s))

lemma sum_prior (lam : ℝ) : HasSum (prior lam) 1 := by
  unfold prior
  simpa only [← Real.exp_eq_exp_ℝ, ← Real.exp_add,neg_add_cancel,Real.exp_zero] using (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam))

lemma normalizer_pos {e : ℝ} (he : 0 < e) : 0 < (Real.sqrt (2*Real.pi)*e)⁻¹ := by positivity
lemma gauss_pos {e : ℝ} (he : 0 < e) (m x : ℝ) : 0 < gauss e m x :=
  mul_pos (normalizer_pos he) (Real.exp_pos _)
lemma prior_pos {lam : ℝ} (hl : 0 < lam) (k : ℕ) : 0 < prior lam k := by unfold prior; positivity
lemma joint_pos {lam e : ℝ} (hl : 0 < lam) (he : 0 < e) (a b : ℝ) (k : ℕ) (x : ℝ) :
    0 < joint lam a b e k x := mul_pos (prior_pos hl k) (gauss_pos he _ _)

lemma gauss_bound {e : ℝ} (he : 0 < e) (m x : ℝ) :
    gauss e m x ≤ (Real.sqrt (2*Real.pi)*e)⁻¹ := by
  apply mul_le_of_le_one_right (normalizer_pos he).le
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

lemma joint_sum {lam e : ℝ} (hl : 0 < lam) (he : 0 < e) (a b x : ℝ) :
    Summable (fun k => joint lam a b e k x) := by
  apply Summable.of_nonneg_of_le (fun k => (joint_pos hl he a b k x).le)
    (fun k => mul_le_mul_of_nonneg_left (gauss_bound he _ _) (prior_pos hl k).le)
    ((sum_prior lam).summable.mul_right ((Real.sqrt (2*Real.pi)*e)⁻¹))

lemma sum_pair_le {lam e : ℝ} (hl : 0 < lam) (he : 0 < e) (a b x : ℝ) {i j : ℕ}
    (hij : i ≠ j) : joint lam a b e i x + joint lam a b e j x ≤ marginal lam a b e x := by
  have h := (joint_sum hl he a b x).sum_le_tsum ({i,j} : Finset ℕ)
    (fun k _ => (joint_pos hl he a b k x).le)
  simpa [Finset.sum_pair hij,marginal] using h

lemma gauss_overlap {e : ℝ} (he : 0 < e) (u v x : ℝ) :
    Real.sqrt (gauss e u x * gauss e v x) =
      Real.exp (-(u-v)^2/(8*e^2)) * gauss e ((u+v)/2) x := by
  apply (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg (gauss_pos he _ _).le (gauss_pos he _ _).le)
    (mul_nonneg (Real.exp_pos _).le (gauss_pos he _ _).le)).2
  unfold gauss
  rw [show ∀ A B C : ℝ, A*(B*C)*(A*(B*C)) = (B*B)*((A*C)*(A*C)) by intros; ring,
    show ∀ A B C : ℝ, A*B*(A*C)=(A*A)*(B*C) by intros;ring, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real Filter
namespace FelixFisher

lemma prior_succ (lam : ℝ) (k : ℕ) :
    prior lam (k+1) = prior lam k * (lam / ((k:ℝ)+1)) := by
  unfold prior
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,div_eq_mul_inv,mul_inv_rev]
  ring

def majorant (lam : ℝ) (k : ℕ) : ℝ := (1+(k:ℝ))^4 * √(prior lam k)

lemma sum_majorant {lam : ℝ} (hl : 0 < lam) : Summable (majorant lam) := by
  refine summable_of_ratio_norm_eventually_le (r := (1/2 : ℝ)) (by norm_num) ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (1024*lam)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hs : √(lam / ((k:ℝ)+1)) ≤ 1/32 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    apply (div_le_iff₀ hk0).2
    nlinarith
  have hp : (1 + ((k+1:ℕ):ℝ))^4 ≤ 16*(1+(k:ℝ))^4 := by
    rw [Nat.cast_add_one]
    calc
      _ ≤ (2*(1+(k:ℝ)))^4 := by gcongr; linarith
      _ = _ := by ring
  change ‖(1 + ((k+1:ℕ):ℝ))^4 * √(prior lam (k+1))‖ ≤
    1/2 * ‖(1+(k:ℝ))^4 * √(prior lam k)‖
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    prior_succ,Real.sqrt_mul (prior_pos hl k).le]
  calc
    _ ≤ (16*(1+(k:ℝ))^4) * (√(prior lam k) * (1/32)) := by gcongr
    _ = _ := by ring

lemma weight_le_overlap {lam e : ℝ} (hl : 0 < lam) (he : 0 < e) (a b x : ℝ)
    {i j : ℕ} (hij : i ≠ j) :
    joint lam a b e i x * joint lam a b e j x / marginal lam a b e x ≤
      (1/2:ℝ) * √(prior lam i * prior lam j) *
      Real.exp (-(OMA.S_mo_441823.center a b i-OMA.S_mo_441823.center a b j)^2/(8*e^2)) *
      gauss e ((OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2) x := by
  let u := joint lam a b e i x
  let v := joint lam a b e j x
  have hu : 0<u := joint_pos hl he _ _ _ _
  have hv : 0<v := joint_pos hl he _ _ _ _
  have hc : u+v ≤ marginal lam a b e x := sum_pair_le hl he a b x hij
  have hgeom : 2*√(u*v) ≤ u+v := by
    rw [Real.sqrt_mul hu.le]
    nlinarith [sq_nonneg (√u-√v),Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
  have hpair : u*v/marginal lam a b e x ≤ (1/2:ℝ)*√(u*v) := by
    apply (div_le_iff₀ (lt_of_lt_of_le (add_pos hu hv) hc)).2
    nlinarith [mul_nonneg (Real.sqrt_nonneg (u*v)) (sub_nonneg.mpr (hgeom.trans hc)),
      Real.sq_sqrt (mul_nonneg hu.le hv.le)]
  have huv : u*v = (prior lam i*prior lam j)*
      (gauss e (OMA.S_mo_441823.center a b i) x * gauss e (OMA.S_mo_441823.center a b j) x) := by
    dsimp [u,v,joint]
    ring
  rw [huv,Real.sqrt_mul (mul_nonneg (prior_pos hl i).le (prior_pos hl j).le),
    gauss_overlap he] at hpair
  convert hpair using 1 <;> (try unfold joint) <;> ring

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real
namespace FelixFisher

def intercept (lam a : ℝ) : Fin 4 → ℝ := ![1/lam,0,-1/a,0]
def slope (a : ℝ) : Fin 4 → ℝ := ![0,-1/a^2,0,-2/a]
def indexShift (a : ℝ) : Fin 4 → ℝ := ![0,1/(2*a^3),0,0]
def power : Fin 4 → ℕ := ![3,1,1,0]
def scoreConst (lam a : ℝ) (r : Fin 4) : ℝ :=
  |intercept lam a r| + |slope a r| + |indexShift a r|

lemma score_gap {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e) (b x : ℝ)
    (i j : ℕ) (r : Fin 4) :
    e^3*(score lam a b e i x r-score lam a b e j x r) =
      e^(power r)*((i:ℝ)-j)*(intercept lam a r +
       slope a r * (x-(OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2) + indexShift a r*((i:ℝ)+j)) := by
  fin_cases r <;> simp [score,power,intercept,slope,indexShift,OMA.S_mo_441823.center]
    <;> field_simp [ha,hl.ne',he.ne'] <;> ring

private lemma linear_growth (A B C y : ℝ) {u : ℝ} (hu : 0≤u) :
    |A+B*y+C*u| ≤ (|A|+|B|+|C|)*((1+u)*(1+|y|)) := by
  let K := (1+u)*(1+|y|)
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [mul_nonneg hu (abs_nonneg y),abs_nonneg y]
  have hY : |y| ≤ K := by dsimp [K]; nlinarith [mul_nonneg hu (abs_nonneg y)]
  have hU : u ≤ K := by dsimp [K]; nlinarith [mul_nonneg hu (abs_nonneg y),abs_nonneg y]
  calc
    _ ≤ (|A| + |B| *|y|)+|C| *u := by
      calc
        _ ≤ |A+B*y|+|C*u| := abs_add_le _ _
        _ ≤ (|A|+|B*y|)+|C*u| := by gcongr; exact abs_add_le _ _
        _ = _ := by simp [abs_mul,abs_of_nonneg hu]
    _ ≤ (|A|+|B|+|C|)*K := by
      rw [add_mul,add_mul]
      exact add_le_add (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hK)
        (mul_le_mul_of_nonneg_left hY (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hU (abs_nonneg _))

lemma score_gap_bound {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e) (he1 : e≤1)
    (b x : ℝ) (i j : ℕ) (r : Fin 4) :
    e^3*|score lam a b e i x r-score lam a b e j x r| ≤
      scoreConst lam a r*(1+(i:ℝ)+j)^2 * (1+|x-(OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2|) := by
  let y := x-(OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2
  have hdiff : |(i:ℝ)-j| ≤ 1+((i:ℝ)+j) := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  have ht : 0 ≤ 1+((i:ℝ)+j) := by positivity
  calc
    _ = |e^3*(score lam a b e i x r-score lam a b e j x r)| := by
      rw [abs_mul,abs_of_pos (pow_pos he _)]
    _ = e^(power r)*|(i:ℝ)-j| *|intercept lam a r + slope a r*y + indexShift a r*((i:ℝ)+j)| := by
      rw [score_gap hl ha he,abs_mul,abs_mul,abs_of_pos (pow_pos he _)]
    _ ≤ (1*(1+((i:ℝ)+j))) * (scoreConst lam a r*((1+((i:ℝ)+j))*(1+|y|))) := by
      apply mul_le_mul
      · exact mul_le_mul (pow_le_one₀ he.le he1) hdiff (abs_nonneg _) zero_le_one
      · exact linear_growth _ _ _ _ (by positivity)
      · exact abs_nonneg _
      · positivity
    _ = _ := by dsimp [y];ring

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace FelixFisher

def spread (e : ℝ) : ℝ≥0 := ⟨e^2,sq_nonneg e⟩
lemma spread_ne {e : ℝ} (he : 0<e) : spread e ≠ 0 := by
  intro h
  have := congrArg NNReal.toReal h
  change e^2 = 0 at this
  nlinarith

lemma gauss_eq_pdf {e : ℝ} (he : 0<e) (m : ℝ) :
    gauss e m = gaussianPDFReal m (spread e) := by
  ext x
  unfold gauss gaussianPDFReal
  change _ = (√(2*π*e^2))⁻¹ * _
  rw [Real.sqrt_mul (x := 2*π) (by positivity),Real.sqrt_sq he.le]
  rfl

lemma gauss_integral {e : ℝ} (he : 0<e) (m : ℝ) : ∫ x, gauss e m x = 1 := by
  rw [gauss_eq_pdf he m]
  exact integral_gaussianPDFReal_eq_one _ (spread_ne he)

def envelope (e m x : ℝ) : ℝ := gauss e m x * (1+(x-m)^2)

lemma gaussian_envelope {e : ℝ} (he : 0<e) (m : ℝ) :
    Integrable (envelope e m) ∧ ∫ x, envelope e m x = 1+e^2 := by
  let ν := gaussianReal m (spread e)
  have hM : MemLp (fun x : ℝ => x-m) 2 ν :=
    (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const m)
  have h2 := hM.integrable_sq
  have h1 : Integrable (fun x : ℝ => 1+(x-m)^2) ν := (integrable_const 1).add h2
  constructor
  · rw [show ν = volume.withDensity (gaussianPDF m (spread e)) from
        gaussianReal_of_var_ne_zero m (spread_ne he)] at h1
    have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ (fun _ => gaussianPDF_lt_top))).1 h1
    change Integrable (fun x => gauss e m x * (1+(x-m)^2))
    rw [gauss_eq_pdf he m]
    simpa only [toReal_gaussianPDF,smul_eq_mul] using h
  · simp only [envelope,gauss_eq_pdf he]
    have hx := integral_gaussianReal_eq_integral_smul (μ := m) (f := fun x : ℝ => 1+(x-m)^2) (spread_ne he)
    simp only [smul_eq_mul] at hx
    rw [← hx]
    rw [integral_add (integrable_const _) h2]
    have hvar := variance_fun_id_gaussianReal (μ := m) (v := spread e)
    rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at hvar
    rw [hvar]
    simp only [integral_const, ν, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rfl

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real MeasureTheory
namespace FelixFisher

def factor (a e : ℝ) := Real.exp (-((1/a)^2)/(8*e^2))
def cost (lam a e : ℝ) (r s : Fin 4) : ℝ :=
  scoreConst lam a r * scoreConst lam a s / e^6 * factor a e
def integrand (lam a b e : ℝ) (i j : ℕ) (r s : Fin 4) (x : ℝ) : ℝ :=
  (joint lam a b e i x * joint lam a b e j x / marginal lam a b e x) *
    ((score lam a b e i x r-score lam a b e j x r) *
     (score lam a b e i x s-score lam a b e j x s))

lemma scoreConst_nonneg (lam a : ℝ) (r : Fin 4) : 0 ≤ scoreConst lam a r := by
  unfold scoreConst
  positivity

lemma factor_le {a e : ℝ} (b : ℝ) {i j : ℕ} (hij : i≠j) :
    Real.exp (-(OMA.S_mo_441823.center a b i-OMA.S_mo_441823.center a b j)^2/(8*e^2)) ≤ factor a e := by
  have hsq : (1:ℝ) ≤ ((i:ℝ)-j)^2 := by
    rcases lt_or_gt_of_ne hij with h|h
    · have h' : (i:ℝ)+1≤ j := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0≤(j:ℝ)-i+1 by linarith)]
    · have h' : (j:ℝ)+1≤ i := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0≤(i:ℝ)-j+1 by linarith)]
  unfold factor
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold OMA.S_mo_441823.center
  rw [show b+(i:ℝ)/a-(b+(j:ℝ)/a) = ((i:ℝ)-j)*(1/a) by ring,mul_pow]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (1/a))]

lemma pointwise {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e) (he1 : e≤1)
    (b x : ℝ) (i j : ℕ) (r s : Fin 4) :
    |integrand lam a b e i j r s x| ≤
      (cost lam a e r s * (majorant lam i * majorant lam j)) *
      (gauss e ((OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2) x *
       (1+(x-(OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2)^2)) := by
  let m := (OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2
  let y := x-m
  have hCr := scoreConst_nonneg lam a r
  have hCs := scoreConst_nonneg lam a s
  have hg0 := (gauss_pos he ((OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2) x).le
  have hg : 0 ≤ gauss e m x := (gauss_pos he _ _).le
  have hf : 0 ≤ factor a e := (Real.exp_pos _).le
  by_cases hij : i=j
  · subst j
    simp only [integrand,sub_self,mul_zero,abs_zero,cost,majorant]
    positivity
  have hpos : 0 ≤ joint lam a b e i x * joint lam a b e j x / marginal lam a b e x := by
    have hk := sum_pair_le hl he a b x hij
    have h1 := joint_pos hl he a b i x
    have h2 := joint_pos hl he a b j x
    exact div_nonneg (mul_nonneg h1.le h2.le) (by linarith)
  have hw := weight_le_overlap hl he a b x hij
  have hwt : joint lam a b e i x * joint lam a b e j x / marginal lam a b e x ≤
      (1/2:ℝ) * √(prior lam i) * √(prior lam j) * factor a e * gauss e m x := by
    rw [Real.sqrt_mul (prior_pos hl i).le] at hw
    calc
      _ ≤ _ := hw
      _ ≤ _ := by rw [← mul_assoc];gcongr; exact factor_le b hij
  let Δ := fun r : Fin 4 => score lam a b e i x r-score lam a b e j x r
  let A := 1+(i:ℝ)+j
  have hs (r : Fin 4) : |Δ r| ≤ scoreConst lam a r*A^2*(1+|y|) / e^3 :=
    (le_div_iff₀ (pow_pos he _)).2 <| by
      rw [mul_comm];exact score_gap_bound hl ha he he1 b x i j r
  have hden : e^3 ≠ 0 := pow_ne_zero _ he.ne'
  have hn : A^4 ≤ (1+(i:ℝ))^4*(1+(j:ℝ))^4 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by dsimp [A];positivity)
    dsimp [A]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) j)]
  have hy : (1+|y|)^2 ≤ 2*(1+y^2) := by
    nlinarith [sq_nonneg (1-|y|),sq_abs y]
  unfold integrand
  rw [abs_mul,abs_of_nonneg hpos,abs_mul]
  calc
    _ ≤ _ := mul_le_mul hwt (mul_le_mul (hs r) (hs s) (abs_nonneg _) (by positivity))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    _ = (scoreConst lam a r*scoreConst lam a s/e^6*factor a e) *
        (√(prior lam i)*√(prior lam j)) * gauss e m x * (A^4 * ((1+|y|)^2/2)) := by ring
    _ ≤ (scoreConst lam a r*scoreConst lam a s/e^6*factor a e) *
        (√(prior lam i)*√(prior lam j)) * gauss e m x *
        (((1+(i:ℝ))^4*(1+(j:ℝ))^4)*(1+y^2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hn (by linarith) (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold cost majorant; dsimp [y,m];ring

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace FelixFisher

def mass (lam : ℝ) : ℝ := ∑' k, majorant lam k

lemma integral_pair_bound {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (he1 : e≤1) (b : ℝ) (i j : ℕ) (r s : Fin 4) :
    ‖∫ x, integrand lam a b e i j r s x‖ ≤
      (2*cost lam a e r s) * majorant lam i * majorant lam j := by
  let m := (OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2
  let C := cost lam a e r s * (majorant lam i*majorant lam j)
  have hC : 0≤C := by
    dsimp [C,cost,majorant,factor]
    have h1 := scoreConst_nonneg lam a r
    have h2 := scoreConst_nonneg lam a s
    positivity
  have h := (gaussian_envelope he m)
  calc
    _ ≤ ∫ x, C*envelope e m x := norm_integral_le_of_norm_le (h.1.const_mul C)
      (ae_of_all _ fun x => pointwise hl ha he he1 b x i j r s)
    _ = C*(1+e^2) := by rw [integral_const_mul,h.2]
    _ ≤ C*2 := by gcongr; nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]
    _ = _ := by dsimp [C];ring

lemma missing_upper {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e) (he1 : e≤1)
    (b : ℝ) (r s : Fin 4) :
    |missingEntry lam a b e r s| ≤ scoreConst lam a r * scoreConst lam a s * mass lam^2 *
      ((e⁻¹)^6*factor a e) := by
  have hs : HasSum (majorant lam) (mass lam) := (sum_majorant hl).hasSum
  let C := 2*cost lam a e r s
  let f := fun i j : ℕ => ∫ x : ℝ, integrand lam a b e i j r s x
  have hrow (i : ℕ) : ‖∑' j, f i j‖ ≤ C*majorant lam i*mass lam :=
    tsum_of_norm_bounded (hs.mul_left (C*majorant lam i))
      (fun j => integral_pair_bound hl ha he he1 b i j r s)
  have hall : ‖∑' i, ∑' j, f i j‖ ≤ C*mass lam*mass lam :=
    tsum_of_norm_bounded ((hs.mul_left C).mul_right (mass lam)) hrow
  change |(1/2:ℝ)*(∑' i, ∑' j, f i j)| ≤ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  calc
    _ ≤ (1/2:ℝ)*(C*mass lam*mass lam) := mul_le_mul_of_nonneg_left hall (by norm_num)
    _ = _ := by dsimp [C,cost];ring

lemma scale_limit {a : ℝ} (ha : a≠0) :
    Tendsto (fun e : ℝ => (e⁻¹)^6*factor a e) (𝓝[>] 0) (𝓝 0) := by
  let c := (1/a)^2/8
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : Tendsto (fun e : ℝ => (e⁻¹)^2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : 2≠0)).comp tendsto_inv_nhdsGT_zero
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) c hc).comp ht
  apply H.congr'
  filter_upwards with e
  dsimp [factor,c]
  rw [show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
  congr 1
  · ring
  · congr 1
    ring

theorem missing_tendsto {lam a : ℝ} (hl : 0<lam) (ha : a≠0)
    (b : ℝ) (r s : Fin 4) :
    Tendsto (fun e => missingEntry lam a b e r s) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e he he1
    exact missing_upper hl ha he he1.le b r s
  · simpa using (scale_limit ha).const_mul (scoreConst lam a r * scoreConst lam a s * mass lam^2)

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real MeasureTheory
namespace FelixFisher

lemma measurable_pair (lam a b e : ℝ) (i j : ℕ) (r s : Fin 4) :
    Measurable (integrand lam a b e i j r s) := by
  have hJ (k : ℕ) : Measurable (joint lam a b e k) := by
    unfold joint gauss
    fun_prop
  have hM : Measurable (marginal lam a b e) := Measurable.tsum hJ
  have hS (k : ℕ) (z : Fin 4) : Measurable (fun x => score lam a b e k x z) := by
    fin_cases z <;> simp [score] <;> fun_prop
  unfold integrand
  exact ((hJ i).mul (hJ j) |>.div hM).mul (((hS i r).sub (hS j r)).mul ((hS i s).sub (hS j s)))

lemma absolute_pair {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (he1 : e≤1) (b : ℝ) (i j : ℕ) (r s : Fin 4) :
    Integrable (integrand lam a b e i j r s) ∧
    ∫ x, ‖integrand lam a b e i j r s x‖ ≤
      (2*cost lam a e r s) * (majorant lam i * majorant lam j) := by
  let m := (OMA.S_mo_441823.center a b i+OMA.S_mo_441823.center a b j)/2
  let C := cost lam a e r s * (majorant lam i*majorant lam j)
  have hC : 0≤C := by
    dsimp [C,cost,majorant,factor]
    have h1 := scoreConst_nonneg lam a r
    have h2 := scoreConst_nonneg lam a s
    positivity
  have h := gaussian_envelope he m
  have hB := h.1.const_mul C
  have hp : ∀ x, ‖integrand lam a b e i j r s x‖ ≤ C*envelope e m x :=
    fun x => pointwise hl ha he he1 b x i j r s
  have hInt := hB.mono' (measurable_pair lam a b e i j r s).aestronglyMeasurable (ae_of_all _ hp)
  refine ⟨hInt,?_⟩
  calc
    _ ≤ ∫ x, C*envelope e m x := integral_mono hInt.norm hB hp
    _ = C*(1+e^2) := by rw [integral_const_mul,h.2]
    _ ≤ C*2 := by gcongr; nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]
    _ = _ := by dsimp [C];ring

lemma majorant_product {lam : ℝ} (hl : 0<lam) :
    Summable (fun p : ℕ×ℕ => majorant lam p.1 * majorant lam p.2) :=
  summable_mul_of_summable_norm (sum_majorant hl).norm (sum_majorant hl).norm

lemma absolute_sum {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (he1 : e≤1) (b : ℝ) (r s : Fin 4) :
    Summable (fun p : ℕ×ℕ => ∫ x, ‖integrand lam a b e p.1 p.2 r s x‖) :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun p => (absolute_pair hl ha he he1 b p.1 p.2 r s).2)
    ((majorant_product hl).mul_left (2*cost lam a e r s))

lemma envelope_upper {e : ℝ} (he : 0<e) (m x : ℝ) :
    envelope e m x ≤ (Real.sqrt (2*π)*e)⁻¹*(1+2*e^2) := by
  let t := (x-m)^2/(2*e^2)
  have ht : 0 ≤ t := by dsimp [t];positivity
  have ht' : t*(2*e^2) = (x-m)^2 := div_mul_cancel₀ _ (by positivity)
  have hb := Real.add_one_le_exp t
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  unfold envelope gauss
  rw [show -(x-m)^2/(2*e^2) = -t by dsimp [t];ring,Real.exp_neg,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (normalizer_pos he).le
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  nlinarith [mul_nonneg (show 0≤Real.exp t - t from by linarith) (sq_nonneg e)]

lemma pointwise_summable {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (he1 : e≤1) (b x : ℝ) (r s : Fin 4) :
    Summable (fun p : ℕ×ℕ => integrand lam a b e p.1 p.2 r s x) := by
  have hC : 0 ≤ cost lam a e r s := by
    unfold cost factor
    have h1 := scoreConst_nonneg lam a r
    have h2 := scoreConst_nonneg lam a s
    positivity
  apply Summable.of_norm_bounded (((majorant_product hl).mul_left (cost lam a e r s)).mul_right
    ((Real.sqrt (2*π)*e)⁻¹*(1+2*e^2)))
  intro p
  apply (pointwise hl ha he he1 b x p.1 p.2 r s).trans
  apply mul_le_mul_of_nonneg_left (envelope_upper he _ _) _
  unfold majorant
  positivity

theorem missingEntry_eq_integral {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (he1 : e≤1) (b : ℝ) (r s : Fin 4) :
    missingEntry lam a b e r s = (1/2:ℝ)*∫ x, ∑' i, ∑' j, integrand lam a b e i j r s x := by
  let F := fun (p : ℕ×ℕ) (x : ℝ) => integrand lam a b e p.1 p.2 r s x
  have hI (p : ℕ×ℕ) : Integrable (F p) := (absolute_pair hl ha he he1 b _ _ _ _).1
  have hs := absolute_sum hl ha he he1 b r s
  have h := hasSum_integral_of_summable_integral_norm hI hs
  change (1/2:ℝ)*(∑' i, ∑' j, ∫ x, F (i,j) x) = _
  rw [← h.summable.tsum_prod, h.tsum_eq]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun x => (pointwise_summable hl ha he he1 b x r s).tsum_prod)

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace FelixFisher

private lemma mgf_deriv (v : ℝ) :
    deriv (fun t : ℝ => Real.exp (v*t^2/2)) = fun t => v*t*Real.exp (v*t^2/2) := by
  ext t
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id, Nat.cast_ofNat,
    DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
    Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
  ring

private lemma mgf_d2 (v : ℝ) : iteratedDeriv 2 (fun t : ℝ => Real.exp (v*t^2/2)) =
    fun t => (v+v^2*t^2)*Real.exp (v*t^2/2) := by
  ext t
  rw [iteratedDeriv_succ,iteratedDeriv_one,mgf_deriv,deriv_fun_mul (by fun_prop) (by fun_prop),mgf_deriv]
  simp
  ring

private lemma mgf_d3 (v : ℝ) : iteratedDeriv 3 (fun t : ℝ => Real.exp (v*t^2/2)) =
    fun t => (3*v^2*t+v^3*t^3)*Real.exp (v*t^2/2) := by
  ext t
  rw [iteratedDeriv_succ,mgf_d2,deriv_fun_mul (by fun_prop) (by fun_prop),mgf_deriv]
  have H := ((hasDerivAt_const t v).add (((hasDerivAt_id t).pow 2).const_mul (v^2))).deriv
  simp only [Pi.add_def,Pi.pow_apply,id_eq,zero_add] at H
  rw [H]
  simp
  ring

lemma gaussian_moment (m : ℝ) (v : ℝ≥0) (d : Fin 5) :
    (∫ x, (x-m)^d.val ∂gaussianReal m v) = (![1,0,(v:ℝ),0,3*(v:ℝ)^2] : Fin 5→ℝ) d := by
  have h : (∫ x, (x-m)^d.val ∂gaussianReal m v) = iteratedDeriv d.val
      (fun t : ℝ => Real.exp ((v:ℝ)*t^2/2)) 0 := by
    have h1 := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) d.val
    rw [mgf_fun_id_gaussianReal] at h1
    simp only [zero_mul,zero_add,Pi.pow_apply] at h1
    rw [h1]
    have hmap := integral_map (μ := gaussianReal m v) (φ := fun x : ℝ => x-m)
      (f := fun x : ℝ => x^d.val) (by fun_prop) (by fun_prop)
    simpa [gaussianReal_map_sub_const] using hmap.symm
  rw [h]
  fin_cases d
  · simp
  · simp [mgf_deriv]
  · change iteratedDeriv 2 _ 0 = _
    rw [mgf_d2]
    simp
  · change iteratedDeriv 3 _ 0 = _
    rw [mgf_d3]
    simp
  · change iteratedDeriv 4 _ 0 = _
    rw [iteratedDeriv_succ,mgf_d3,deriv_fun_mul (by fun_prop) (by fun_prop),mgf_deriv]
    norm_num
    have hder := (((hasDerivAt_id (0:ℝ)).const_mul (3*(v:ℝ)^2)).add
      (((hasDerivAt_id (0:ℝ)).pow 3).const_mul ((v:ℝ)^3))).deriv
    simpa [Pi.add_def] using hder

lemma integrable_center_pow (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => (x-m)^k) (gaussianReal m v) := by
  have h : MemLp (fun x : ℝ => x-m) (k:ℝ≥0∞) (gaussianReal m v) :=
    (memLp_id_gaussianReal' (k:ℝ≥0∞) (by simp)).sub (memLp_const m)
  exact (h.integrable_norm_pow').mono' (by fun_prop) (by
    exact ae_of_all _ (fun x => by simp [Real.norm_eq_abs]))

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
namespace FelixFisher

lemma prior_first (lam : ℝ) : HasSum (fun k : ℕ => prior lam k*k) lam := by
  rw [← hasSum_nat_add_iff' 1]
  convert! (sum_prior lam).mul_right lam using 1
  · ext k
    rw [prior_succ,Nat.cast_add_one]
    field_simp
  · simp

lemma prior_second (lam : ℝ) : HasSum (fun k : ℕ => prior lam k*(k:ℝ)^2) (lam^2+lam) := by
  rw [← hasSum_nat_add_iff' 1]
  convert! ((prior_first lam).add (sum_prior lam)).mul_right lam using 1
  · ext k
    rw [prior_succ,Nat.cast_add_one]
    field_simp
  · simp
    ring

lemma prior_quadrature (lam U V W : ℝ) :
    HasSum (fun k : ℕ => prior lam k*(U+V*k+W*(k:ℝ)^2))
      (U+V*lam+W*(lam^2+lam)) := by
  convert! (((sum_prior lam).mul_right U).add ((prior_first lam).mul_left V)).add
    ((prior_second lam).mul_left W) using 1
  · ext k
    ring
  · ring

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace FelixFisher

def poly4 (c : Fin 5 → ℝ) (y : ℝ) := ∑ d : Fin 5, c d * y^d.val

lemma weighted_quartic {e : ℝ} (he : 0<e) (m : ℝ) (c : Fin 5 → ℝ) :
    Integrable (fun x => gauss e m x * poly4 c (x-m)) ∧
    (∫ x, gauss e m x * poly4 c (x-m)) = c 0+c 2*e^2+c 4*(3*e^4) := by
  let ν := gaussianReal m (spread e)
  have hI (d : Fin 5) : Integrable (fun x : ℝ => c d*(x-m)^d.val) ν :=
    (integrable_center_pow m (spread e) _).const_mul _
  have h := integrable_finsetSum' (μ := ν) Finset.univ (fun d _ => hI d)
  change Integrable (fun x => poly4 c (x-m)) ν at h
  constructor
  · rw [show ν = volume.withDensity (gaussianPDF m (spread e)) from
        gaussianReal_of_var_ne_zero m (spread_ne he)] at h
    have hi := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ (fun _ => gaussianPDF_lt_top))).1 h
    rw [gauss_eq_pdf he m]
    simpa only [toReal_gaussianPDF,smul_eq_mul] using hi
  · have hx := integral_gaussianReal_eq_integral_smul (μ := m) (f := fun x => poly4 c (x-m)) (spread_ne he)
    simp only [smul_eq_mul] at hx
    rw [gauss_eq_pdf he m,← hx]
    unfold poly4
    rw [integral_finsetSum Finset.univ (fun d _ => hI d)]
    simp_rw [integral_const_mul]
    change (∑ d : Fin 5, c d*(∫ x, (x-m)^d.val ∂gaussianReal m (spread e))) = _
    simp_rw [gaussian_moment m (spread e)]
    simp [Fin.sum_univ_succ]
    change c 0 + (c 2 * e^2 + c 4 * (3*(e^2)^2)) = _
    ring

def polyProduct (A B C D E F : ℝ) : Fin 5 → ℝ :=
  ![A*D,A*E+B*D,A*F+B*E+C*D,B*F+C*E,C*F]

lemma polyProduct_eval (A B C D E F y : ℝ) :
    poly4 (polyProduct A B C D E F) y = (A+B*y+C*y^2)*(D+E*y+F*y^2) := by
  simp [poly4,polyProduct,Fin.sum_univ_succ]
  ring

end FelixFisher
end

section
open OMA.S_mo_441823
open MeasureTheory
open scoped ENNReal NNReal
namespace FelixFisher

lemma integrable_series {F : ℕ → ℝ → ℝ} (hi : ∀ n, Integrable (F n))
    (hs : Summable (fun n => ∫ x, ‖F n x‖)) :
    Integrable (fun x => ∑' n, F n x) := by
  constructor
  · exact (AEMeasurable.tsum fun n => (hi n).aemeasurable).aestronglyMeasurable
  rw [hasFiniteIntegral_iff_enorm]
  apply lt_of_le_of_lt (lintegral_mono (fun x => enorm_tsum_le_tsum_enorm (f := fun n => F n x))) _
  rw [lintegral_tsum (fun n => (hi n).aestronglyMeasurable.enorm)]
  have h (n : ℕ) : ∫⁻ x, ‖F n x‖ₑ = ‖∫ x, ‖F n x‖‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hi n).norm,ENNReal.coe_nnreal_eq]
    have hg : (0:ℝ) ≤ ∫ x : ℝ, |F n x| := integral_nonneg (fun x => abs_nonneg _)
    simp only [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hg]
  rw [funext h,lt_top_iff_ne_top]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hs.abs

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real MeasureTheory
namespace FelixFisher

def scA (lam e : ℝ) (k : ℕ) : Fin 4 → ℝ := ![(k:ℝ)/lam-1,0,0,-1/e]
def scB (a e : ℝ) (k : ℕ) : Fin 4 → ℝ := ![0,-(k:ℝ)/(a^2*e^2),1/e^2,0]
def scC (e : ℝ) : Fin 4 → ℝ := ![0,0,0,1/e^3]

lemma score_polynomial (lam a b e x : ℝ) (k : ℕ) (r : Fin 4) :
    score lam a b e k x r = scA lam e k r + scB a e k r*(x-OMA.S_mo_441823.center a b k) +
      scC e r*(x-OMA.S_mo_441823.center a b k)^2 := by
  fin_cases r <;> simp [score,scA,scB,scC] <;> ring

def Q0 (e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0;0,0,0,0;0,0,1/e^2,0;0,0,0,2/e^2]
def Q1 (lam a e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2/lam,0,0,0;0,0,-1/(a^2*e^2),0;0,-1/(a^2*e^2),0,0;0,0,0,0]
def Q2 (lam a e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/lam^2,0,0,0;0,1/(a^4*e^2),0,0;0,0,0,0;0,0,0,0]


def completeKernel (lam a b e : ℝ) (k : ℕ) (r s : Fin 4) (x : ℝ) :=
  joint lam a b e k x * (score lam a b e k x r * score lam a b e k x s)

lemma complete_cond {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e) (b : ℝ)
    (k : ℕ) (r s : Fin 4) :
    Integrable (completeKernel lam a b e k r s) ∧
    ∫ x, completeKernel lam a b e k r s x =
      prior lam k * (Q0 e r s + Q1 lam a e r s*k + Q2 lam a e r s*(k:ℝ)^2) := by
  let c := polyProduct (scA lam e k r) (scB a e k r) (scC e r)
    (scA lam e k s) (scB a e k s) (scC e s)
  have hq := weighted_quartic he (OMA.S_mo_441823.center a b k) c
  have hid : completeKernel lam a b e k r s = fun x =>
      prior lam k * (gauss e (OMA.S_mo_441823.center a b k) x * poly4 c (x-OMA.S_mo_441823.center a b k)) := by
    ext x
    unfold completeKernel joint
    rw [score_polynomial lam a b e x k r,score_polynomial lam a b e x k s,polyProduct_eval]
    ring
  rw [hid,integral_const_mul,hq.2]
  refine ⟨hq.1.const_mul _,congrArg _ ?_⟩
  fin_cases r <;> fin_cases s <;> simp [c,polyProduct,scA,scB,scC,Q0,Q1,Q2] <;>
    field_simp [hl.ne',ha,he.ne'] <;> ring

lemma complete_terms_sum {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (b : ℝ) (r s : Fin 4) :
    HasSum (fun k => ∫ x, completeKernel lam a b e k r s x) (fullMatrix lam a e r s) := by
  simp_rw [(complete_cond hl ha he b _ r s).2]
  convert! prior_quadrature lam (Q0 e r s) (Q1 lam a e r s) (Q2 lam a e r s) using 1
  fin_cases r <;> fin_cases s <;> simp [fullMatrix,Q0,Q1,Q2] <;>
    field_simp [hl.ne',ha,he.ne']
  all_goals ring

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open MeasureTheory Real
namespace FelixFisher

def completeScoreMoment (lam a b e : ℝ) (r s : Fin 4) : ℝ :=
  ∫ x, ∑' k, completeKernel lam a b e k r s x

lemma complete_absolute {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (b : ℝ) (r s : Fin 4) : Summable (fun k => ∫ x, ‖completeKernel lam a b e k r s x‖) := by
  have hI (k) (r s : Fin 4) := (complete_cond hl ha he b k r s).1
  have hs := (complete_terms_sum hl ha he b r r).summable.add (complete_terms_sum hl ha he b s s).summable
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun x => norm_nonneg _)) _ hs
  intro k
  change (∫ x, ‖completeKernel lam a b e k r s x‖) ≤
    (∫ x, completeKernel lam a b e k r r x) + ∫ x, completeKernel lam a b e k s s x
  rw [← integral_add (hI k r r) (hI k s s)]
  apply integral_mono (hI k r s).norm ((hI k r r).add (hI k s s))
  intro x
  simp only [Pi.add_apply,Real.norm_eq_abs,completeKernel,abs_mul,abs_of_pos (joint_pos hl he a b k x),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (joint_pos hl he a b k x).le
  nlinarith [sq_nonneg (|score lam a b e k x r|-|score lam a b e k x s|),
    sq_abs (score lam a b e k x r),sq_abs (score lam a b e k x s),
    sq_nonneg (score lam a b e k x r),sq_nonneg (score lam a b e k x s)]

theorem completeScoreMoment_integrable {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (b : ℝ) (r s : Fin 4) :
    Integrable (fun x => ∑' k, completeKernel lam a b e k r s x) :=
  integrable_series (fun k => (complete_cond hl ha he b k r s).1) (complete_absolute hl ha he b r s)

theorem completeScoreMoment_eq {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (b : ℝ) (r s : Fin 4) : completeScoreMoment lam a b e r s = fullMatrix lam a e r s := by
  unfold completeScoreMoment
  rw [← integral_tsum_of_summable_integral_norm (fun k => (complete_cond hl ha he b k r s).1)
    (complete_absolute hl ha he b r s)]
  exact (complete_terms_sum hl ha he b r s).tsum_eq

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open MeasureTheory Real Set
namespace FelixFisher

def spacing (a : ℝ) : ℝ := |1/a|
def mid (a b : ℝ) : ℝ := b+1/(2*a)
def pref (e : ℝ) : ℝ := (√(2*π)*e)⁻¹

lemma lattice_mid (a b : ℝ) (k : ℕ) :
    |OMA.S_mo_441823.center a b k - mid a b| = |(k:ℝ)-1/2| * spacing a := by
  rw [show OMA.S_mo_441823.center a b k-mid a b = ((k:ℝ)-1/2)*(1/a) by
    unfold OMA.S_mo_441823.center mid
    ring_nf]
  exact abs_mul _ _

lemma min_lattice (a b : ℝ) (k : ℕ) :
    spacing a/2 ≤ |OMA.S_mo_441823.center a b k - mid a b| := by
  rw [lattice_mid]
  have h : (1/2:ℝ) ≤ |(k:ℝ)-1/2| := by
    cases k with
    | zero => norm_num
    | succ k =>
      rw [Nat.cast_add_one,abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])]
      linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h0 : 0 ≤ spacing a := abs_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr h) h0]

lemma first_lattice (a b : ℝ) {k : ℕ} (hk : k=0 ∨ k=1) :
    |OMA.S_mo_441823.center a b k-mid a b| = spacing a/2 := by
  rcases hk with rfl|rfl <;> rw [lattice_mid] <;> norm_num <;> ring

lemma marginal_mid_bound {lam e : ℝ} (hl : 0<lam) (he : 0<e) (a b x : ℝ)
    (hW : |x-mid a b| ≤ e^2) (hd : e^2 ≤ spacing a/2) :
    marginal lam a b e x ≤ pref e*Real.exp (-(spacing a/2-e^2)^2/(2*e^2)) := by
  let M := pref e*Real.exp (-(spacing a/2-e^2)^2/(2*e^2))
  change ∑' k, joint lam a b e k x ≤ M
  have h (k : ℕ) : joint lam a b e k x ≤ prior lam k*M := by
    have htri := abs_sub_le (OMA.S_mo_441823.center a b k) x (mid a b)
    rw [abs_sub_comm (OMA.S_mo_441823.center a b k) x] at htri
    have hx : spacing a/2-e^2 ≤ |x-OMA.S_mo_441823.center a b k| := by linarith [min_lattice a b k]
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hd) hx 2
    rw [sq_abs] at hsq
    apply mul_le_mul_of_nonneg_left _ (prior_pos hl k).le
    unfold gauss M pref
    gcongr
  have H := (joint_sum hl he a b x).tsum_le_tsum h ((sum_prior lam).summable.mul_right M)
  simpa only [(sum_prior lam).tsum_eq,tsum_mul_right,one_mul] using H

lemma first_joint_lower {lam e : ℝ} (hl : 0<lam) (he : 0<e) (a b x : ℝ)
    (hW : |x-mid a b| ≤ e^2) {k : ℕ} (hk : k=0 ∨ k=1) :
    prior lam k * (pref e*Real.exp (-(spacing a/2+e^2)^2/(2*e^2))) ≤ joint lam a b e k x := by
  have htri := abs_sub_le x (mid a b) (OMA.S_mo_441823.center a b k)
  rw [abs_sub_comm (mid a b),first_lattice a b hk] at htri
  have hx : |x-OMA.S_mo_441823.center a b k| ≤ spacing a/2+e^2 := by linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hsq
  apply mul_le_mul_of_nonneg_left _ (prior_pos hl k).le
  unfold gauss pref
  gcongr

lemma first_weight_lower {lam e : ℝ} (hl : 0<lam) (he : 0<e) (he1 : e≤1)
    (a b x : ℝ) (hW : |x-mid a b| ≤ e^2) (hd : e^2 ≤ spacing a/2) :
    prior lam 0 * prior lam 1 * pref e * Real.exp (-3*spacing a/2-1/2) * factor a e ≤
    joint lam a b e 0 x * joint lam a b e 1 x / marginal lam a b e x := by
  let d := spacing a
  let P := pref e
  have hP : 0 < P := normalizer_pos he
  let U := -(d/2+e^2)^2/(2*e^2)
  let L := -(d/2-e^2)^2/(2*e^2)
  have hE : 2*U-L = -((1/a)^2)/(8*e^2) -3*d/2-e^2/2 := by
    have hds : d^2 = (1/a)^2 := sq_abs _
    rw [← hds]
    dsimp [U,L]
    field_simp
    ring
  have hsplit : Real.exp (-3*d/2-1/2)*factor a e ≤ Real.exp (2*U-L) := by
    unfold factor
    rw [← Real.exp_add,Real.exp_le_exp,hE]
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)]
  have hG := marginal_mid_bound hl he a b x hW hd
  have h0 := first_joint_lower hl he a b x hW (k:=0) (Or.inl rfl)
  have h1 := first_joint_lower hl he a b x hW (k:=1) (Or.inr rfl)
  have hm : 0 < marginal lam a b e x := lt_of_lt_of_le
    (add_pos (joint_pos hl he a b 0 x) (joint_pos hl he a b 1 x)) (sum_pair_le hl he a b x (by decide))
  have hratio : Real.exp (2*U-L)*(P*Real.exp L) = P*(Real.exp U)^2 := by
    rw [mul_left_comm,← Real.exp_add,← Real.exp_nat_mul]
    ring_nf
  apply (le_div_iff₀ hm).2
  calc
    _ ≤ ((prior lam 0*prior lam 1*P)*Real.exp (2*U-L)) * (P*Real.exp L) := by
      apply mul_le_mul _ hG hm.le (by have := prior_pos hl 0; have := prior_pos hl 1; positivity)
      rw [mul_assoc (prior lam 0*prior lam 1*P)]
      exact mul_le_mul_of_nonneg_left hsplit (by have := prior_pos hl 0; have := prior_pos hl 1; positivity)
    _ = (prior lam 0*(P*Real.exp U))*(prior lam 1*(P*Real.exp U)) := by
      rw [mul_assoc (prior lam 0*prior lam 1*P),hratio]
      ring
    _ ≤ _ := mul_le_mul h0 h1 (by have := prior_pos hl 1; positivity) (joint_pos hl he _ _ _ _).le

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open MeasureTheory Real Set
namespace FelixFisher

def lowerConst (lam a : ℝ) : ℝ := prior lam 0*prior lam 1*Real.exp (-3*spacing a/2-1/2) /
  (√(2*π)*lam^2)

lemma lowerConst_pos {lam : ℝ} (hl : 0<lam) (a : ℝ) : 0 < lowerConst lam a := by
  unfold lowerConst
  have hp := prior_pos hl 0
  have hq := prior_pos hl 1
  positivity

lemma diag_nonneg {lam e : ℝ} (hl : 0<lam) (he : 0<e) (a b x : ℝ) (i j : ℕ) (r : Fin 4) :
    0 ≤ integrand lam a b e i j r r x := by
  have hM : 0 ≤ marginal lam a b e x := tsum_nonneg (fun k => (joint_pos hl he a b k x).le)
  exact mul_nonneg (div_nonneg (mul_nonneg (joint_pos hl he _ _ _ _).le
    (joint_pos hl he _ _ _ _).le) hM) (mul_self_nonneg _)

lemma integral_pair_le_missing {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e)
    (he1 : e≤1) (b : ℝ) (i j : ℕ) (r : Fin 4) :
    (1/2:ℝ)*(∫ x, integrand lam a b e i j r r x) ≤ missingEntry lam a b e r r := by
  let f := fun p : ℕ×ℕ => ∫ x, integrand lam a b e p.1 p.2 r r x
  have hs : Summable f := (absolute_sum hl ha he he1 b r r).of_norm_bounded
    (fun p => norm_integral_le_integral_norm (integrand lam a b e p.1 p.2 r r))
  have h := hs.le_tsum (i,j) fun p _ => integral_nonneg (fun x => diag_nonneg hl he a b x p.1 p.2 r)
  change (1/2:ℝ)*f (i,j) ≤ (1/2)*(∑' i, ∑' j, f (i,j))
  rw [← hs.tsum_prod]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

lemma missing_lower {lam a e : ℝ} (hl : 0<lam) (ha : a≠0) (he : 0<e) (he1 : e≤1)
    (b : ℝ) (hd : e^2 ≤ spacing a/2) :
    lowerConst lam a*e*factor a e ≤ missingEntry lam a b e 0 0 := by
  let z := mid a b
  let J := Icc (z-e^2) (z+e^2)
  let c := prior lam 0*prior lam 1*pref e*Real.exp (-3*spacing a/2-1/2)*factor a e*(1/lam)^2
  let f := integrand lam a b e 0 1 0 0
  have h (x : ℝ) (hx : x∈J) : c≤ f x := by
    have hW : |x-z| ≤ e^2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hlb := first_weight_lower hl he he1 a b x hW hd
    calc
      _ ≤ (joint lam a b e 0 x*joint lam a b e 1 x/marginal lam a b e x)*(1/lam)^2 :=
        mul_le_mul_of_nonneg_right hlb (sq_nonneg _)
      _ = _ := by dsimp [f,integrand,score];ring
  have hInt : Integrable f := (absolute_pair hl ha he he1 b 0 1 0 0).1
  have hseg : (∫ x in J, c) ≤ ∫ x in J, f x := setIntegral_mono_on
    (integrableOn_const (measure_Icc_lt_top.ne)) hInt.integrableOn measurableSet_Icc h
  have hfull : (∫ x in J, f x) ≤ ∫ x, f x := setIntegral_le_integral hInt
    (ae_of_all _ (fun x => diag_nonneg hl he a b x 0 1 0))
  have hvol : volume.real J = 2*e^2 := by
    rw [Real.volume_real_Icc_of_le (show z-e^2 ≤ z+e^2 by nlinarith [sq_nonneg e])]
    ring
  calc
    _ = (1/2:ℝ)*(∫ x in J, c) := by
      rw [setIntegral_const,hvol,smul_eq_mul]
      dsimp [c,pref,lowerConst]
      field_simp
    _ ≤ (1/2:ℝ)*(∫ x, f x) := mul_le_mul_of_nonneg_left (hseg.trans hfull) (by norm_num)
    _ ≤ _ := integral_pair_le_missing hl ha he he1 b 0 1 0

end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace FelixFisher

def totalLoss (lam a b e : ℝ) : ℝ :=
  ∑ r : Fin 4, ∑ s : Fin 4, |missingEntry lam a b e r s|

private def globalC (lam a : ℝ) : ℝ :=
  1 + ∑ r : Fin 4, ∑ s : Fin 4, scoreConst lam a r * scoreConst lam a s * mass lam^2

lemma sharp_sandwich {lam a : ℝ} (hl : 0<lam) (ha : a≠0) (b : ℝ) :
    ∃ L U : ℝ, 0<L ∧ 0<U ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
     L*e*factor a e ≤ totalLoss lam a b e ∧ totalLoss lam a b e ≤ U*(e⁻¹)^6*factor a e := by
  have hC (r s : Fin 4) : 0 ≤ scoreConst lam a r * scoreConst lam a s * mass lam^2 :=
    mul_nonneg (mul_nonneg (scoreConst_nonneg _ _ _) (scoreConst_nonneg _ _ _)) (sq_nonneg _)
  refine ⟨lowerConst lam a,globalC lam a,lowerConst_pos hl _,?_,?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hC i j)))
  have hD : 0 < spacing a/2 := by unfold spacing; positivity
  have ht : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi (0:ℝ)))).pow 2
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds,
    ht.eventually_lt_const hD] with e he he1 hsp
  constructor
  · apply (missing_lower hl ha he he1.le b hsp.le).trans
    apply (le_abs_self _).trans
    apply (Finset.single_le_sum (fun j _ => abs_nonneg (missingEntry lam a b e 0 j)) (Finset.mem_univ 0)).trans
    exact Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun s _ => abs_nonneg (missingEntry lam a b e r s))) (Finset.mem_univ 0)
  · unfold totalLoss globalC
    rw [mul_assoc]
    calc
      _ ≤ ∑ r : Fin 4, ∑ s : Fin 4, scoreConst lam a r*scoreConst lam a s*mass lam^2*((e⁻¹)^6*factor a e) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => missing_upper hl ha he he1.le b r s
      _ = (∑ r : Fin 4, ∑ s : Fin 4, scoreConst lam a r*scoreConst lam a s*mass lam^2)*((e⁻¹)^6*factor a e) := by
        simp only [Finset.sum_mul]
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right (by linarith); unfold factor;positivity

lemma log_sandwich_limit {g : ℝ→ℝ} {a L U : ℝ} (hL : 0<L) (hU : 0<U)
    (h : ∀ᶠ e in 𝓝[>] (0:ℝ), L*e*factor a e ≤ g e ∧ g e ≤ U*(e⁻¹)^6*factor a e) :
    Tendsto (fun e => e^2*Real.log (g e)) (𝓝[>] 0) (𝓝 (-((1/a)^2)/8)) := by
  have hl : Tendsto (fun e : ℝ => e^2*Real.log e) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_two,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<2)
  have he2 : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi (0:ℝ)))).pow 2
  have hlow : Tendsto (fun e : ℝ => e^2*Real.log L+e^2*Real.log e-((1/a)^2)/8) (𝓝[>] 0) (𝓝 (-((1/a)^2)/8)) := by
    simpa only [zero_mul,add_zero,mul_zero,sub_zero,zero_sub,neg_div] using ((he2.mul_const (Real.log L)).add hl).sub_const (((1/a)^2)/8)
  have hupp : Tendsto (fun e : ℝ => e^2*Real.log U-6*(e^2*Real.log e)-((1/a)^2)/8) (𝓝[>] 0) (𝓝 (-((1/a)^2)/8)) := by
    simpa only [zero_mul,add_zero,mul_zero,sub_zero,zero_sub,neg_div] using ((he2.mul_const (Real.log U)).sub (hl.const_mul 6)).sub_const (((1/a)^2)/8)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [h,self_mem_nhdsWithin] with e hh he
    have he0 : 0<e := he
    have hf : 0<factor a e := Real.exp_pos _
    have hv := mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos (mul_pos hL he0) hf) hh.1) (sq_nonneg e)
    rw [Real.log_mul (mul_pos hL he0).ne' hf.ne',Real.log_mul hL.ne' he0.ne',factor,Real.log_exp] at hv
    convert hv using 1
    field_simp
    ring
  · filter_upwards [h,self_mem_nhdsWithin] with e hh he
    have he0 : 0<e := he
    have hf : 0<factor a e := Real.exp_pos _
    have hv := mul_le_mul_of_nonneg_left (Real.log_le_log ((mul_pos (mul_pos hL he0) hf).trans_le hh.1) hh.2) (sq_nonneg e)
    rw [Real.log_mul (by positivity) hf.ne',Real.log_mul hU.ne' (by positivity),Real.log_pow,Real.log_inv,factor,Real.log_exp] at hv
    convert hv using 1
    field_simp
    ring

theorem totalLoss_rate {lam a : ℝ} (hl : 0<lam) (ha : a≠0) (b : ℝ) :
    Tendsto (fun e => e^2*Real.log (totalLoss lam a b e)) (𝓝[>] 0) (𝓝 (-((1/a)^2)/8)) := by
  obtain ⟨_,_,hL,hU,h⟩ := sharp_sandwich hl ha b
  exact log_sandwich_limit hL hU h

end FelixFisher
end

section
open OMA.S_mo_441823
open Real Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FelixFisher

def logKernel (l a b e : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  -l + (k:ℝ)*Real.log l - Real.log (k.factorial : ℝ) -
  Real.log (Real.sqrt (2*Real.pi)) - Real.log e - (x-(b+k/a))^2/(2*e^2)

theorem logJoint_eq_kernel {l a b e : ℝ} (hl : l ≠ 0) (he : e ≠ 0) (k : ℕ) (x : ℝ) :
    Real.log (joint l a b e k x) = logKernel l a b e k x := by
  have hpi : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hprior : prior l k ≠ 0 := by unfold prior; exact mul_ne_zero (Real.exp_ne_zero _) (div_ne_zero (pow_ne_zero _ hl) hf)
  have hg : gauss e (OMA.S_mo_441823.center a b k) x ≠ 0 := by unfold gauss; exact mul_ne_zero (inv_ne_zero (mul_ne_zero hpi he)) (Real.exp_ne_zero _)
  rw [joint,Real.log_mul hprior hg]
  unfold prior gauss
  rw [Real.log_mul (Real.exp_ne_zero _) (div_ne_zero (pow_ne_zero k hl) hf),
    Real.log_div (pow_ne_zero k hl) hf,Real.log_pow,Real.log_exp,
    Real.log_mul (inv_ne_zero (mul_ne_zero hpi he)) (Real.exp_ne_zero _),
    Real.log_inv,Real.log_mul hpi he,Real.log_exp]
  unfold OMA.S_mo_441823.center logKernel
  ring

private lemma slopeAt (z h : ℝ) : HasDerivAt (fun t : ℝ => z+t*h) h 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const h).const_add z

/-- Directional derivative of the actual joint log likelihood, with all four
parameters free. No identifiability assumption is needed beyond a≠0. -/
theorem hasDerivAt_completeScore {l a b e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (k : ℕ) (x : ℝ) (L A B E : ℝ) :
    HasDerivAt
      (fun t => Real.log (joint (l+t*L) (a+t*A) (b+t*B) (e+t*E) k x))
      (L*score l a b e k x 0+A*score l a b e k x 1+
        B*score l a b e k x 2+E*score l a b e k x 3) 0 := by
  have dl := slopeAt l L
  have da := slopeAt a A
  have db := slopeAt b B
  have de := slopeAt e E
  have H₁ : l+0*L ≠ 0 := by simpa using hl.ne'
  have H₂ : a+0*A ≠ 0 := by simpa using ha
  have H₃ : e+0*E ≠ 0 := by simpa using he.ne'
  have dcenter := db.add ((hasDerivAt_const (0:ℝ) (k:ℝ)).div da H₂)
  have dr := dcenter.const_sub x
  have hden : (2:ℝ)*((fun t : ℝ => e+t*E)^2) 0 ≠ 0 := by
    change 2*(e+0*E)^2 ≠ 0
    simp [he.ne']
  have dquad := (dr.pow 2).div ((de.pow 2).const_mul 2) hden
  have dprior := (dl.neg.add ((dl.log H₁).const_mul (k:ℝ))).sub_const (Real.log (k.factorial:ℝ))
  have dnorm := (dprior.sub_const (Real.log (Real.sqrt (2*Real.pi)))).sub (de.log H₃)
  have dk := dnorm.sub dquad
  have hK : HasDerivAt (fun t => logKernel (l+t*L) (a+t*A) (b+t*B) (e+t*E) k x)
      (L*score l a b e k x 0+A*score l a b e k x 1+B*score l a b e k x 2+E*score l a b e k x 3) 0 := by
    convert! dk using 1
    all_goals first | rfl | (simp [score,OMA.S_mo_441823.center,Pi.add_apply,Pi.div_apply,Pi.pow_apply]; field_simp [ha,hl.ne',he.ne']; ring)
  apply hK.congr_of_eventuallyEq
  have hLl := dl.continuousAt.eventually_ne H₁
  have hEe := de.continuousAt.eventually_ne H₃
  filter_upwards [hLl,hEe] with t ht hs
  exact logJoint_eq_kernel ht hs k x

end FelixFisher
end

section
open OMA.S_mo_441823
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace FelixFisher

def dirScore (l a b e : ℝ) (k : ℕ) (x L A B E : ℝ) : ℝ :=
    L*score l a b e k x 0+A*score l a b e k x 1+B*score l a b e k x 2+E*score l a b e k x 3

private def c0 (_a b e x L B E : ℝ) :=
   -L+B*(x-b)/e^2+E*((x-b)^2/e^3-1/e)
private def c1 (l a b e x L A B E : ℝ) :=
   L/l-A*(x-b)/(a^2*e^2)-B/(a*e^2)-2*E*(x-b)/(a*e^3)
private def c2 (a e A E : ℝ) := A/(a^3*e^2)+E/(a^2*e^3)

private lemma expandDir {l a b e : ℝ} (hl : l ≠ 0) (ha : a ≠ 0) (he : e ≠ 0)
    (k : ℕ) (x L A B E : ℝ) :
    dirScore l a b e k x L A B E = c0 a b e x L B E +
       c1 l a b e x L A B E * k + c2 a e A E * (k:ℝ)^2 := by
  simp [dirScore,score,OMA.S_mo_441823.center,c0,c1,c2]
  field_simp [hl,ha,he]
  ring

private lemma coeffBound (c d h : ℝ) (k : ℕ) :
    |c+d*k+h*(k:ℝ)^2| ≤ (|c|+|d|+|h|)*(1+(k:ℝ))^2 := by
  have hk : (0:ℝ) ≤ k := by positivity
  calc
    _ ≤ (|c|+|d| *(k:ℝ))+|h| *(k:ℝ)^2 := by
      calc
        _ ≤ |c+d*k|+|h*(k:ℝ)^2| := abs_add_le _ _
        _ ≤ (|c|+|d*k|)+|h*(k:ℝ)^2| := by gcongr;exact abs_add_le _ _
        _ = _ := by simp [abs_mul,abs_of_nonneg hk]
    _ ≤ _ := by
      have h1 : 1 ≤ (1+(k:ℝ))^2 := by nlinarith [sq_nonneg (k:ℝ)]
      have h2 : (k:ℝ) ≤ (1+(k:ℝ))^2 := by nlinarith [sq_nonneg (k:ℝ)]
      have h3 : (k:ℝ)^2 ≤ (1+(k:ℝ))^2 := by nlinarith
      rw [add_mul,add_mul]
      exact add_le_add (add_le_add (le_mul_of_one_le_right (abs_nonneg _) h1)
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))) (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))

private lemma powMajor (k : ℕ) : (1+(k:ℝ))^2 ≤ (4:ℝ)^k := by
  have hk : 1+(k:ℝ) ≤ 2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      have : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      linarith
  calc
    _ ≤ (2^k:ℝ)^2 := by gcongr
    _ = (4:ℝ)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

private lemma lineScoreBound {l a b e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (x L A B E : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ k : ℕ,
      |dirScore (l+t*L) (a+t*A) (b+t*B) (e+t*E) k x L A B E| ≤ K * 4^k := by
  let C := fun t : ℝ => |c0 (a+t*A) (b+t*B) (e+t*E) x L B E|+
    |c1 (l+t*L) (a+t*A) (b+t*B) (e+t*E) x L A B E|+|c2 (a+t*A) (e+t*E) A E|
  have Hl : l+0*L ≠ 0 := by simpa using hl.ne'
  have Ha : a+0*A ≠ 0 := by simpa using ha
  have He : e+0*E ≠ 0 := by simpa using he.ne'
  have hC : ContinuousAt C 0 := by
    dsimp [C,c0,c1,c2]
    fun_prop (disch := simp [ha,he.ne'])
  have hpos : 0 ≤ C 0 := by dsimp [C]; positivity
  refine ⟨C 0+1, by linarith, ?_⟩
  have hcap := hC.tendsto.eventually_lt_const (show C 0 < C 0+1 by linarith)
  have hn (z h : ℝ) (hz : z+0*h ≠ 0) : ∀ᶠ t : ℝ in 𝓝 0, z+t*h ≠ 0 :=
    (show ContinuousAt (fun t : ℝ => z+t*h) 0 by fun_prop).eventually_ne hz
  filter_upwards [hcap,hn l L Hl,hn a A Ha,hn e E He] with t ht htL htA htE k
  rw [expandDir htL htA htE]
  exact (coeffBound _ _ _ _).trans (mul_le_mul ht.le (powMajor k) (sq_nonneg _) (by linarith))

private lemma lineJointBound {l a b e : ℝ} (hl : 0<l) (he : 0<e) (x L A B E : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ t : ℝ in 𝓝 0, ∀ k : ℕ,
      |joint (l+t*L) (a+t*A) (b+t*B) (e+t*E) k x| ≤ C * ((2*l)^k / k.factorial) := by
  let C := (Real.sqrt (2*Real.pi)*(e/2))⁻¹
  have hc : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hc.le,?_⟩
  have hlt : ContinuousAt (fun t : ℝ => l+t*L) 0 := by fun_prop
  have het : ContinuousAt (fun t : ℝ => e+t*E) 0 := by fun_prop
  filter_upwards [hlt.tendsto.eventually_const_lt (show 0 < l+0*L by simpa using hl),
    hlt.tendsto.eventually_lt_const (show l+0*L < 2*l by linarith),
    het.tendsto.eventually_const_lt (show e/2 < e+0*E by linarith)] with t ht h2 h3 k
  have htE : 0 < e+t*E := by linarith
  rw [abs_of_pos (joint_pos ht htE _ _ _ _),joint]
  have hp : prior (l+t*L) k ≤ (2*l)^k/k.factorial := by
    unfold prior
    calc
      _ ≤ 1*((l+t*L)^k/k.factorial) := by
        exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)) (by positivity)
      _ ≤ _ := by rw [one_mul]; gcongr
  have hg : gauss (e+t*E) (OMA.S_mo_441823.center (a+t*A) (b+t*B) k) x ≤ C := by
    apply (gauss_bound htE _ _).trans
    dsimp [C]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h3.le (Real.sqrt_nonneg _))
  exact (mul_le_mul hp hg (gauss_pos htE _ _).le (by positivity)).trans_eq (mul_comm _ _)

theorem lineJointDerivAt {l a b e : ℝ} (x L A B E t : ℝ) (k : ℕ)
    (hl : 0<l+t*L) (ha : a+t*A ≠ 0) (he : 0<e+t*E) :
    HasDerivAt (fun s => joint (l+s*L) (a+s*A) (b+s*B) (e+s*E) k x)
      (joint (l+t*L) (a+t*A) (b+t*B) (e+t*E) k x *
       dirScore (l+t*L) (a+t*A) (b+t*B) (e+t*E) k x L A B E) t := by
  have d0 := hasDerivAt_completeScore (b:=b+t*B) hl ha he k x L A B E
  let f := fun z : ℝ => log (joint (l+t*L+z*L) (a+t*A+z*A) (b+t*B+z*B) (e+t*E+z*E) k x)
  have dz : HasDerivAt f (dirScore (l+t*L) (a+t*A) (b+t*B) (e+t*E) k x L A B E) (t-t) := by
    simpa [f,dirScore] using d0
  have dlog : HasDerivAt (fun z => log (joint (l+z*L) (a+z*A) (b+z*B) (e+z*E) k x))
      (dirScore (l+t*L) (a+t*A) (b+t*B) (e+t*E) k x L A B E) t := by
    apply (dz.comp_sub_const t t).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro z
    dsimp only [f]
    have move (v w:ℝ) : v+t*w+(z-t)*w = v+z*w := by ring
    rw [move,move,move,move]
  have d := dlog.exp
  rw [Real.exp_log (joint_pos hl he _ _ _ _)] at d
  apply d.congr_of_eventuallyEq
  have hL : ContinuousAt (fun s : ℝ => l+s*L) t := by fun_prop
  have hE : ContinuousAt (fun s : ℝ => e+s*E) t := by fun_prop
  filter_upwards [hL.tendsto.eventually_const_lt hl,hE.tendsto.eventually_const_lt he] with z h₁ h₂
  exact (Real.exp_log (joint_pos h₁ h₂ _ _ _ _)).symm

theorem hasDerivAt_marginal {l a b e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (x L A B E : ℝ) :
    HasDerivAt (fun t => marginal (l+t*L) (a+t*A) (b+t*B) (e+t*E) x)
      (∑' k, joint l a b e k x * dirScore l a b e k x L A B E) 0 := by
  obtain ⟨C,hC,hJ⟩ := lineJointBound (a:=a) (b:=b) hl he x L A B E
  obtain ⟨K,hK,hS⟩ := lineScoreBound (b:=b) hl ha he x L A B E
  have hL : ContinuousAt (fun s : ℝ => l+s*L) 0 := by fun_prop
  have hA : ContinuousAt (fun s : ℝ => a+s*A) 0 := by fun_prop
  have hE : ContinuousAt (fun s : ℝ => e+s*E) 0 := by fun_prop
  let f := fun k (s:ℝ) => joint (l+s*L) (a+s*A) (b+s*B) (e+s*E) k x
  let g := fun k (s:ℝ) => f k s * dirScore (l+s*L) (a+s*A) (b+s*B) (e+s*E) k x L A B E
  let u := fun k : ℕ => (C*K)*((8*l)^k/k.factorial)
  have hU : Summable u := (Real.summable_pow_div_factorial (8*l)).mul_left (C*K)
  have H : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k, HasDerivAt (f k) (g k t) t ∧ ‖g k t‖ ≤ u k := by
    filter_upwards [hJ,hS,hL.tendsto.eventually_const_lt (show 0<l+0*L by simpa using hl),
      hA.eventually_ne (show a+0*A ≠ 0 by simpa using ha),
      hE.tendsto.eventually_const_lt (show 0<e+0*E by simpa using he)] with t hj hs htL htA htE k
    refine ⟨lineJointDerivAt x L A B E t k htL htA htE,?_⟩
    change ‖_ * _‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ (C*((2*l)^k/(k.factorial:ℝ)))*(K*4^k) :=
        mul_le_mul (hj k) (hs k) (abs_nonneg _) (by positivity)
      _ = u k := by simp only [u,show 8*l=(2*l)*4 by ring,mul_pow];ring
  obtain ⟨lo,hi,h0,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp H
  have hc := hasDerivAt_tsum_of_isPreconnected (g:=f) (g':=g) hU isOpen_Ioo isPreconnected_Ioo
    (fun k t ht => (hsub ht k).1) (fun k t ht => (hsub ht k).2) h0
    (by simpa [f] using joint_sum hl he a b x) h0
  simpa [f,g,marginal] using hc

theorem hasDerivAt_observedScore {l a b e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (x L A B E : ℝ) :
    HasDerivAt (fun t => Real.log (marginal (l+t*L) (a+t*A) (b+t*B) (e+t*E) x))
      ((∑' k, joint l a b e k x * dirScore l a b e k x L A B E) / marginal l a b e x) 0 := by
  have pos : 0 < marginal l a b e x :=
    (joint_sum hl he a b x).tsum_pos (fun k => (joint_pos hl he a b k x).le)
      0 (joint_pos hl he a b 0 x)
  simpa using (hasDerivAt_marginal hl ha he x L A B E).log (by simpa using pos.ne')



lemma dirScore_coord (l a b e : ℝ) (k : ℕ) (x : ℝ) (r : Fin 4) :
    dirScore l a b e k x (coord r 0) (coord r 1) (coord r 2) (coord r 3) =
      score l a b e k x r := by fin_cases r <;> simp [dirScore,coord]

lemma score_bound_at {l a b e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (x : ℝ) (r : Fin 4) : ∃ K : ℝ, 0≤K ∧ ∀ k : ℕ, |score l a b e k x r| ≤ K*4^k := by
  obtain ⟨K,hK,h⟩ := lineScoreBound (b:=b) hl ha he x (coord r 0) (coord r 1) (coord r 2) (coord r 3)
  exact ⟨K,hK,by simpa only [zero_mul,add_zero,dirScore_coord] using h.self_of_nhds⟩

lemma joint_bound_at {l a b e : ℝ} (hl : 0<l) (he : 0<e) (x : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, |joint l a b e k x| ≤ C*((2*l)^k/k.factorial) := by
  obtain ⟨C,hC,h⟩ := lineJointBound (a:=a) (b:=b) hl he x 0 0 0 0
  exact ⟨C,hC,by simpa using h.self_of_nhds⟩
end FelixFisher
end

section
open OMA.S_mo_441823
noncomputable section
namespace FelixFisher

/-- Weighted conditional covariance, expressed through the raw score moments.
Valid for countably many components. The weights need not sum to one. -/
theorem pairScoreCov (w u v : ℕ → ℝ) (hw : Summable w)
    (hu : Summable (fun i => w i * u i)) (hv : Summable (fun i => w i * v i))
    (huv : Summable (fun i => w i * (u i * v i))) (hW : (∑' i, w i) ≠ 0) :
    (1/2 : ℝ) * (∑' i, ∑' j, (w i * w j / (∑' k, w k)) *
      ((u i - u j) * (v i - v j))) =
    (∑' i, w i * (u i * v i)) -
      ((∑' i, w i * u i) * (∑' i, w i * v i)) / (∑' i, w i) := by
  let W := ∑' i, w i
  let U := ∑' i, w i * u i
  let V := ∑' i, w i * v i
  let T := ∑' i, w i * (u i * v i)
  have first (i : ℕ) :
      (∑' j, (w i * w j / W) * ((u i-u j)*(v i-v j))) =
        (w i*(u i*v i))*W/W - (w i*u i)*V/W - (w i*v i)*U/W + w i*T/W := by
    have hs := ((((hw.hasSum.mul_left (u i*v i)).sub (hv.hasSum.mul_left (u i))).sub
      (hu.hasSum.mul_left (v i))).add huv.hasSum).mul_left (w i/W)
    have hh : HasSum (fun j => (w i*w j/W)*((u i-u j)*(v i-v j)))
        (w i/W*((u i*v i)*W - u i*V - v i*U + T)) := by
      apply hs.congr_fun
      intro j
      ring
    rw [hh.tsum_eq]
    ring
  change 1/2*(∑' i, ∑' j, (w i*w j/W)*((u i-u j)*(v i-v j))) = T-U*V/W
  simp_rw [first]
  have hout := ((((huv.hasSum.mul_right (W/W)).sub (hu.hasSum.mul_right (V/W))).sub
    (hv.hasSum.mul_right (U/W))).add (hw.hasSum.mul_right (T/W)))
  have hh : HasSum (fun i => w i*(u i*v i)*W/W - (w i*u i)*V/W - (w i*v i)*U/W + w i*T/W)
      (T*(W/W)-U*(V/W)-V*(U/W)+W*(T/W)) := by
    apply hout.congr_fun
    intro i
    ring
  rw [hh.tsum_eq]
  change W ≠ 0 at hW
  field_simp
  all_goals ring

end FelixFisher
end

section
open OMA.S_mo_441823
open MeasureTheory Real ENNReal
open scoped ENNReal
noncomputable section
namespace FelixFisher

lemma integrable_series_norm {ι : Type*} [Countable ι] {F : ι → ℝ → ℝ}
    (hm : ∀ i, Measurable (F i)) (hi : ∀ i, Integrable (F i))
    (hs : Summable fun i => ∫ x, ‖F i x‖) :
    Integrable (fun x => ∑' i, F i x) := by
  refine ⟨(Measurable.tsum hm).aestronglyMeasurable,?_⟩
  change (∫⁻ x, ‖∑' i, F i x‖ₑ) < ⊤
  apply lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm)
  rw [lintegral_tsum (fun i => (hm i).enorm.aemeasurable)]
  have hi' (i : ι) : ∫⁻ x, ‖F i x‖ₑ = ‖∫ x, ‖F i x‖‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hi i).norm, coe_nnreal_eq, coe_nnnorm]
    have hn : 0 ≤ ∫ x : ℝ, |F i x| := integral_nonneg (fun x => abs_nonneg (F i x))
    simp only [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hn]
  simp_rw [hi']
  exact lt_top_iff_ne_top.2 (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs))

end FelixFisher
end

section
open OMA.S_mo_441823
open MeasureTheory Real
open scoped Topology
noncomputable section
namespace FelixFisher

def jointPartial (l a b e : ℝ) (k : ℕ) (x : ℝ) (r : Fin 4) : ℝ :=
  deriv (fun t => log (joint (l+t*coord r 0) (a+t*coord r 1) (b+t*coord r 2) (e+t*coord r 3) k x)) 0

lemma observedScore_eq {l a e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (b x : ℝ) (r : Fin 4) :
    obsPartial l a b e x r = (∑' k, joint l a b e k x * score l a b e k x r) /
      marginal l a b e x := by
  simpa only [obsPartial,dirScore_coord] using
    (hasDerivAt_observedScore (b:=b) hl ha he x (coord r 0) (coord r 1) (coord r 2) (coord r 3)).deriv

lemma jointScore_eq {l a e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (b : ℝ) (k : ℕ) (x : ℝ) (r : Fin 4) :
    jointPartial l a b e k x r = score l a b e k x r := by
  rw [← dirScore_coord]
  exact (hasDerivAt_completeScore (b:=b) hl ha he k x (coord r 0) (coord r 1) (coord r 2) (coord r 3)).deriv

private lemma sum_weight_score {l a e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (b x : ℝ) (r : Fin 4) :
    Summable (fun k => joint l a b e k x * score l a b e k x r) := by
  obtain ⟨C,hC,hJ⟩ := joint_bound_at (a:=a) (b:=b) hl he x
  obtain ⟨K,hK,hS⟩ := score_bound_at (b:=b) hl ha he x r
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (8*l)).mul_left (C*K))
  intro k
  rw [Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ (C*((2*l)^k/(k.factorial:ℝ)))*(K*4^k) :=
      mul_le_mul (hJ k) (hS k) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [show 8*l=(2*l)*4 by ring,mul_pow];ring

private lemma sum_weight_cross {l a e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (b x : ℝ) (r s : Fin 4) :
    Summable (fun k => joint l a b e k x * (score l a b e k x r * score l a b e k x s)) := by
  obtain ⟨C,hC,hJ⟩ := joint_bound_at (a:=a) (b:=b) hl he x
  obtain ⟨K,hK,hS⟩ := score_bound_at (b:=b) hl ha he x r
  obtain ⟨L,hL,hT⟩ := score_bound_at (b:=b) hl ha he x s
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (32*l)).mul_left (C*(K*L)))
  intro k
  simp only [Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ (C*((2*l)^k/(k.factorial:ℝ)))*((K*4^k)*(L*4^k)) := by
      exact mul_le_mul (hJ k) (mul_le_mul (hS k) (hT k) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by simp only [show 32*l=(2*l)*(4*4) by ring,mul_pow];ring

lemma rawFisherGap {l a e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (b x : ℝ) (r s : Fin 4) :
    (1/2:ℝ)*(∑' i, ∑' j, integrand l a b e i j r s x) =
    (∑' k, joint l a b e k x * (score l a b e k x r * score l a b e k x s)) -
      marginal l a b e x * (obsPartial l a b e x r * obsPartial l a b e x s) := by
  have hP : 0 < marginal l a b e x :=
    (joint_sum hl he a b x).tsum_pos (fun k => (joint_pos hl he a b k x).le) 0 (joint_pos hl he a b 0 x)
  have h := pairScoreCov (fun k => joint l a b e k x) (fun k => score l a b e k x r)
    (fun k => score l a b e k x s) (joint_sum hl he a b x) (sum_weight_score hl ha he b x r)
    (sum_weight_score hl ha he b x s) (sum_weight_cross hl ha he b x r s) hP.ne'
  change (1/2:ℝ)*(∑' i, ∑' j, integrand l a b e i j r s x) =
    (∑' k, joint l a b e k x * (score l a b e k x r * score l a b e k x s)) -
    ((∑' k, joint l a b e k x * score l a b e k x r) *
      (∑' k, joint l a b e k x * score l a b e k x s))/marginal l a b e x at h
  rw [observedScore_eq hl ha he,observedScore_eq hl ha he]
  rw [h]
  field_simp [hP.ne']

def fullFisher (l a b e : ℝ) (r s : Fin 4) : ℝ :=
  ∫ x, ∑' k, joint l a b e k x * (jointPartial l a b e k x r * jointPartial l a b e k x s)



theorem actualFisherGap_of_integrable {l a e : ℝ} (hl : 0<l) (ha : a≠0) (he : 0<e)
    (he1 : e≤1) (b : ℝ) (r s : Fin 4)
    (hc : Integrable (fun x => ∑' k, joint l a b e k x * (score l a b e k x r * score l a b e k x s))) :
    fullFisher l a b e r s - obsFisher l a b e r s = missingEntry l a b e r s := by
  let F := fun (p : ℕ×ℕ) (x:ℝ) => integrand l a b e p.1 p.2 r s x
  have hF : Integrable (fun x => ∑' p : ℕ×ℕ, F p x) :=
    integrable_series_norm (fun p => measurable_pair _ _ _ _ _ _ _ _)
      (fun p => (absolute_pair hl ha he he1 b p.1 p.2 r s).1) (absolute_sum hl ha he he1 b r s)
  have heq (x : ℝ) : (∑' p : ℕ×ℕ, F p x) = ∑' i, ∑' j, integrand l a b e i j r s x :=
    (pointwise_summable hl ha he he1 b x r s).tsum_prod
  simp_rw [heq] at hF
  let H := fun x => ∑' k, joint l a b e k x * (score l a b e k x r * score l a b e k x s)
  let G := fun x => (1/2:ℝ)*(∑' i, ∑' j, integrand l a b e i j r s x)
  have hG : Integrable G := hF.const_mul _
  have obs (x : ℝ) : marginal l a b e x * (obsPartial l a b e x r * obsPartial l a b e x s) =
      H x - G x := by
    have h := rawFisherGap hl ha he b x r s
    change G x = H x - _ at h
    linarith
  unfold fullFisher obsFisher
  simp_rw [jointScore_eq hl ha he,obs]
  rw [integral_sub hc hG]
  change (∫ x, H x) - ((∫ x, H x) - ∫ x, G x) = _
  calc
    _ = ∫ x, G x := by ring
    _ = _ := by rw [missingEntry_eq_integral hl ha he he1]; exact integral_const_mul _ _

end FelixFisher
end

open Filter MeasureTheory OMA.S_mo_441823 FelixFisher
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_441823.main := by
  intro l a b hl ha
  have hgap {e : ℝ} (he : 0<e) (he1 : e≤1) (r s : Fin 4) :
      fullMatrix l a e r s - obsFisher l a b e r s = missingEntry l a b e r s := by
    have hF : fullFisher l a b e r s = fullMatrix l a e r s := by
      unfold fullFisher
      simp_rw [jointScore_eq hl ha he]
      exact completeScoreMoment_eq hl ha he b r s
    rw [← hF]
    exact actualFisherGap_of_integrable hl ha he he1 b r s (completeScoreMoment_integrable hl ha he b r s)
  have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e ∧ e≤1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e he he1
    exact ⟨he,he1.le⟩
  constructor
  · intro r s
    apply (missing_tendsto hl ha b r s).congr'
    filter_upwards [hsmall] with e he using (hgap he.1 he.2 r s).symm
  · apply (totalLoss_rate hl ha b).congr'
    filter_upwards [hsmall] with e he
    simp_rw [hgap he.1 he.2]
    rfl
