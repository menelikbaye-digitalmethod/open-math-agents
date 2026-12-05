-- Port: openai/math lean/OAI/Dynamics/ThreeTorus BlockMoments, PredictionModels and the block transfer of ColorBlocks (Apache-2.0)
import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OAI

/-! Finite-color moment laws, binomial estimates, and phase expansion. -/

section
noncomputable section
open scoped BigOperators
namespace ThreeTorus

lemma binomial_quadratic_remainder (n : ℕ) (y : ℝ) :
    |(1+y)^n-1-(n:ℝ)*y| ≤ (n:ℝ)^2/2*y^2*(1+|y|)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : 0 ≤ |y| := abs_nonneg y
    have hp : 1 ≤ (1+|y|)^(n+1) := one_le_pow₀ (by linarith)
    have hid : (1+y)^(n+1)-1-((n+1:ℕ):ℝ)*y =
        (1+y)*((1+y)^n-1-(n:ℝ)*y)+(n:ℝ)*y^2 := by
      rw [pow_succ]
      push_cast
      ring
    rw [hid]
    calc
      _ ≤ |(1+y)*((1+y)^n-1-(n:ℝ)*y)|+|(n:ℝ)*y^2| := abs_add_le _ _
      _ = |1+y| *|(1+y)^n-1-(n:ℝ)*y|+(n:ℝ)*y^2 := by
        rw [abs_mul, show |(n:ℝ)*y^2| = (n:ℝ)*y^2 from
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
      _ ≤ (1+|y|)*((n:ℝ)^2/2*y^2*(1+|y|)^n)+(n:ℝ)*y^2 := by
        gcongr
        simpa only [abs_one] using abs_add_le (1:ℝ) y
      _ = (n:ℝ)^2/2*y^2*(1+|y|)^(n+1)+(n:ℝ)*y^2 := by rw [pow_succ]; ring
      _ ≤ ((n+1:ℕ):ℝ)^2/2*y^2*(1+|y|)^(n+1) := by
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg hn (sq_nonneg y))
        have hz : 0 ≤ y^2*(1+|y|)^(n+1) := by positivity
        push_cast
        nlinarith

lemma binomial_exponential_remainder (n : ℕ) (y : ℝ) :
    |(1+y)^n-1-(n:ℝ)*y| ≤ ((n:ℝ)*|y|)^2/2*Real.exp ((n:ℝ)*|y|) := by
  have he : (1+|y|)^n ≤ Real.exp ((n:ℝ)*|y|) := by
    calc
      _ ≤ (Real.exp |y|)^n := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.add_one_le_exp |y|]
      _ = _ := by rw [← Real.exp_nat_mul]
  calc
    _ ≤ (n:ℝ)^2/2*y^2*(1+|y|)^n := binomial_quadratic_remainder n y
    _ ≤ (n:ℝ)^2/2*y^2*Real.exp ((n:ℝ)*|y|) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [mul_pow,sq_abs]; ring

end ThreeTorus
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ComplexConjugate
namespace ThreeTorus

abbrev phaseHaar : Measure UnitAddCircle := AddCircle.haarAddCircle
abbrev phaseProduct (n : ℕ) : Measure (Fin n → UnitAddCircle) :=
  Measure.pi (fun _ => phaseHaar)

private lemma integrable_circle {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    Integrable f phaseHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def blockFactor (ell : ℝ) (a : ℂ) (z : UnitAddCircle) : ℝ :=
  1+2*ell*(a*conj (fourier 1 z)).re

def blockFactorC (ell : ℝ) (a : ℂ) (z : UnitAddCircle) : ℂ :=
  1+(ell:ℂ)*a*fourier (-1) z+(ell:ℂ)*conj a*fourier 1 z

lemma blockFactor_cast (ell : ℝ) (a : ℂ) (z : UnitAddCircle) :
    (blockFactor ell a z : ℂ) = blockFactorC ell a z := by
  rw [blockFactorC, fourier_neg]
  apply Complex.ext <;> simp [blockFactor, mul_re, mul_im] <;> ring

lemma continuous_blockFactor (ell : ℝ) (a : ℂ) : Continuous (blockFactor ell a) := by
  unfold blockFactor
  fun_prop

lemma continuous_blockFactorC (ell : ℝ) (a : ℂ) : Continuous (blockFactorC ell a) := by
  unfold blockFactorC
  fun_prop

lemma blockFactor_bounds {ell : ℝ} (hell : 0 ≤ ell) (a : ℂ) (z : UnitAddCircle) :
    1-2*ell*‖a‖ ≤ blockFactor ell a z ∧ blockFactor ell a z ≤ 1+2*ell*‖a‖ := by
  have hz : ‖fourier 1 z‖ = 1 := Circle.norm_coe _
  have he : |(a*conj (fourier 1 z)).re| ≤ ‖a‖ := by
    simpa only [norm_mul, norm_conj, hz, mul_one] using abs_re_le_norm (a*conj (fourier 1 z))
  obtain ⟨hl,hr⟩ := abs_le.mp he
  change 1-2*ell*‖a‖ ≤ 1+2*ell*(a*conj (fourier 1 z)).re ∧ 1+2*ell*(a*conj (fourier 1 z)).re ≤ 1+2*ell*‖a‖
  constructor <;> nlinarith

lemma integral_phase_character (k : ℤ) :
    (∫ z : UnitAddCircle, fourier k z ∂phaseHaar) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    exact integral_eq_zero_of_add_right_eq_neg (μ := phaseHaar)
      (fourier_add_half_inv_index hk (by norm_num))

lemma integral_character_blockFactorC (ell : ℝ) (a : ℂ) (k : ℤ) :
    (∫ z : UnitAddCircle, fourier k z * blockFactorC ell a z ∂phaseHaar) =
      (if k = 0 then 1 else 0)+(ell:ℂ)*a*(if k = 1 then 1 else 0)+
        (ell:ℂ)*conj a*(if k = -1 then 1 else 0) := by
  have he (z : UnitAddCircle) : fourier k z*blockFactorC ell a z =
      fourier k z+(ell:ℂ)*a*fourier (k-1) z+(ell:ℂ)*conj a*fourier (k+1) z := by
    rw [show k-1 = k+(-1) by omega, fourier_add, fourier_add]
    dsimp [blockFactorC]
    ring
  simp_rw [he]
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul]
  · simp only [integral_phase_character, sub_eq_zero, add_eq_zero_iff_eq_neg]
  all_goals
    apply integrable_circle
    fun_prop

lemma integral_blockFactorC (ell : ℝ) (a : ℂ) :
    (∫ z, blockFactorC ell a z ∂phaseHaar) = 1 := by
  simpa using integral_character_blockFactorC ell a 0

lemma integral_blockFactor (ell : ℝ) (a : ℂ) :
    (∫ z, blockFactor ell a z ∂phaseHaar) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [blockFactor_cast]
  exact integral_blockFactorC ell a

lemma integral_blockFactorC_mul (ell : ℝ) (a b : ℂ) :
    (∫ z, blockFactorC ell a z * blockFactorC ell b z ∂phaseHaar) =
      1+(ell:ℂ)^2*(a*conj b+conj a*b) := by
  have he (z : UnitAddCircle) : blockFactorC ell a z*blockFactorC ell b z =
      blockFactorC ell b z + ((ell:ℂ)*a)*(fourier (-1) z*blockFactorC ell b z) +
        ((ell:ℂ)*conj a)*(fourier 1 z*blockFactorC ell b z) := by
    dsimp [blockFactorC]; ring
  simp_rw [he]
  rw [integral_add,integral_add,integral_const_mul,integral_const_mul]
  · rw [integral_blockFactorC,integral_character_blockFactorC,integral_character_blockFactorC]
    norm_num
    ring
  all_goals
    apply integrable_circle
    unfold blockFactorC
    fun_prop

lemma integral_blockFactor_mul (ell : ℝ) (a b : ℂ) :
    (∫ z, blockFactor ell a z * blockFactor ell b z ∂phaseHaar) =
      1+2*ell^2*(a*conj b).re := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul, blockFactor_cast]
  rw [integral_blockFactorC_mul]
  apply Complex.ext <;> simp [mul_re,mul_im] <;> ring

def blockProduct (n : ℕ) (ell : ℝ) (a : ℂ) (z : Fin n → UnitAddCircle) : ℝ :=
  ∏ i, blockFactor ell a (z i)

lemma integral_blockProduct (n : ℕ) (ell : ℝ) (a : ℂ) :
    (∫ z, blockProduct n ell a z ∂phaseProduct n) = 1 := by
  unfold blockProduct
  rw [integral_fintype_prod_eq_pow]
  simp only [integral_blockFactor,one_pow]

lemma integral_blockProduct_mul (n : ℕ) (ell : ℝ) (a b : ℂ) :
    (∫ z, blockProduct n ell a z*blockProduct n ell b z ∂phaseProduct n) =
      (1+2*ell^2*(a*conj b).re)^n := by
  unfold blockProduct
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_pow (fun z => blockFactor ell a z*blockFactor ell b z),
    integral_blockFactor_mul,Fintype.card_fin]

lemma blockProduct_nonneg (n : ℕ) {ell : ℝ} (hell : 0 ≤ ell) (a : ℂ)
    (ha : 2*ell*‖a‖ ≤ 1) (z : Fin n → UnitAddCircle) : 0 ≤ blockProduct n ell a z := by
  apply Finset.prod_nonneg
  intro i _
  linarith [(blockFactor_bounds hell a (z i)).1]

lemma square_root_polynomial_bound {x : ℝ} (hx : 0 ≤ x) :
    1+(x-1)/2-(x-1)^2 ≤ Real.sqrt x := by
  have hs := Real.sq_sqrt hx
  have hp : 0 ≤ (Real.sqrt x-1)^2*((Real.sqrt x)^2+2*Real.sqrt x+1/2) := by positivity
  nlinarith [Real.sqrt_nonneg x]

lemma continuous_blockProduct (n : ℕ) (ell : ℝ) (a : ℂ) :
    Continuous (blockProduct n ell a) := by
  unfold blockProduct blockFactor
  fun_prop

private lemma integrable_phaseProduct {n : ℕ} {f : (Fin n → UnitAddCircle) → ℝ}
    (hf : Continuous f) : Integrable f (phaseProduct n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def blockMixture {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) (n : ℕ) (ell : ℝ)
    (z : Fin n → UnitAddCircle) : ℝ := ∑ r, t r * blockProduct n ell (a r) z

lemma continuous_blockMixture {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) (n : ℕ) (ell : ℝ) :
    Continuous (blockMixture t a n ell) := by
  unfold blockMixture
  apply continuous_finsetSum
  intro r _
  exact continuous_const.mul (continuous_blockProduct n ell (a r))

lemma integral_blockMixture {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) (n : ℕ) (ell : ℝ) :
    (∫ z, blockMixture t a n ell z ∂phaseProduct n) = ∑ r, t r := by
  unfold blockMixture
  rw [integral_finsetSum]
  · simp only [integral_const_mul,integral_blockProduct,mul_one]
  · intro r _
    exact (integrable_phaseProduct (continuous_blockProduct n ell (a r))).const_mul (t r)

lemma integral_blockMixture_sq {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) (n : ℕ) (ell : ℝ) :
    (∫ z, (blockMixture t a n ell z)^2 ∂phaseProduct n) =
      ∑ r, ∑ s, t r*t s*(1+2*ell^2*(a r*conj (a s)).re)^n := by
  have he (z : Fin n → UnitAddCircle) : (blockMixture t a n ell z)^2 =
      ∑ r, ∑ s, (t r*t s)*(blockProduct n ell (a r) z*blockProduct n ell (a s) z) := by
    simp only [blockMixture,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro r _
    rw [integral_finsetSum]
    · simp only [integral_const_mul,integral_blockProduct_mul]
    · intro s _
      apply integrable_phaseProduct
      exact continuous_const.mul ((continuous_blockProduct n ell (a r)).mul (continuous_blockProduct n ell (a s)))
  · intro r _
    apply integrable_phaseProduct
    apply continuous_finsetSum
    intro s _
    exact continuous_const.mul ((continuous_blockProduct n ell (a r)).mul (continuous_blockProduct n ell (a s)))

lemma integral_blockMixture_variance {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ)
    (n : ℕ) (ell : ℝ) (ht : ∑ r, t r = 1) :
    (∫ z, (blockMixture t a n ell z-1)^2 ∂phaseProduct n) =
      (∑ r, ∑ s, t r*t s*(1+2*ell^2*(a r*conj (a s)).re)^n)-1 := by
  have hc := continuous_blockMixture t a n ell
  have hi := integrable_phaseProduct hc
  have hi2 := integrable_phaseProduct (hc.pow 2)
  simp_rw [show ∀ x : ℝ, (x-1)^2 = x^2-2*x+1 by intro x; ring]
  have hd : Integrable (fun z => (blockMixture t a n ell z)^2-2*blockMixture t a n ell z) (phaseProduct n) := hi2.sub (hi.const_mul 2)
  rw [integral_add hd (integrable_const (1:ℝ)),
    integral_sub (f := fun z => (blockMixture t a n ell z)^2) (g := fun z => 2*blockMixture t a n ell z) hi2 (hi.const_mul 2), integral_const_mul,
    integral_blockMixture_sq,integral_blockMixture,ht]
  simp
  ring

lemma blockMixture_nonneg {m n : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) {ell : ℝ}
    (hell : 0 ≤ ell) (ht : ∀ r, 0 ≤ t r) (ha : ∀ r, 2*ell*‖a r‖ ≤ 1)
    (z : Fin n → UnitAddCircle) : 0 ≤ blockMixture t a n ell z := by
  exact Finset.sum_nonneg (fun r _ => mul_nonneg (ht r) (blockProduct_nonneg n hell (a r) (ha r) z))

end ThreeTorus
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ComplexConjugate
namespace ThreeTorus

lemma weighted_complex_cross {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) :
    (∑ r, ∑ s, t r*t s*(a r*conj (a s)).re) = ‖∑ r, (t r:ℂ)*a r‖^2 := by
  rw [← Complex.ofReal_re (‖∑ r, (t r:ℂ)*a r‖^2), Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

lemma block_pair_bound {n : ℕ} {ell delta : ℝ} (_hd : 0 ≤ delta)
    (hn : (n:ℝ)*ell^2 ≤ delta) {a b : ℂ} (ha : ‖a‖ ≤ 3) (hb : ‖b‖ ≤ 3) :
    (1+2*ell^2*(a*conj b).re)^n ≤ 1+2*(n:ℝ)*ell^2*(a*conj b).re+
      162*Real.exp (18*delta)*delta^2 := by
  have hnorm : |(a*conj b).re| ≤ 9 := by
    calc
      _ ≤ ‖a*conj b‖ := Complex.abs_re_le_norm _
      _ = ‖a‖*‖b‖ := by rw [norm_mul,Complex.norm_conj]
      _ ≤ 3*3 := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
      _ = 9 := by norm_num
  have hy : (n:ℝ)*|2*ell^2*(a*conj b).re| ≤ 18*delta := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*ell^2 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ (n:ℝ)*ell^2 by positivity)]
  have he := binomial_exponential_remainder n (2*ell^2*(a*conj b).re)
  have hr : ((n:ℝ)*|2*ell^2*(a*conj b).re|)^2/2*
      Real.exp ((n:ℝ)*|2*ell^2*(a*conj b).re|) ≤ 162*Real.exp (18*delta)*delta^2 := by
    calc
      _ ≤ (18*delta)^2/2*Real.exp (18*delta) := by gcongr
      _ = _ := by ring
  have hle := le_trans (le_abs_self _) (le_trans he hr)
  linarith

lemma blockMixture_variance_bound {m n : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ)
    {ell delta : ℝ} (ht0 : ∀ r, 0 ≤ t r) (ht : ∑ r, t r = 1)
    (ha : ∀ r, ‖a r‖ ≤ 3) (hd : 0 ≤ delta) (hn : (n:ℝ)*ell^2 ≤ delta) :
    (∫ z, (blockMixture t a n ell z-1)^2 ∂phaseProduct n) ≤
      2*delta*‖∑ r, (t r:ℂ)*a r‖^2+162*Real.exp (18*delta)*delta^2 := by
  rw [integral_blockMixture_variance t a n ell ht]
  have he := fun r s => mul_le_mul_of_nonneg_left
    (block_pair_bound hd hn (ha r) (ha s)) (mul_nonneg (ht0 r) (ht0 s))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun s _ => he r s))
  have hmass : (∑ r, ∑ s, t r*t s) = 1 := by
    simp only [← Finset.mul_sum,ht,mul_one]
  have hid : (∑ r, ∑ s, t r*t s*(1+2*(n:ℝ)*ell^2*(a r*conj (a s)).re+
      162*Real.exp (18*delta)*delta^2)) =
      1+2*(n:ℝ)*ell^2*‖∑ r, (t r:ℂ)*a r‖^2+162*Real.exp (18*delta)*delta^2 := by
    rw [← weighted_complex_cross t a]
    have hid' (r s : Fin m) : t r*t s*(1+2*(n:ℝ)*ell^2*(a r*conj (a s)).re+
        162*Real.exp (18*delta)*delta^2) =
        t r*t s + (2*(n:ℝ)*ell^2)*(t r*t s*(a r*conj (a s)).re)+
        (t r*t s)*(162*Real.exp (18*delta)*delta^2) := by ring
    simp_rw [hid',Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    simp only [ht,hmass]
    ring
  rw [hid] at hs
  have hn' := mul_le_mul_of_nonneg_right hn (sq_nonneg ‖∑ r, (t r:ℂ)*a r‖)
  linarith

lemma block_hellinger_numerical_constant {delta : ℝ} (_hd0 : 0 ≤ delta) (hd : delta ≤ 1/100) :
    2*delta^2+162*Real.exp (18*delta)*delta^2*Real.sqrt 2 ≤ 300*delta^2 := by
  have he : Real.exp (18*delta) ≤ 50/41 := by
    calc
      _ ≤ Real.exp (18/100) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1/(1-18/100) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hs : Real.sqrt 2 ≤ (3:ℝ)/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
  have hb : 162*Real.exp (18*delta)*delta^2*Real.sqrt 2 ≤
      162*(50/41)*delta^2*(3/2) := by gcongr
  nlinarith [sq_nonneg delta]

end ThreeTorus

noncomputable section
open MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
variable {X : Type*} [MeasurableSpace X] {mu : Measure X} [SigmaFinite mu]

/-- Tensor density on an n-fold product probability space. -/
def weightedProduct (h : X → ℝ) (n : ℕ) (z : Fin n → X) : ℝ := ∏ i, h (z i)

lemma weightedProduct_one_factor (h : X → ℝ) (g : X → ℂ) {n : ℕ} (i : Fin n)
    (hh : (∫ x, h x ∂mu) = 1) :
    (∫ z, (weightedProduct h n z:ℂ)*g (z i) ∂Measure.pi (fun _ : Fin n => mu)) =
      ∫ x, (h x:ℂ)*g x ∂mu := by
  classical
  have he (z : Fin n → X) : (weightedProduct h n z:ℂ)*g (z i) =
      ∏ k, ((h (z k):ℂ)*(if k=i then g (z k) else 1)) := by
    rw [Finset.prod_mul_distrib]
    simp [weightedProduct]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun k x => (h x:ℂ)*(if k=i then g x else 1))]
  have hi (k : Fin n) : (∫ x, (h x:ℂ)*(if k=i then g x else 1) ∂mu) =
      if k=i then ∫ x, (h x:ℂ)*g x ∂mu else 1 := by
    split_ifs <;> simp [integral_complex_ofReal,hh]
  simp_rw [hi]
  simp

lemma weightedProduct_two_centered (h : X → ℝ) (f : X → ℂ) {n : ℕ} (i j : Fin n)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = 0) :
    (∫ z, (weightedProduct h n z:ℂ)*f (z i)*conj (f (z j))
        ∂Measure.pi (fun _ : Fin n => mu)) =
      if i=j then ∫ x, (h x:ℂ)*f x*conj (f x) ∂mu else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    simpa only [mul_assoc] using weightedProduct_one_factor h (fun x => f x*conj (f x)) i hh
  · rw [if_neg hij]
    have he (z : Fin n → X) : (weightedProduct h n z:ℂ)*f (z i)*conj (f (z j)) =
        ∏ k, ((h (z k):ℂ)*(if k=i then f (z k) else 1)*(if k=j then conj (f (z k)) else 1)) := by
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
      simp [weightedProduct]
    simp_rw [he]
    rw [integral_fintype_prod_eq_prod (fun k x => (h x:ℂ)*(if k=i then f x else 1)*(if k=j then conj (f x) else 1))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [hij] using hf

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure mu]

omit [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma continuous_weightedProduct (h : X → ℝ) (hc : Continuous h) (n : ℕ) :
    Continuous (weightedProduct h n) := by
  unfold weightedProduct
  fun_prop

lemma integral_weightedProduct_centered_sum (h : X → ℝ) (f : X → ℂ) (n : ℕ)
    (hc : Continuous h) (fc : Continuous f)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = 0) :
    (∫ z, (weightedProduct h n z:ℂ)*(∑ i, f (z i))
      ∂Measure.pi (fun _ : Fin n => mu)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · simp only [weightedProduct_one_factor h f _ hh,hf,Finset.sum_const_zero]
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (Complex.continuous_ofReal.comp (continuous_weightedProduct h hc n)).mul
      (fc.comp (continuous_apply i))

lemma integral_weightedProduct_centered_sq (h : X → ℝ) (f : X → ℂ) (n : ℕ)
    (hc : Continuous h) (fc : Continuous f)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = 0) :
    (∫ z, weightedProduct h n z*‖∑ i, f (z i)‖^2
      ∂Measure.pi (fun _ : Fin n => mu)) =
        (n:ℝ) * ∫ x, h x*‖f x‖^2 ∂mu := by
  apply Complex.ofReal_injective
  push_cast
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  have he (z : Fin n → X) : (↑(weightedProduct h n z*‖∑ i, f (z i)‖^2):ℂ) =
      ∑ i, ∑ j, (weightedProduct h n z:ℂ)*f (z i)*conj (f (z j)) := by
    push_cast
    rw [← Complex.mul_conj',map_sum]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  have hi (i j : Fin n) : Integrable
      (fun z => (weightedProduct h n z:ℂ)*f (z i)*conj (f (z j)))
      (Measure.pi (fun _ : Fin n => mu)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact ((Complex.continuous_ofReal.comp (continuous_weightedProduct h hc n)).mul
      (fc.comp (continuous_apply i))).mul (Complex.continuous_conj.comp (fc.comp (continuous_apply j)))
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hi _ j),weightedProduct_two_centered h f _ _ hh hf]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  push_cast
  rw [mul_assoc,Complex.mul_conj']

end ThreeTorus

noncomputable section
open MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma integral_weighted_norm_sub_sq {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    {mu : Measure X} [IsFiniteMeasure mu]
    (h : X → ℝ) (f : X → ℂ) (c : ℂ) (hc : Continuous h) (fc : Continuous f)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = c) :
    (∫ x, h x*‖f x-c‖^2 ∂mu) = (∫ x, h x*‖f x‖^2 ∂mu)-‖c‖^2 := by
  have intC {g : X → ℂ} (hg : Continuous g) : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : X) : (↑(h x*‖f x-c‖^2):ℂ) =
      (↑(h x*‖f x‖^2):ℂ) - ((h x:ℂ)*f x)*conj c -
      conj ((h x:ℂ)*f x)*c + (h x:ℂ)*(c*conj c) := by
    push_cast
    rw [← Complex.mul_conj',← Complex.mul_conj',map_sub,map_mul,Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_add,integral_sub,integral_sub,integral_mul_const,integral_mul_const,
    integral_mul_const,integral_conj,hf,integral_complex_ofReal,integral_complex_ofReal,hh]
  · simp only [mul_comm (conj c) c,Complex.mul_conj']
    push_cast
    ring
  all_goals apply intC; fun_prop

lemma integral_block_centered (ell : ℝ) (a : ℂ) :
    (∫ z, (blockFactor ell a z:ℂ)*(fourier 1 z-(ell:ℂ)*a) ∂phaseHaar) = 0 := by
  have hi := integrable_circle (continuous_blockFactorC ell a)
  simp_rw [blockFactor_cast,mul_sub]
  rw [integral_sub (by apply integrable_circle; unfold blockFactorC; fun_prop) (hi.mul_const _),integral_mul_const]
  have he := integral_character_blockFactorC ell a 1
  norm_num at he
  rw [show (∫ z, blockFactorC ell a z*fourier 1 z ∂phaseHaar) = (ell:ℂ)*a by
    simpa [mul_comm] using he,integral_blockFactorC]
  ring

lemma integral_block_centered_sq (ell : ℝ) (a : ℂ) :
    (∫ z, blockFactor ell a z*‖fourier 1 z-(ell:ℂ)*a‖^2 ∂phaseHaar) =
      1-ell^2*‖a‖^2 := by
  have he := integral_character_blockFactorC ell a 1
  have hm : (∫ z, (blockFactor ell a z:ℂ)*fourier 1 z ∂phaseHaar) = (ell:ℂ)*a := by
    simp_rw [blockFactor_cast]
    simpa [mul_comm] using he
  rw [integral_weighted_norm_sub_sq (blockFactor ell a) (fourier 1) ((ell:ℂ)*a)
    (continuous_blockFactor ell a) ((fourier 1).continuous) (integral_blockFactor ell a) hm]
  simp only [fourier_apply,norm_mul,Circle.norm_coe,one_pow,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  rw [integral_blockFactor]

lemma integral_block_sum_centered (ell : ℝ) (a : ℂ) (n : ℕ) :
    (∫ z, (blockProduct n ell a z:ℂ)*(∑ i, (fourier 1 (z i)-(ell:ℂ)*a))
      ∂phaseProduct n) = 0 := by
  exact integral_weightedProduct_centered_sum (blockFactor ell a)
    (fun z => fourier 1 z-(ell:ℂ)*a) n (continuous_blockFactor ell a)
    (((fourier 1).continuous).sub continuous_const) (integral_blockFactor ell a)
    (integral_block_centered ell a)

lemma integral_block_sum_centered_sq (ell : ℝ) (a : ℂ) (n : ℕ) :
    (∫ z, blockProduct n ell a z*‖∑ i, (fourier 1 (z i)-(ell:ℂ)*a)‖^2
      ∂phaseProduct n) = (n:ℝ)*(1-ell^2*‖a‖^2) := by
  change (∫ z, weightedProduct (blockFactor ell a) n z*‖∑ i, (fourier 1 (z i)-(ell:ℂ)*a)‖^2
      ∂phaseProduct n) = _
  rw [integral_weightedProduct_centered_sq (blockFactor ell a)
    (fun z => fourier 1 z-(ell:ℂ)*a) n (continuous_blockFactor ell a)
    (((fourier 1).continuous).sub continuous_const) (integral_blockFactor ell a)
    (integral_block_centered ell a),integral_block_centered_sq]

def blockEstimatorNoise (n : ℕ) (ell : ℝ) (a : ℂ) (z : Fin n → UnitAddCircle) : ℂ :=
  ((n:ℂ)*(ell:ℂ))⁻¹ * ∑ i, (fourier 1 (z i)-(ell:ℂ)*a)

lemma continuous_blockEstimatorNoise (n : ℕ) (ell : ℝ) (a : ℂ) :
    Continuous (blockEstimatorNoise n ell a) := by
  unfold blockEstimatorNoise
  fun_prop

lemma integral_blockEstimatorNoise (n : ℕ) (ell : ℝ) (a : ℂ) :
    (∫ z, (blockProduct n ell a z:ℂ)*blockEstimatorNoise n ell a z ∂phaseProduct n) = 0 := by
  unfold blockEstimatorNoise
  simp_rw [mul_left_comm (blockProduct n ell a _:ℂ)]
  rw [integral_const_mul,integral_block_sum_centered,mul_zero]

lemma integral_blockEstimatorNoise_sq {n : ℕ} (ell : ℝ) (a : ℂ)
    (hn : n ≠ 0) (he : ell ≠ 0) :
    (∫ z, blockProduct n ell a z*‖blockEstimatorNoise n ell a z‖^2 ∂phaseProduct n) =
      (1-ell^2*‖a‖^2)/((n:ℝ)*ell^2) := by
  simp only [blockEstimatorNoise,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,inv_pow,sq_abs]
  simp_rw [mul_left_comm (blockProduct n ell a _) ]
  rw [integral_const_mul,integral_block_sum_centered_sq]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

lemma integral_weighted_norm_add_centered {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    {mu : Measure X} [IsFiniteMeasure mu]
    (h : X → ℝ) (f : X → ℂ) (c : ℂ) (hc : Continuous h) (fc : Continuous f)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = 0) :
    (∫ x, h x*‖c+f x‖^2 ∂mu) = ‖c‖^2+(∫ x, h x*‖f x‖^2 ∂mu) := by
  have intC {g : X → ℂ} (hg : Continuous g) : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hid (x : X) : (↑(h x*‖c+f x‖^2):ℂ) =
      (h x:ℂ)*(c*conj c)+((h x:ℂ)*f x)*conj c+
      conj ((h x:ℂ)*f x)*c+(↑(h x*‖f x‖^2):ℂ) := by
    push_cast
    rw [← Complex.mul_conj',← Complex.mul_conj',map_add,map_mul,Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp_rw [hid]
  rw [integral_add,integral_add,integral_add,integral_mul_const,integral_mul_const,
    integral_mul_const,integral_conj,hf,integral_complex_ofReal,hh]
  · simp [Complex.mul_conj']
  all_goals apply intC; fun_prop

lemma block_estimator_previous_error {n : ℕ} (ell : ℝ) (a c : ℂ)
    (hn : n ≠ 0) (he : ell ≠ 0) :
    (∫ z, blockProduct n ell a z * ‖c+blockEstimatorNoise n ell a z‖^2 ∂phaseProduct n) =
      ‖c‖^2 + (1-ell^2*‖a‖^2)/((n:ℝ)*ell^2) := by
  rw [integral_weighted_norm_add_centered (blockProduct n ell a)
    (blockEstimatorNoise n ell a) c (continuous_blockProduct n ell a)
    (continuous_blockEstimatorNoise n ell a) (integral_blockProduct n ell a)
    (integral_blockEstimatorNoise n ell a),integral_blockEstimatorNoise_sq ell a hn he]

lemma block_estimator_variance_bound {n : ℕ} {ell delta : ℝ} (a : ℂ)
    (hd : 0 < delta) (hn : delta/2 ≤ (n:ℝ)*ell^2) :
    (1-ell^2*‖a‖^2)/((n:ℝ)*ell^2) ≤ 2/delta := by
  have hm : 0 < (n:ℝ)*ell^2 := by linarith
  rw [div_le_div_iff₀ hm hd]
  nlinarith [mul_nonneg (sq_nonneg ell) (sq_nonneg ‖a‖)]

end ThreeTorus

/-! Finite phase tests.  These are integral tests,
not a claim that a one-dimensional diagonal has product distribution. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace FourierTransform
namespace ThreeTorus

lemma circle_fourierCoeff_realIntegral (f : UnitAddCircle → ℂ) (n : ℤ) :
    fourierCoeff f n = ∫ v : ℝ, 𝐞 (-(v*(n : ℝ))) •
      (Ioc (0 : ℝ) 1).indicator (fun x : ℝ => f (x : UnitAddCircle)) v := by
  rw [fourierCoeff_eq_intervalIntegral f n 0]
  simp only [div_one, one_smul, zero_add]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hv : v ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hv, fourier_coe_apply, Circle.smul_def,
      Real.fourierChar_apply, Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one, div_one]
    congr 2
    ring
  · simp only [indicator_of_notMem hv, smul_zero]

lemma circle_fourierCoeff_tendsto (f : UnitAddCircle → ℂ) :
    Tendsto (fourierCoeff f) cofinite (𝓝 0) := by
  change Tendsto (fun n : ℤ => fourierCoeff f n) cofinite (𝓝 0)
  simp_rw [circle_fourierCoeff_realIntegral]
  exact (Real.tendsto_integral_exp_smul_cocompact _).comp Int.tendsto_coe_cofinite

/-- A quantitative last-nonzero-frequency estimate. It admits an arbitrary
additional lower bound at each successive choice of L. -/
lemma separated_frequency_large {n : ℕ} {R D : ℤ} {L ν : Fin n → ℤ}
    (hL : ∀ i, 0 ≤ L i) (hν : ν ≠ 0) (hD : ∀ i, |ν i| ≤ D)
    (hgap : ∀ j, R + D * ∑ i ∈ Finset.univ.filter (· < j), L i < L j) :
    R < |∑ i, ν i * L i| := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i => ν i ≠ 0)
  have hs : s.Nonempty := by
    by_contra hh
    apply hν
    ext i
    have : i ∉ s := fun hi => hh ⟨i,hi⟩
    simpa [s] using this
  let j := s.max' hs
  have hj : ν j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hmax (i : Fin n) (hi : j < i) : ν i = 0 := by
    by_contra hh
    have := Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩)
    exact (not_le_of_gt hi) this
  let t := Finset.univ.filter (fun i : Fin n => i < j)
  have ht : t ⊆ Finset.univ.erase j := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.ne, Finset.mem_univ i⟩
  have he : (∑ i ∈ Finset.univ.erase j, ν i * L i) = ∑ i ∈ t, ν i * L i := by
    symm
    apply Finset.sum_subset ht
    intro i hi hn
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hij' : ¬ i < j := by simpa [t] using hn
    rw [hmax i (lt_of_le_of_ne (le_of_not_gt hij') (Ne.symm hij)), zero_mul]
  have hsum : (∑ i, ν i * L i) = (∑ i ∈ t, ν i * L i) + ν j * L j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),he]
  have hb : |∑ i ∈ t, ν i * L i| ≤ D * ∑ i ∈ t, L i := by
    calc
      _ ≤ ∑ i ∈ t, |ν i * L i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ t, D * L i := by
        apply Finset.sum_le_sum
        intro i _hi
        rw [abs_mul,abs_of_nonneg (hL i)]
        exact mul_le_mul_of_nonneg_right (hD i) (hL i)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hj1 : 1 ≤ |ν j| := by have := abs_pos.mpr hj; omega
  have hm : L j ≤ |ν j * L j| := by
    rw [abs_mul,abs_of_nonneg (hL j)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hj1 (hL j)
  have ha := abs_add_le (-(∑ i ∈ t, ν i * L i)) (∑ i, ν i * L i)
  rw [hsum, neg_add_cancel_left, abs_neg] at ha
  have hg := hgap j
  change R + D * ∑ i ∈ t, L i < L j at hg
  rw [hsum]
  omega

/-- Uniform Riemann--Lebesgue bounds for a finite coefficient list. -/
lemma finite_fourierCoeff_bound {ι : Type*} [Finite ι] (c : ι → UnitAddCircle → ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ k : ℤ, R < |k| → ∀ i, ‖fourierCoeff (c i) k‖ < ε := by
  have hh : ∀ᶠ k : ℤ in cofinite, ∀ i, ‖fourierCoeff (c i) k‖ < ε := by
    rw [Filter.eventually_all]
    intro i
    have ht := (circle_fourierCoeff_tendsto (c i)).norm
    exact ht.eventually (gt_mem_nhds (by simpa using hε))
  have hs : {k : ℤ | ¬ ∀ i, ‖fourierCoeff (c i) k‖ < ε}.Finite :=
    Filter.eventually_cofinite.mp hh
  obtain ⟨R,hR⟩ := (hs.image (fun k => |k|)).bddAbove
  refine ⟨max 0 R,le_max_left _ _,?_⟩
  intro k hk
  by_contra hn
  have hb : |k| ≤ R := hR ⟨k,hn,rfl⟩
  omega

local instance : MeasureSpace UnitAddCircle := ⟨phaseHaar⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure phaseHaar)

lemma phase_integral_mFourier {n : ℕ} (ν : Fin n → ℤ) :
    (∫ y : UnitAddTorus (Fin n), UnitAddTorus.mFourier ν y) =
      if ν = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin n))) 0 ν
  simpa only [UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, map_one, mul_one,
    eq_comm] using! h

lemma mFourier_diagonal {n : ℕ} (ν L : Fin n → ℤ) (z : UnitAddCircle) :
    UnitAddTorus.mFourier ν (fun i => L i • z) = fourier (∑ i, ν i * L i) z := by
  classical
  have h (s : Finset (Fin n)) :
      (∏ i ∈ s, fourier (ν i) (L i • z)) = fourier (∑ i ∈ s, ν i * L i) z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, fourier_add,ih]
      congr 1
      simp only [fourier_apply,smul_smul]
  exact h Finset.univ

/-- A finite Laurent expression, with coefficients depending measurably on
its original circle variable. -/
def phaseTest {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ)
    (z : UnitAddCircle) (y : UnitAddTorus (Fin n)) : ℂ :=
  ∑ i, c i z * UnitAddTorus.mFourier (ν i) y

lemma integral_phaseTest_independent {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ)
    (hc : ∀ i, Integrable (c i) phaseHaar) :
    (∫ z, ∫ y, phaseTest c ν z y ∂volume ∂phaseHaar) =
      ∑ i, if ν i = 0 then ∫ z, c i z ∂phaseHaar else 0 := by
  classical
  have hm (i : ι) : Integrable (UnitAddTorus.mFourier (ν i)) :=
    (UnitAddTorus.mFourier (ν i)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (z : UnitAddCircle) : (∫ y, phaseTest c ν z y) =
      ∑ i, if ν i = 0 then c i z else 0 := by
    simp only [phaseTest]
    rw [integral_finsetSum _ (fun i _ => (hm i).const_mul (c i z))]
    simp_rw [integral_const_mul,phase_integral_mFourier]
    apply Finset.sum_congr rfl
    intro i _hi
    split_ifs <;> simp
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _hi
    split_ifs <;> simp
  · intro i _hi
    split_ifs
    · exact hc i
    · exact integrable_zero _ _ _

lemma integral_phaseTest_diagonal {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ)
    (hc : ∀ i, Integrable (c i) phaseHaar) (L : Fin n → ℤ) :
    (∫ z, phaseTest c ν z (fun i => L i • z) ∂phaseHaar) =
      ∑ i, fourierCoeff (c i) (-(∑ j, ν i j * L j)) := by
  simp only [phaseTest,mFourier_diagonal]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _hi
    simp only [fourierCoeff,neg_neg,smul_eq_mul,mul_comm]
  · intro i _hi
    simpa only [smul_eq_mul,mul_comm] using
      (hc i).fourier_smul (∑ j, ν i j * L j)

/-- All of a finite family of phase tests are accurate for every sufficiently
separated positive frequency tuple.  Thus the gaps can be strengthened during
a geometric construction without invalidating earlier tests. -/
lemma finite_phase_test_bounds {κ ι : Type*} [Fintype κ] [Fintype ι] {n : ℕ}
    (c : κ → ι → UnitAddCircle → ℂ) (ν : κ → ι → Fin n → ℤ)
    (hc : ∀ k i, Integrable (c k i) phaseHaar) {ε : ℝ} (hε : 0 < ε) :
    ∃ R D : ℤ, 0 ≤ R ∧ 0 ≤ D ∧ ∀ L : Fin n → ℤ,
      (∀ i, 0 ≤ L i) →
      (∀ j, R + D * ∑ i ∈ Finset.univ.filter (· < j), L i < L j) →
      ∀ k, ‖(∫ z, phaseTest (c k) (ν k) z (fun i => L i • z) ∂phaseHaar) -
        (∫ z, ∫ y, phaseTest (c k) (ν k) z y ∂volume ∂phaseHaar)‖ < ε := by
  classical
  let η : ℝ := ε / (Fintype.card ι + 1)
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hη : 0 < η := div_pos hε hden
  obtain ⟨R,hR,hbound⟩ := finite_fourierCoeff_bound
    (fun a : κ × ι => c a.1 a.2) hη
  obtain ⟨D,hD⟩ := (Set.finite_range
    (fun a : κ × ι × Fin n => |ν a.1 a.2.1 a.2.2|)).bddAbove
  have hd (k : κ) (i : ι) (j : Fin n) : |ν k i j| ≤ max 0 D :=
    (hD (Set.mem_range_self (k,i,j))).trans (le_max_right _ _)
  refine ⟨R,max 0 D,hR,le_max_left _ _,?_⟩
  intro L hL hgap k
  rw [integral_phaseTest_diagonal _ _ (hc k),
    integral_phaseTest_independent _ _ (hc k), ← Finset.sum_sub_distrib]
  have hi (i : ι) :
      ‖fourierCoeff (c k i) (-(∑ j, ν k i j * L j)) -
        (if ν k i = 0 then ∫ z, c k i z ∂phaseHaar else 0)‖ ≤ η := by
    by_cases hn : ν k i = 0
    · simpa [hn, fourierCoeff] using hη.le
    · rw [if_neg hn,sub_zero]
      apply (hbound _ ?_ (k,i)).le
      rw [abs_neg]
      exact separated_frequency_large hL hn (hd k i) hgap
  calc
    _ ≤ ∑ i, ‖fourierCoeff (c k i) (-(∑ j, ν k i j * L j)) -
        (if ν k i = 0 then ∫ z, c k i z ∂phaseHaar else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, η := Finset.sum_le_sum (fun i _ => hi i)
    _ = (Fintype.card ι : ℝ) * η := by simp
    _ < ε := by
      dsimp [η]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).2
      nlinarith

/-- The recursive choices allow any finite lower bound depending on the
already selected frequencies. -/
def phaseFrequencies (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) : ℕ → ℤ :=
  Nat.strongRec fun j prev =>
    max 0 (max (B j (fun i => prev i i.isLt))
      (R + D * ∑ i : Fin j, prev i i.isLt)) + 1

lemma phaseFrequencies_eq (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) (j : ℕ) :
    phaseFrequencies R D B j = max 0
      (max (B j (fun i => phaseFrequencies R D B i))
        (R + D * ∑ i : Fin j, phaseFrequencies R D B i)) + 1 := by
  unfold phaseFrequencies
  rw [Nat.strongRec_eq]

lemma sum_fin_lt_eq_prefix {n : ℕ} (L : ℕ → ℤ) (j : Fin n) :
    (∑ i ∈ Finset.univ.filter (· < j), L (i : Fin n)) =
      ∑ i : Fin j, L i := by
  classical
  apply Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi i' hi' he
    exact Fin.ext (Fin.mk.inj he)
  · intro i _hi
    refine ⟨⟨i.val, i.isLt.trans j.isLt⟩,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
    · rfl
  · intro i hi
    rfl

lemma phaseFrequencies_pos (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) (j : ℕ) :
    0 < phaseFrequencies R D B j := by
  rw [phaseFrequencies_eq]
  have := le_max_left (0 : ℤ)
    (max (B j (fun i => phaseFrequencies R D B i))
      (R + D * ∑ i : Fin j, phaseFrequencies R D B i))
  omega

lemma phaseFrequencies_lower (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) (j : ℕ) :
    B j (fun i => phaseFrequencies R D B i) < phaseFrequencies R D B j := by
  rw [phaseFrequencies_eq]
  have := (le_max_left (B j (fun i => phaseFrequencies R D B i))
    (R + D * ∑ i : Fin j, phaseFrequencies R D B i)).trans (le_max_right 0 _)
  omega

lemma phaseFrequencies_gap (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ)
    {n : ℕ} (j : Fin n) :
    R + D * ∑ i ∈ Finset.univ.filter (· < j), phaseFrequencies R D B (i : Fin n) <
      phaseFrequencies R D B j := by
  rw [sum_fin_lt_eq_prefix,phaseFrequencies_eq R D B j]
  have := (le_max_right (B j (fun i => phaseFrequencies R D B i))
    (R + D * ∑ i : Fin j, phaseFrequencies R D B i)).trans (le_max_right 0 _)
  omega


end ThreeTorus
end
end
end
end
end
end
end

section

/-! The two tests are actual finite Laurent expressions. Their expansions
do not assume phase independence. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- A bounded measurable coefficient on the temporal circle. -/
def CircleBounded (f : UnitAddCircle → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C

lemma CircleBounded.integrable {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    Integrable f phaseHaar := by
  obtain ⟨hm,C,_hC,hb⟩ := hf
  exact (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)

lemma CircleBounded.const (c : ℂ) : CircleBounded (fun _ => c) :=
  ⟨measurable_const,‖c‖,norm_nonneg c,fun _ => le_rfl⟩

lemma CircleBounded.add {f g : UnitAddCircle → ℂ} (hf : CircleBounded f)
    (hg : CircleBounded g) : CircleBounded (fun z => f z+g z) := by
  obtain ⟨hf,C,hC,hfB⟩ := hf
  obtain ⟨hg,D,hD,hgB⟩ := hg
  exact ⟨hf.add hg,C+D,add_nonneg hC hD,fun z =>
    (norm_add_le _ _).trans (add_le_add (hfB z) (hgB z))⟩

lemma CircleBounded.mul {f g : UnitAddCircle → ℂ} (hf : CircleBounded f)
    (hg : CircleBounded g) : CircleBounded (fun z => f z*g z) := by
  obtain ⟨hf,C,hC,hfB⟩ := hf
  obtain ⟨hg,D,hD,hgB⟩ := hg
  refine ⟨hf.mul hg,C*D,mul_nonneg hC hD,fun z => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hfB z) (hgB z) (norm_nonneg _) hC

lemma CircleBounded.conj {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    CircleBounded (fun z => conj (f z)) := by
  obtain ⟨hf,C,hC,hB⟩ := hf
  exact ⟨Complex.continuous_conj.measurable.comp hf,C,hC,fun z => by simpa using hB z⟩

lemma CircleBounded.continuous {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    CircleBounded f := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable,max 0 C,le_max_left _ _,fun z =>
    (hC z (mem_univ z)).trans (le_max_right _ _)⟩

/-- An actual finite expansion; every coefficient is proved measurable and
bounded. The finite coefficient type can vary with the expression. -/
def PhaseLaurent {n : ℕ} (F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ) : Prop :=
  ∃ (ι : Type) (fi : Fintype ι), letI := fi
    ∃ (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ),
      (∀ i, CircleBounded (c i)) ∧ ∀ z y, F z y = phaseTest c ν z y

lemma PhaseLaurent.coeff {n : ℕ} {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    PhaseLaurent (fun z (_ : Fin n → UnitAddCircle) => f z) := by
  refine ⟨Unit,inferInstance,fun _ => f,fun _ => 0,fun _ => hf,?_⟩
  intro z y
  simp [phaseTest,UnitAddTorus.mFourier_zero]

lemma PhaseLaurent.character {n : ℕ} (ν : Fin n → ℤ) :
    PhaseLaurent (fun (_ : UnitAddCircle) y => UnitAddTorus.mFourier ν y) := by
  refine ⟨Unit,inferInstance,fun _ _ => 1,fun _ => ν,fun _ => CircleBounded.const 1,?_⟩
  intro z y
  simp [phaseTest]

lemma PhaseLaurent.add {n : ℕ} {F G : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) (hG : PhaseLaurent G) : PhaseLaurent (fun z y => F z y+G z y) := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  obtain ⟨κ,fk,d,μ,hd,hG⟩ := hG
  let _ := fi
  let _ := fk
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim c d,Sum.elim ν μ,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact hc i
    | inr i => exact hd i
  · intro z y
    dsimp only
    rw [hF,hG]
    simp [phaseTest,Fintype.sum_sum_type]

lemma PhaseLaurent.mul {n : ℕ} {F G : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) (hG : PhaseLaurent G) : PhaseLaurent (fun z y => F z y*G z y) := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  obtain ⟨κ,fk,d,μ,hd,hG⟩ := hG
  let _ := fi
  let _ := fk
  refine ⟨ι × κ,inferInstance,fun i z => c i.1 z*d i.2 z,
    fun i => ν i.1+μ i.2,fun i => (hc i.1).mul (hd i.2),?_⟩
  intro z y
  dsimp only
  rw [hF,hG]
  simp only [phaseTest,Fintype.sum_prod_type,UnitAddTorus.mFourier_add,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma PhaseLaurent.conj {n : ℕ} {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) : PhaseLaurent (fun z y => conj (F z y)) := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  let _ := fi
  refine ⟨ι,inferInstance,fun i z => conj (c i z),fun i => -ν i,
    fun i => (hc i).conj,?_⟩
  intro z y
  dsimp only
  rw [hF]
  simp [phaseTest,UnitAddTorus.mFourier_neg]

lemma PhaseLaurent.neg {n : ℕ} {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) : PhaseLaurent (fun z y => -F z y) := by
  simpa only [neg_one_mul] using (PhaseLaurent.coeff (CircleBounded.const (-1))).mul hF

lemma PhaseLaurent.sub {n : ℕ} {F G : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) (hG : PhaseLaurent G) : PhaseLaurent (fun z y => F z y-G z y) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

lemma PhaseLaurent.sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {F : ι → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ} (hF : ∀ i ∈ S, PhaseLaurent (F i)) :
    PhaseLaurent (fun z y => ∑ i ∈ S, F i z y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (PhaseLaurent.coeff (n := n) (CircleBounded.const 0))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

lemma PhaseLaurent.prod {n : ℕ} {ι : Type*} (S : Finset ι)
    {F : ι → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ} (hF : ∀ i ∈ S, PhaseLaurent (F i)) :
    PhaseLaurent (fun z y => ∏ i ∈ S, F i z y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (PhaseLaurent.coeff (n := n) (CircleBounded.const 1))
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self i S)).mul
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

lemma PhaseLaurent.norm_sq {n : ℕ} {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) : PhaseLaurent (fun z y => (‖F z y‖^2:ℝ)) := by
  simpa only [Complex.mul_conj',Complex.ofReal_pow] using hF.mul hF.conj

local instance : MeasureSpace UnitAddCircle := ⟨phaseHaar⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure phaseHaar)

lemma PhaseLaurent.bounds {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ} (hF : PhaseLaurent F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R D : ℤ, 0 ≤ R ∧ 0 ≤ D ∧ ∀ L : Fin n → ℤ,
      (∀ i, 0 ≤ L i) →
      (∀ j, R + D * ∑ i ∈ Finset.univ.filter (· < j), L i < L j) →
      ‖(∫ z, F z (fun i => L i • z) ∂phaseHaar) -
        (∫ z, ∫ y, F z y ∂phaseProduct n ∂phaseHaar)‖ < ε := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  let _ := fi
  obtain ⟨R,D,hR,hD,h⟩ := finite_phase_test_bounds
    (κ := Unit) (fun _ => c) (fun _ => ν) (fun _ i => (hc i).integrable) hε
  refine ⟨R,D,hR,hD,fun L hL hgap => ?_⟩
  simpa only [hF] using! h L hL hgap ()

lemma PhaseLaurent.finite_bounds {κ : Type*} [Fintype κ] {n : ℕ}
    {F : κ → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : ∀ k, PhaseLaurent (F k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R D : ℤ, 0 ≤ R ∧ 0 ≤ D ∧ ∀ L : Fin n → ℤ,
      (∀ i, 0 ≤ L i) →
      (∀ j, R + D * ∑ i ∈ Finset.univ.filter (· < j), L i < L j) →
      ∀ k, ‖(∫ z, F k z (fun i => L i • z) ∂phaseHaar) -
        (∫ z, ∫ y, F k z y ∂phaseProduct n ∂phaseHaar)‖ < ε := by
  classical
  choose R D hR hD h using fun k => (hF k).bounds hε
  refine ⟨∑ k, R k,∑ k, D k,Finset.sum_nonneg (fun k _ => hR k),
    Finset.sum_nonneg (fun k _ => hD k),?_⟩
  intro L hL hgap k
  apply h k L hL
  intro j
  apply lt_of_le_of_lt _ (hgap j)
  apply add_le_add
  · exact Finset.single_le_sum (fun i _ => hR i) (Finset.mem_univ k)
  · apply mul_le_mul_of_nonneg_right
    · exact Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ k)
    · exact Finset.sum_nonneg (fun i _ => hL i)

/-- Compatible averaging for any finite collection of expressions assembled
from the actual fixed pre-block data, with all forward construction bounds. -/
theorem PhaseLaurent.finite_tests {κ : Type*} [Fintype κ] {n : ℕ}
    {F : κ → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : ∀ k, PhaseLaurent (F k)) {ε : ℝ} (hε : 0 < ε)
    (B : (j : ℕ) → (Fin j → ℤ) → ℤ) :
    ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
      (∀ j : Fin n, B j (fun i => L ⟨i.val, i.isLt.trans j.isLt⟩) < L j) ∧
      ∀ k, ‖(∫ z, F k z (fun i => L i • z) ∂phaseHaar) -
        (∫ z, ∫ y, F k z y ∂phaseProduct n ∂phaseHaar)‖ < ε := by
  obtain ⟨R,D,_hR,_hD,h⟩ := PhaseLaurent.finite_bounds hF hε
  refine ⟨fun j => phaseFrequencies R D B j,?_,?_,?_⟩
  · exact fun j => phaseFrequencies_pos R D B j
  · exact fun j => phaseFrequencies_lower R D B j
  · exact h _ (fun j => (phaseFrequencies_pos R D B j).le)
      (fun j => phaseFrequencies_gap R D B j)

end ThreeTorus
end
end

end OAI

namespace OAI

/-! Block tests, diagonal predictions, centering, and stability of finite-color models. -/

section

/-! Actual Laurent tests for source 04, using the fixed pre-block densities,
centering function and previous estimator. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma PhaseLaurent.coordinate {n : ℕ} (i : Fin n) :
    PhaseLaurent (fun (_ : UnitAddCircle) y => fourier 1 (y i)) := by
  simpa only [UnitAddTorus.mFourier_single] using
    PhaseLaurent.character (Pi.single i 1)

lemma PhaseLaurent.blockFactor {n : ℕ} {a : UnitAddCircle → ℂ}
    (ha : CircleBounded a) (ell : ℝ) (i : Fin n) :
    PhaseLaurent (fun z y => (blockFactor ell (a z) (y i) : ℂ)) := by
  have hZ := PhaseLaurent.coordinate i
  have ha' := PhaseLaurent.coeff (n := n) ha
  have hl := PhaseLaurent.coeff (n := n) (CircleBounded.const (ell : ℂ))
  have h1 := PhaseLaurent.coeff (n := n) (CircleBounded.const 1)
  simpa only [blockFactor_cast,blockFactorC,fourier_neg] using
    (h1.add ((hl.mul ha').mul hZ.conj)).add ((hl.mul ha'.conj).mul hZ)

lemma PhaseLaurent.blockProduct {n : ℕ} {a : UnitAddCircle → ℂ}
    (ha : CircleBounded a) (ell : ℝ) :
    PhaseLaurent (fun z y => (blockProduct n ell (a z) y : ℂ)) := by
  simpa only [ThreeTorus.blockProduct,Complex.ofReal_prod] using
    PhaseLaurent.prod Finset.univ (fun i _ => PhaseLaurent.blockFactor ha ell i)

lemma CircleBounded.neg {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    CircleBounded (fun z => -f z) := by
  simpa only [neg_one_mul] using (CircleBounded.const (-1)).mul hf

lemma CircleBounded.sub {f g : UnitAddCircle → ℂ} (hf : CircleBounded f)
    (hg : CircleBounded g) : CircleBounded (fun z => f z-g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma circleBounded_ofReal {f : UnitAddCircle → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ z, |f z| ≤ C) :
    CircleBounded (fun z => (f z : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp hf,C,hC,?_⟩
  intro z
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hB z

def blockTotal {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (z : UnitAddCircle) : ℝ :=
  ∑ r, p r z

def blockWeights {m : ℕ} (p : Fin m → UnitAddCircle → ℝ)
    (r : Fin m) (z : UnitAddCircle) : ℝ := p r z / blockTotal p z

def blockTagMean {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (z : UnitAddCircle) : ℂ := ∑ r, (blockWeights p r z : ℂ)*b r

lemma blockTotal_nonneg {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (z : UnitAddCircle) : 0 ≤ blockTotal p z :=
  Finset.sum_nonneg (fun r _ => hp r z)

lemma continuous_blockTotal {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) : Continuous (blockTotal p) := by
  exact continuous_finsetSum _ (fun r _ => hp r)

lemma blockWeights_bounds {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (r : Fin m) (z : UnitAddCircle) :
    0 ≤ blockWeights p r z ∧ blockWeights p r z ≤ 1 := by
  have htot := blockTotal_nonneg hp z
  have hr : p r z ≤ blockTotal p z :=
    Finset.single_le_sum (fun r _ => hp r z) (Finset.mem_univ r)
  refine ⟨div_nonneg (hp r z) htot,?_⟩
  by_cases h : blockTotal p z = 0
  · simp [blockWeights,h]
  · exact (div_le_one (lt_of_le_of_ne htot (Ne.symm h))).2 hr

lemma sum_blockWeights {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    {z : UnitAddCircle} (h : blockTotal p z ≠ 0) : ∑ r, blockWeights p r z = 1 := by
  simp only [blockWeights,← Finset.sum_div]
  exact div_self h

lemma circleBounded_blockWeights {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (r : Fin m) :
    CircleBounded (fun z => (blockWeights p r z : ℂ)) := by
  apply circleBounded_ofReal ((hc r).measurable.div (continuous_blockTotal hc).measurable)
    (by norm_num : (0:ℝ) ≤ 1)
  intro z
  change |blockWeights p r z| ≤ 1
  rw [abs_of_nonneg (blockWeights_bounds hp r z).1]
  exact (blockWeights_bounds hp r z).2

/-- The exact polynomial lower bound, not the non-polynomial square root. -/
def blockSqrtTest {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (q : UnitAddCircle → ℂ) (n : ℕ) (ell : ℝ)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) : ℝ :=
  let R := blockMixture (fun r => blockWeights p r z) (fun r => b r-q z) n ell y
  Real.sqrt (blockTotal p z) * (1+(R-1)/2-(R-1)^2)

def blockPhaseEstimator (q : UnitAddCircle → ℂ) (n : ℕ) (ell : ℝ)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) : ℂ :=
  q z+((n:ℂ)*(ell:ℂ))⁻¹*∑ i, fourier 1 (y i)

def blockErrorTest {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (q A : UnitAddCircle → ℂ) (k n : ℕ) (ell : ℝ)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) : ℝ :=
  ∑ r, p r z * blockProduct n ell (b r-q z) y *
    ‖A z+blockPhaseEstimator q n ell z y-((k:ℂ)+1)*b r‖^2

lemma phaseLaurent_blockMixture {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    {q : UnitAddCircle → ℂ} (hq : CircleBounded q) (ell : ℝ) :
    PhaseLaurent (fun z y => (blockMixture (fun r => blockWeights p r z)
      (fun r => b r-q z) n ell y : ℂ)) := by
  have hr (r : Fin m) := (PhaseLaurent.coeff (n := n) (circleBounded_blockWeights hp hc r)).mul
    (PhaseLaurent.blockProduct ((CircleBounded.const (b r)).sub hq) ell)
  simpa only [blockMixture,Complex.ofReal_sum,Complex.ofReal_mul] using
    PhaseLaurent.sum Finset.univ (fun r _ => hr r)

lemma phaseLaurent_blockSqrtTest {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    {q : UnitAddCircle → ℂ} (hq : CircleBounded q) (ell : ℝ) :
    PhaseLaurent (fun z y => (blockSqrtTest p b q n ell z y : ℂ)) := by
  have hR := phaseLaurent_blockMixture (n := n) hp hc b hq ell
  have h1 := PhaseLaurent.coeff (n := n) (CircleBounded.const 1)
  have hp' : CircleBounded (fun z => (Real.sqrt (blockTotal p z) : ℂ)) :=
    CircleBounded.continuous (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_blockTotal hc)))
  have hR1 := hR.sub h1
  have hhalf := PhaseLaurent.coeff (n := n) (CircleBounded.const (1/2))
  convert (PhaseLaurent.coeff hp').mul ((h1.add (hR1.mul hhalf)).sub (hR1.mul hR1)) using 1
  ext z y
  simp only [blockSqrtTest,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

lemma phaseLaurent_blockPhaseEstimator {n : ℕ} {q : UnitAddCircle → ℂ}
    (hq : CircleBounded q) (ell : ℝ) : PhaseLaurent (blockPhaseEstimator q n ell) := by
  exact (PhaseLaurent.coeff hq).add
    ((PhaseLaurent.coeff (CircleBounded.const (((n:ℂ)*(ell:ℂ))⁻¹))).mul
      (PhaseLaurent.sum Finset.univ (fun i _ => PhaseLaurent.coordinate i)))

lemma phaseLaurent_blockErrorTest {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {q A : UnitAddCircle → ℂ}
    (hq : CircleBounded q) (hA : CircleBounded A) (k : ℕ) (ell : ℝ) :
    PhaseLaurent (fun z y => (blockErrorTest p b q A k n ell z y : ℂ)) := by
  have hr (r : Fin m) :=
    ((PhaseLaurent.coeff (n := n) (CircleBounded.continuous
      (Complex.continuous_ofReal.comp (hc r)))).mul
      (PhaseLaurent.blockProduct ((CircleBounded.const (b r)).sub hq) ell)).mul
      (((PhaseLaurent.coeff hA).add (phaseLaurent_blockPhaseEstimator hq ell)).sub
        (PhaseLaurent.coeff (CircleBounded.const (((k:ℂ)+1)*b r)))).norm_sq
  simpa only [blockErrorTest,Complex.ofReal_sum,Complex.ofReal_mul,Function.comp_apply] using
    PhaseLaurent.sum Finset.univ (fun r _ => hr r)

end ThreeTorus
end
end

section

/-! Transfer of the two actual block tests to a common temporal diagonal. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma CircleBounded.sum {ι : Type*} (S : Finset ι)
    {f : ι → UnitAddCircle → ℂ} (hf : ∀ i ∈ S, CircleBounded (f i)) :
    CircleBounded (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using CircleBounded.const 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma PhaseLaurent.diagonal_bounded {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) (L : Fin n → ℤ) :
    CircleBounded (fun z => F z (fun i => L i • z)) := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  let _ := fi
  simp only [hF,phaseTest]
  apply CircleBounded.sum
  intro i _
  apply (hc i).mul (CircleBounded.continuous ?_)
  exact (UnitAddTorus.mFourier (ν i)).continuous.comp (by fun_prop)

lemma integral_phaseTest_pointwise {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ) (z : UnitAddCircle) :
    (∫ y, phaseTest c ν z y ∂phaseProduct n) =
      ∑ i, if ν i = 0 then c i z else 0 := by
  classical
  have hm (i : ι) : Integrable (UnitAddTorus.mFourier (ν i)) (phaseProduct n) :=
    (UnitAddTorus.mFourier (ν i)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [phaseTest]
  rw [integral_finsetSum _ (fun i _ => (hm i).const_mul (c i z))]
  simp_rw [integral_const_mul]
  have hν (i : ι) : (∫ y, UnitAddTorus.mFourier (ν i) y ∂phaseProduct n) =
      if ν i = 0 then 1 else 0 := by
    simpa only using! phase_integral_mFourier (ν i)
  simp_rw [hν]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma PhaseLaurent.independent_bounded {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) :
    CircleBounded (fun z => ∫ y, F z y ∂phaseProduct n) := by
  classical
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  let _ := fi
  simp only [hF,integral_phaseTest_pointwise]
  apply CircleBounded.sum
  intro i _
  split_ifs
  · exact hc i
  · exact CircleBounded.const 0

lemma PhaseLaurent.diagonal_integrable_real {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℝ}
    (hF : PhaseLaurent (fun z y => (F z y : ℂ))) (L : Fin n → ℤ) :
    Integrable (fun z => F z (fun i => L i • z)) phaseHaar := by
  simpa only [RCLike.ofReal_re] using! (hF.diagonal_bounded L).integrable.re

lemma PhaseLaurent.independent_integrable_real {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℝ}
    (hF : PhaseLaurent (fun z y => (F z y : ℂ))) :
    Integrable (fun z => ∫ y, F z y ∂phaseProduct n) phaseHaar := by
  simpa only [integral_complex_ofReal,RCLike.ofReal_re] using! hF.independent_bounded.integrable.re

lemma blockMixture_polynomial_integral {m n : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ)
    (ell : ℝ) (ht : ∑ r, t r = 1) :
    (∫ y, 1+(blockMixture t a n ell y-1)/2-
      (blockMixture t a n ell y-1)^2 ∂phaseProduct n) =
      1-(∫ y, (blockMixture t a n ell y-1)^2 ∂phaseProduct n) := by
  have hc := continuous_blockMixture t a n ell
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := phaseProduct n)
  have hiv := ((hc.sub (continuous_const (y := (1:ℝ)))).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := phaseProduct n)
  rw [integral_sub (f := fun y => 1+(blockMixture t a n ell y-1)/2)
    (g := fun y => (blockMixture t a n ell y-1)^2) ((integrable_const (1:ℝ)).add
    ((hi.sub (integrable_const (1:ℝ))).div_const 2)) hiv,
    integral_add (f := fun _ => (1:ℝ)) (g := fun y => (blockMixture t a n ell y-1)/2)
    (integrable_const (1:ℝ)) ((hi.sub (integrable_const (1:ℝ))).div_const 2),
    integral_div,integral_sub (f := blockMixture t a n ell) (g := fun _ => (1:ℝ))
    hi (integrable_const (1:ℝ)),integral_blockMixture,ht]
  simp

lemma blockTagMean_centered {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (b : Fin m → ℂ) (q : UnitAddCircle → ℂ) {z : UnitAddCircle}
    (h : blockTotal p z ≠ 0) :
    (∑ r, (blockWeights p r z : ℂ)*(b r-q z)) = blockTagMean p b z-q z := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,blockTagMean]
  have hs : (∑ r, (blockWeights p r z : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,sum_blockWeights h]
    rfl
  rw [hs,one_mul]

lemma blockSqrtTest_independent_bound {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (b : Fin m → ℂ) (q : UnitAddCircle → ℂ)
    (ha : ∀ r z, ‖b r-q z‖ ≤ 3) {ell delta : ℝ}
    (hd : 0 ≤ delta) (hn : (n:ℝ)*ell^2 ≤ delta) (z : UnitAddCircle) :
    Real.sqrt (blockTotal p z) * (1-2*delta*‖blockTagMean p b z-q z‖^2-
      162*Real.exp (18*delta)*delta^2) ≤
      ∫ y, blockSqrtTest p b q n ell z y ∂phaseProduct n := by
  simp only [blockSqrtTest]
  rw [integral_const_mul]
  by_cases hz : blockTotal p z = 0
  · simp [hz]
  rw [blockMixture_polynomial_integral _ _ ell (sum_blockWeights hz)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h := blockMixture_variance_bound (n := n) (fun r => blockWeights p r z)
    (fun r => b r-q z) (fun r => (blockWeights_bounds hp r z).1)
    (sum_blockWeights hz) (fun r => ha r z) hd hn
  rw [blockTagMean_centered b q hz] at h
  linarith

lemma blockPhaseEstimator_noise {n : ℕ} (q : UnitAddCircle → ℂ) (ell : ℝ)
    (b : ℂ) (hn : n ≠ 0) (he : ell ≠ 0) (z : UnitAddCircle)
    (y : Fin n → UnitAddCircle) :
    blockPhaseEstimator q n ell z y = b+blockEstimatorNoise n ell (b-q z) y := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have he' : (ell:ℂ) ≠ 0 := by exact_mod_cast he
  simp only [blockPhaseEstimator,blockEstimatorNoise,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

lemma blockErrorTest_independent_exact {m n : ℕ} (p : Fin m → UnitAddCircle → ℝ)
    (b : Fin m → ℂ) (q A : UnitAddCircle → ℂ) (k : ℕ) (ell : ℝ)
    (hn : n ≠ 0) (he : ell ≠ 0) (z : UnitAddCircle) :
    (∫ y, blockErrorTest p b q A k n ell z y ∂phaseProduct n) =
      ∑ r, p r z * (‖A z-(k:ℂ)*b r‖^2+
        (1-ell^2*‖b r-q z‖^2)/((n:ℝ)*ell^2)) := by
  simp only [blockErrorTest]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro r _
    simp_rw [mul_assoc,integral_const_mul,blockPhaseEstimator_noise q ell (b r) hn he]
    have heq (y : Fin n → UnitAddCircle) :
        A z+(b r+blockEstimatorNoise n ell (b r-q z) y)-((k:ℂ)+1)*b r =
          (A z-(k:ℂ)*b r)+blockEstimatorNoise n ell (b r-q z) y := by ring
    simp_rw [heq]
    rw [block_estimator_previous_error ell (b r-q z) (A z-(k:ℂ)*b r) hn he]
  · intro r _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply Continuous.mul
    · exact continuous_const.mul (continuous_blockProduct n ell (b r-q z))
    · apply Continuous.pow
      apply Continuous.norm
      unfold blockPhaseEstimator
      fun_prop

lemma CircleBounded.norm_sq {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    CircleBounded (fun z => (‖f z‖^2:ℝ)) := by
  simpa only [Complex.mul_conj',Complex.ofReal_pow] using hf.mul hf.conj

lemma integrable_real_of_circleBounded {f : UnitAddCircle → ℝ}
    (hf : CircleBounded (fun z => (f z : ℂ))) : Integrable f phaseHaar := by
  simpa only [RCLike.ofReal_re] using! hf.integrable.re

lemma circleBounded_blockTagMean {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) :
    CircleBounded (blockTagMean p b) :=
  CircleBounded.sum Finset.univ (fun r _ =>
    (circleBounded_blockWeights hp hc r).mul (CircleBounded.const (b r)))

lemma integral_sqrt_le_sqrt_two {p : UnitAddCircle → ℝ}
    (hp : Continuous p) (hp0 : ∀ z, 0 ≤ p z) (hmass : (∫ z, p z ∂phaseHaar) ≤ 2) :
    (∫ z, Real.sqrt (p z) ∂phaseHaar) ≤ Real.sqrt 2 := by
  let sIntegral := ∫ z, Real.sqrt (p z) ∂phaseHaar
  have hs := Real.continuous_sqrt.comp hp
  have hi := hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := phaseHaar)
  have his := hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := phaseHaar)
  have hnon := integral_nonneg (μ := phaseHaar)
    (f := fun z : UnitAddCircle => (Real.sqrt (p z)-sIntegral)^2)
    (fun z => sq_nonneg (Real.sqrt (p z)-sIntegral))
  have heq (z : UnitAddCircle) : (Real.sqrt (p z)-sIntegral)^2 = p z-2*sIntegral*Real.sqrt (p z)+sIntegral^2 := by
    nlinarith [Real.sq_sqrt (hp0 z)]
  simp_rw [heq] at hnon
  erw [integral_add (hi.sub (his.const_mul (2*sIntegral))) (integrable_const _),
    integral_sub hi (his.const_mul (2*sIntegral)),integral_const_mul] at hnon
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hnon
  have hI : 0 ≤ sIntegral := integral_nonneg (fun z => Real.sqrt_nonneg (p z))
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp2 := Real.sqrt_nonneg (2:ℝ)
  change sIntegral ≤ Real.sqrt 2
  change 0 ≤ (∫ z, p z ∂phaseHaar)-2*sIntegral*sIntegral+sIntegral^2 at hnon
  nlinarith

lemma blockSqrtTest_integral_bound {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    {q : UnitAddCircle → ℂ} (hq : CircleBounded q) (ha : ∀ r z, ‖b r-q z‖ ≤ 3)
    {ell delta : ℝ} (hd : 0 ≤ delta) (hd1 : delta ≤ 1/100)
    (hn : (n:ℝ)*ell^2 ≤ delta) (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2 ∂phaseHaar) ≤ delta) :
    (∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar)-300*delta^2 ≤
      ∫ z, ∫ y, blockSqrtTest p b q n ell z y ∂phaseProduct n ∂phaseHaar := by
  let C := 162*Real.exp (18*delta)*delta^2
  have hs : CircleBounded (fun z => (Real.sqrt (blockTotal p z):ℂ)) :=
    CircleBounded.continuous (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_blockTotal hc)))
  have he : CircleBounded (fun z =>
      ((Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_mul] using
      hs.mul ((circleBounded_blockTagMean hp hc b).sub hq).norm_sq
  have his := integrable_real_of_circleBounded hs
  have hie := integrable_real_of_circleBounded he
  have hilower := (his.sub (hie.const_mul (2*delta))).sub (his.const_mul C)
  have hiP := (phaseLaurent_blockSqrtTest (n := n) hp hc b hq ell).independent_integrable_real
  have hbound := integral_mono hilower hiP (fun z => ?_)
  · simp only [Pi.sub_apply] at hbound
    erw [integral_sub (his.sub (hie.const_mul (2*delta))) (his.const_mul C),
      integral_sub his (hie.const_mul (2*delta)),integral_const_mul,integral_const_mul] at hbound
    have hfirst := mul_le_mul_of_nonneg_left hcenter (by positivity : 0 ≤ 2*delta)
    have hmass' := integral_sqrt_le_sqrt_two (continuous_blockTotal hc)
      (blockTotal_nonneg hp) hmass
    have hsecond := mul_le_mul_of_nonneg_left hmass' (by dsimp [C]; positivity : 0 ≤ C)
    have hconstant := block_hellinger_numerical_constant hd hd1
    dsimp [C] at hbound hsecond
    nlinarith
  · dsimp only [Pi.sub_apply]
    dsimp [C]
    nlinarith only [blockSqrtTest_independent_bound hp b q ha hd hn z]

def blockPreviousError {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (A : UnitAddCircle → ℂ) (k : ℕ) (z : UnitAddCircle) : ℝ :=
  ∑ r, p r z*‖A z-(k:ℂ)*b r‖^2

lemma integrable_blockPreviousError {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {A : UnitAddCircle → ℂ}
    (hA : CircleBounded A) (k : ℕ) : Integrable (blockPreviousError p b A k) phaseHaar := by
  apply integrable_real_of_circleBounded
  have hr (r : Fin m) := (CircleBounded.continuous (Complex.continuous_ofReal.comp (hc r))).mul
    (hA.sub (CircleBounded.const ((k:ℂ)*b r))).norm_sq
  simpa only [blockPreviousError,Complex.ofReal_sum,Complex.ofReal_mul,Function.comp_apply] using
    CircleBounded.sum Finset.univ (fun r _ => hr r)

lemma blockErrorTest_integral_bound {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    {q A : UnitAddCircle → ℂ} (hq : CircleBounded q) (hA : CircleBounded A) (k : ℕ)
    {ell delta : ℝ} (hd : 0 < delta) (hn : delta/2 ≤ (n:ℝ)*ell^2)
    (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2) :
    (∫ z, ∫ y, blockErrorTest p b q A k n ell z y ∂phaseProduct n ∂phaseHaar) ≤
      (∫ z, blockPreviousError p b A k z ∂phaseHaar)+4/delta := by
  have hn0 : n ≠ 0 := by intro h; simp only [h,Nat.cast_zero,zero_mul] at hn; linarith
  have he0 : ell ≠ 0 := by intro h; simp only [h,zero_pow (by norm_num : 2 ≠ 0),mul_zero] at hn; linarith
  have bound (z : UnitAddCircle) :
      (∫ y, blockErrorTest p b q A k n ell z y ∂phaseProduct n) ≤
        blockPreviousError p b A k z+blockTotal p z*(2/delta) := by
    rw [blockErrorTest_independent_exact p b q A k ell hn0 he0 z]
    simp only [blockPreviousError,blockTotal,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    have h := mul_le_mul_of_nonneg_left
      (block_estimator_variance_bound (b r-q z) hd hn) (hp r z)
    nlinarith
  have hiP := (phaseLaurent_blockErrorTest (n := n) hc b hq hA k ell).independent_integrable_real
  have hiE := integrable_blockPreviousError hc b hA k
  have hit := (continuous_blockTotal hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := phaseHaar)
  have h := integral_mono hiP (hiE.add (hit.mul_const (2/delta))) bound
  simp only [Pi.add_apply] at h
  erw [integral_add hiE (hit.mul_const (2/delta)),integral_mul_const] at h
  have hm := mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ 2/delta)
  have heq : (2:ℝ)*(2/delta) = 4/delta := by ring
  linarith

end ThreeTorus
end
end

section

/-! Exact finite-frequency model step for source 04.  Both phase tests are
selected simultaneously from the actual pre-block data; no probability law
for the whole diagonal is assumed. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

def blockModelDensity {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (q : UnitAddCircle → ℂ) (n : ℕ) (ell : ℝ)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) : ℝ :=
  ∑ r, p r z*blockProduct n ell (b r-q z) y

lemma blockTotal_mul_blockWeights {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (r : Fin m) (z : UnitAddCircle) :
    blockTotal p z*blockWeights p r z = p r z := by
  have hr : p r z ≤ blockTotal p z :=
    Finset.single_le_sum (fun r _ => hp r z) (Finset.mem_univ r)
  by_cases ht : blockTotal p z = 0
  · have hz : p r z = 0 := le_antisymm (ht ▸ hr) (hp r z)
    simp [ht,hz]
  · dsimp [blockWeights]
    field_simp

lemma blockModelDensity_eq {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (b : Fin m → ℂ) (q : UnitAddCircle → ℂ)
    (ell : ℝ) (z : UnitAddCircle) (y : Fin n → UnitAddCircle) :
    blockModelDensity p b q n ell z y = blockTotal p z *
      blockMixture (fun r => blockWeights p r z) (fun r => b r-q z) n ell y := by
  simp only [blockModelDensity,blockMixture,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_assoc,blockTotal_mul_blockWeights hp r z]

lemma blockSqrtTest_le_model_sqrt {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (b : Fin m → ℂ) (q : UnitAddCircle → ℂ)
    (ha : ∀ r z, ‖b r-q z‖ ≤ 3) {ell : ℝ} (hell : 0 ≤ ell) (hs : 6*ell ≤ 1)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) :
    blockSqrtTest p b q n ell z y ≤ Real.sqrt (blockModelDensity p b q n ell z y) := by
  rw [blockModelDensity_eq hp b q ell z y,Real.sqrt_mul (blockTotal_nonneg hp z)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply square_root_polynomial_bound
  exact blockMixture_nonneg (fun r => blockWeights p r z) (fun r => b r-q z)
    hell (fun r => (blockWeights_bounds hp r z).1) (fun r => by nlinarith [ha r z]) y

lemma continuous_blockModel_diagonal {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {q : UnitAddCircle → ℂ}
    (hq : Continuous q) (ell : ℝ) (L : Fin n → ℤ) :
    Continuous (fun z => blockModelDensity p b q n ell z (fun i => L i • z)) := by
  unfold blockModelDensity blockProduct blockFactor
  fun_prop

/-- The exact Hellinger and previous-estimator estimates of source 04 on
one common actual diagonal, with arbitrary successive geometric lower bounds.
This is the analytic model step, not the geometric prediction proposition. -/
theorem block_model_diagonal {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    (hb : ∀ r, ‖b r‖ ≤ 1) {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqB : ∀ z, ‖q z‖ ≤ 2) (hA : CircleBounded A) (k : ℕ)
    {ell delta eta : ℝ} (hell : 0 < ell) (hs : 6*ell ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1/100)
    (hn0 : delta/2 ≤ (n:ℝ)*ell^2) (hn1 : (n:ℝ)*ell^2 ≤ delta)
    (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2 ∂phaseHaar) ≤ delta)
    (heta : 0 < eta) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) :
    ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
      (∀ j : Fin n, B j (fun i => L ⟨i.val, i.isLt.trans j.isLt⟩) < L j) ∧
      ((∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar)-300*delta^2-eta ≤
        ∫ z, Real.sqrt (blockModelDensity p b q n ell z (fun i => L i • z)) ∂phaseHaar) ∧
      ((∫ z, blockErrorTest p b q A k n ell z (fun i => L i • z) ∂phaseHaar) ≤
        (∫ z, blockPreviousError p b A k z ∂phaseHaar)+4/delta+eta) := by
  have hqb := CircleBounded.continuous hq
  have ha (r : Fin m) (z : UnitAddCircle) : ‖b r-q z‖ ≤ 3 := by
    calc
      _ ≤ ‖b r‖+‖q z‖ := norm_sub_le _ _
      _ ≤ 1+2 := add_le_add (hb r) (hqB z)
      _ = 3 := by norm_num
  let F : Bool → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ := fun t z y =>
    if t then (blockErrorTest p b q A k n ell z y : ℂ) else (blockSqrtTest p b q n ell z y : ℂ)
  have hF (t : Bool) : PhaseLaurent (F t) := by
    cases t with
    | false => exact phaseLaurent_blockSqrtTest hp hc b hqb ell
    | true => exact phaseLaurent_blockErrorTest hc b hqb hA k ell
  obtain ⟨L,hL,hB,htest⟩ := PhaseLaurent.finite_tests hF heta B
  have hS : |(∫ z, blockSqrtTest p b q n ell z (fun i => L i • z) ∂phaseHaar)-
      (∫ z, ∫ y, blockSqrtTest p b q n ell z y ∂phaseProduct n ∂phaseHaar)| < eta := by
    have h := htest false
    change ‖(∫ z, (blockSqrtTest p b q n ell z (fun i => L i • z):ℂ) ∂phaseHaar)-
      (∫ z, ∫ y, (blockSqrtTest p b q n ell z y:ℂ) ∂phaseProduct n ∂phaseHaar)‖ < eta at h
    simpa only [integral_complex_ofReal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h
  have hE : |(∫ z, blockErrorTest p b q A k n ell z (fun i => L i • z) ∂phaseHaar)-
      (∫ z, ∫ y, blockErrorTest p b q A k n ell z y ∂phaseProduct n ∂phaseHaar)| < eta := by
    have h := htest true
    change ‖(∫ z, (blockErrorTest p b q A k n ell z (fun i => L i • z):ℂ) ∂phaseHaar)-
      (∫ z, ∫ y, (blockErrorTest p b q A k n ell z y:ℂ) ∂phaseProduct n ∂phaseHaar)‖ < eta at h
    simpa only [integral_complex_ofReal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h
  refine ⟨L,hL,hB,?_,?_⟩
  · have his := (phaseLaurent_blockSqrtTest (n := n) hp hc b hqb ell).diagonal_integrable_real L
    have him := (Real.continuous_sqrt.comp (continuous_blockModel_diagonal hc b hq ell L)).integrable_of_hasCompactSupport
       (HasCompactSupport.of_compactSpace _) (μ := phaseHaar)
    have hm := integral_mono his him (fun z => blockSqrtTest_le_model_sqrt hp b q ha hell.le hs z _)
    dsimp only [Function.comp_def] at hm
    have hpS := blockSqrtTest_integral_bound (n := n) hp hc b hqb ha hd.le hd1 hn1 hmass hcenter
    have hlow := (abs_lt.mp hS).1
    linarith
  · have hpE := blockErrorTest_integral_bound (n := n) hp hc b hqb hA k hd hn0 hmass
    have hhigh := (abs_lt.mp hE).2
    linarith

end ThreeTorus
end
end

section

/-! Explicit smooth centering of the actual pre-block tag field.  Positive
regularization avoids any regularity assumption on the quotient at its zero set. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus



end ThreeTorus
end
end

section

/-! Quantitative passage from the fixed pre-block model to actual color
 densities, source 04:239--286 and 409--437. No geometric approximation oracle
 is introduced: these are deterministic L1 stability estimates. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

def colorL1Distance {m : ℕ} (p g : Fin m → UnitAddCircle → ℝ) : ℝ :=
  ∑ r, ∫ z, |p r z-g r z| ∂phaseHaar

lemma colorL1Distance_nonneg {m : ℕ} (p g : Fin m → UnitAddCircle → ℝ) :
    0 ≤ colorL1Distance p g :=
  Finset.sum_nonneg (fun _r _ => integral_nonneg (fun _ => abs_nonneg _))

lemma continuous_circle_integrable {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    Integrable f phaseHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_sqrt_le_sqrt_integral {p : UnitAddCircle → ℝ}
    (hp : Continuous p) (hp0 : ∀ z, 0 ≤ p z) :
    (∫ z, Real.sqrt (p z) ∂phaseHaar) ≤ Real.sqrt (∫ z, p z ∂phaseHaar) := by
  let sIntegral := ∫ z, Real.sqrt (p z) ∂phaseHaar
  have hi := continuous_circle_integrable hp
  have his := continuous_circle_integrable (Real.continuous_sqrt.comp hp)
  have hnon := integral_nonneg (μ := phaseHaar)
    (f := fun z : UnitAddCircle => (Real.sqrt (p z)-sIntegral)^2)
    (fun z => sq_nonneg (Real.sqrt (p z)-sIntegral))
  have heq (z : UnitAddCircle) : (Real.sqrt (p z)-sIntegral)^2 =
      p z-2*sIntegral*Real.sqrt (p z)+sIntegral^2 := by
    nlinarith [Real.sq_sqrt (hp0 z)]
  simp_rw [heq] at hnon
  erw [integral_add (hi.sub (his.const_mul (2*sIntegral))) (integrable_const _),
    integral_sub hi (his.const_mul (2*sIntegral)),integral_const_mul] at hnon
  simp only [integral_const,probReal_univ,one_smul] at hnon
  have hm : 0 ≤ ∫ z, p z ∂phaseHaar := integral_nonneg hp0
  have hs := Real.sqrt_nonneg (∫ z, p z ∂phaseHaar)
  have hsq := Real.sq_sqrt hm
  change sIntegral ≤ _
  change 0 ≤ (∫ z, p z ∂phaseHaar)-2*sIntegral*sIntegral+sIntegral^2 at hnon
  nlinarith

lemma sqrt_le_sqrt_add_sqrt_error {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hab : a-b ≤ e) : Real.sqrt a ≤ Real.sqrt b+Real.sqrt e := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hse := Real.sq_sqrt he
  have hna := Real.sqrt_nonneg a
  have hnb := Real.sqrt_nonneg b
  have hne := Real.sqrt_nonneg e
  nlinarith [mul_nonneg hnb hne]

/-- Total Hellinger loss is bounded by the square root of total color L1 loss. -/
theorem color_hellinger_stability {m : ℕ} {p g : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hg : ∀ r z, 0 ≤ g r z)
    (hcp : ∀ r, Continuous (p r)) (hcg : ∀ r, Continuous (g r)) :
    (∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar) ≤
      (∫ z, Real.sqrt (blockTotal g z) ∂phaseHaar)+Real.sqrt (colorL1Distance p g) := by
  let E : UnitAddCircle → ℝ := fun z => ∑ r, |p r z-g r z|
  have hE : Continuous E := by unfold E; fun_prop
  have hE0 : ∀ z, 0 ≤ E z := fun z => Finset.sum_nonneg (fun r _ => abs_nonneg _)
  have hEt : (∫ z, E z ∂phaseHaar) = colorL1Distance p g := by
    exact integral_finsetSum _ (fun r _ => continuous_circle_integrable ((hcp r).sub (hcg r)).abs)
  have hi := integral_mono
    (continuous_circle_integrable (Real.continuous_sqrt.comp (continuous_blockTotal hcp)))
    ((continuous_circle_integrable (Real.continuous_sqrt.comp (continuous_blockTotal hcg))).add
      (continuous_circle_integrable (Real.continuous_sqrt.comp hE)))
    (fun z => sqrt_le_sqrt_add_sqrt_error (blockTotal_nonneg hp z)
      (blockTotal_nonneg hg z) (hE0 z) (by
        unfold blockTotal
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum (fun r _ => le_abs_self _)))
  erw [integral_add
    (continuous_circle_integrable (Real.continuous_sqrt.comp (continuous_blockTotal hcg)))
    (continuous_circle_integrable (Real.continuous_sqrt.comp hE))] at hi
  have hsq := integral_sqrt_le_sqrt_integral hE hE0
  rw [hEt] at hsq
  dsimp only [Function.comp_def] at hi
  linarith

/-- Bounded weights transfer the model prediction integral to actual densities. -/
theorem color_weighted_stability {m : ℕ} {p g w : Fin m → UnitAddCircle → ℝ}
    (hcp : ∀ r, Continuous (p r)) (hcg : ∀ r, Continuous (g r))
    (hcw : ∀ r, Continuous (w r)) {W : ℝ}
    (hw : ∀ r z, 0 ≤ w r z ∧ w r z ≤ W) :
    (∑ r, ∫ z, g r z*w r z ∂phaseHaar) ≤
      (∑ r, ∫ z, p r z*w r z ∂phaseHaar)+W*colorL1Distance p g := by
  have h (r : Fin m) : (∫ z, g r z*w r z ∂phaseHaar) ≤
      (∫ z, p r z*w r z ∂phaseHaar)+W*(∫ z, |p r z-g r z| ∂phaseHaar) := by
    have hpoint (z : UnitAddCircle) : g r z*w r z ≤
        p r z*w r z+W*|p r z-g r z| := by
      have h1 : (g r z-p r z)*w r z ≤ |p r z-g r z| * w r z := by
        apply mul_le_mul_of_nonneg_right _ (hw r z).1
        simpa only [abs_sub_comm] using le_abs_self (g r z-p r z)
      have h2 := mul_le_mul_of_nonneg_left (hw r z).2 (abs_nonneg (p r z-g r z))
      nlinarith
    have hi := integral_mono (continuous_circle_integrable ((hcg r).mul (hcw r)))
      (continuous_circle_integrable (((hcp r).mul (hcw r)).add
        (continuous_const.mul (((hcp r).sub (hcg r)).abs)))) hpoint
    erw [integral_add (continuous_circle_integrable ((hcp r).mul (hcw r)))
      (continuous_circle_integrable (continuous_const.mul (((hcp r).sub (hcg r)).abs))),
      integral_const_mul] at hi
    exact hi
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => h r)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,colorL1Distance] using hs


end ThreeTorus
end
end

end OAI

namespace OAI

/-! Block transfer, cofinal frequency trees, color-density products, finite iteration, and actual anchored blocks. -/

section

/-! Uniform-in-frequency estimator bounds and the correct parameter order for
transferring both block tests to actual densities. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

def blockModelColors {m n : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (q : UnitAddCircle → ℂ) (ell : ℝ) (L : Fin n → ℤ) : Fin m → UnitAddCircle → ℝ :=
  fun r z => p r z*blockProduct n ell (b r-q z) (fun i => L i • z)

def blockDiagonalEstimator {n : ℕ} (q : UnitAddCircle → ℂ) (ell : ℝ)
    (L : Fin n → ℤ) (z : UnitAddCircle) : ℂ :=
  blockPhaseEstimator q n ell z (fun i => L i • z)

lemma continuous_blockPhaseEstimator_diagonal {n : ℕ} {q : UnitAddCircle → ℂ}
    (hq : Continuous q) (ell : ℝ) (L : Fin n → ℤ) :
    Continuous (blockDiagonalEstimator q ell L) := by
  unfold blockDiagonalEstimator blockPhaseEstimator
  fun_prop

lemma continuous_blockModelColors {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {q : UnitAddCircle → ℂ}
    (hq : Continuous q) (ell : ℝ) (L : Fin n → ℤ) (r : Fin m) :
    Continuous (blockModelColors p b q ell L r) := by
  unfold blockModelColors blockProduct blockFactor
  fun_prop

lemma blockModelColors_nonneg {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1)
    {q : UnitAddCircle → ℂ} (hq : ∀ z, ‖q z‖ ≤ 2) {ell : ℝ} (he : 0 ≤ ell)
    (hes : 6*ell ≤ 1) (L : Fin n → ℤ) (r : Fin m) (z : UnitAddCircle) :
    0 ≤ blockModelColors p b q ell L r z := by
  apply mul_nonneg (hp r z)
  apply blockProduct_nonneg n he (b r-q z) _ (fun i => L i • z)
  calc
    2*ell*‖b r-q z‖ ≤ 2*ell*(1+2) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hb r) (hq z))
    _ ≤ 1 := by linarith

lemma blockPhaseEstimator_norm {n : ℕ} (hn : 0 < n) {ell : ℝ} (he : 0 < ell)
    {q : UnitAddCircle → ℂ} (hq : ∀ z, ‖q z‖ ≤ 2)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) :
    ‖blockPhaseEstimator q n ell z y‖ ≤ 2+1/ell := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsum : ‖∑ i, fourier 1 (y i)‖ ≤ (n:ℝ) := by
    calc
      _ ≤ ∑ i, ‖fourier 1 (y i)‖ := norm_sum_le _ _
      _ = n := by simp only [fourier_apply, Circle.norm_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hi : ‖((n:ℂ)*(ell:ℂ))⁻¹‖ = ((n:ℝ)*ell)⁻¹ := by
    rw [norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  calc
    _ ≤ ‖q z‖+‖((n:ℂ)*(ell:ℂ))⁻¹*∑ i, fourier 1 (y i)‖ := norm_add_le _ _
    _ ≤ 2+((n:ℝ)*ell)⁻¹*(n:ℝ) := by
      rw [norm_mul,hi]
      exact add_le_add (hq z) (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (mul_nonneg hnR.le he.le)))
    _ = 2+1/ell := by field_simp

lemma block_estimator_weight_bound {m n : ℕ} (hn : 0 < n) {ell : ℝ} (he : 0 < ell)
    {q A : UnitAddCircle → ℂ} (hq : ∀ z, ‖q z‖ ≤ 2) {C : ℝ}
    (hA : ∀ z, ‖A z‖ ≤ C) {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1)
    (k : ℕ) (L : Fin n → ℤ) (r : Fin m) (z : UnitAddCircle) :
    ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖^2 ≤
      (C+2+1/ell+(k:ℝ)+1)^2 := by
  have hk : ‖((k:ℂ)+1)*b r‖ ≤ (k:ℝ)+1 := by
    rw [norm_mul]
    have heq : (k:ℂ)+1 = ((k:ℝ)+1:ℝ) := by push_cast; rfl
    rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    simpa using mul_le_mul_of_nonneg_left (hb r) (show 0 ≤ (k:ℝ)+1 by positivity)
  have hnorm : ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖ ≤
      C+2+1/ell+(k:ℝ)+1 := by
    calc
      _ ≤ ‖A z+blockDiagonalEstimator q ell L z‖+‖((k:ℂ)+1)*b r‖ := norm_sub_le _ _
      _ ≤ ‖A z‖+‖blockDiagonalEstimator q ell L z‖+‖((k:ℂ)+1)*b r‖ := by gcongr; exact norm_add_le _ _
      _ ≤ C+(2+1/ell)+((k:ℝ)+1) := add_le_add
        (add_le_add (hA z) (blockPhaseEstimator_norm hn he hq z _)) hk
      _ = _ := by ring
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

lemma integral_blockErrorTest_diagonal {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {q A : UnitAddCircle → ℂ}
    (hq : Continuous q) (hA : Continuous A) (k : ℕ) (ell : ℝ) (L : Fin n → ℤ) :
    (∫ z, blockErrorTest p b q A k n ell z (fun i => L i • z) ∂phaseHaar) =
    ∑ r, ∫ z, blockModelColors p b q ell L r z*
      ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖^2 ∂phaseHaar := by
  apply integral_finsetSum
  intro r _
  apply continuous_circle_integrable
  exact (continuous_blockModelColors hp b hq ell L r).mul
    (((hA.add (continuous_blockPhaseEstimator_diagonal hq ell L)).sub continuous_const).norm.pow 2)

/-- The analytic tolerance is fixed before all diagonal frequency choices.
The conclusion applies to any actual nonnegative continuous densities with
that total color error. It makes no assertion that geometry realizes them. -/
theorem block_diagonal_transfer {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    (hb : ∀ r, ‖b r‖ ≤ 1) {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqB : ∀ z, ‖q z‖ ≤ 2) (hA : Continuous A) (k : ℕ)
    {ell delta nu : ℝ} (hell : 0 < ell) (hs : 6*ell ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1/100)
    (hn0 : delta/2 ≤ (n:ℝ)*ell^2) (hn1 : (n:ℝ)*ell^2 ≤ delta)
    (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2 ∂phaseHaar) ≤ delta)
    (hnu : 0 < nu) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ B : (j : ℕ) → (Fin j → ℤ) → ℤ,
      ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
        (∀ j : Fin n, B j (fun i => L ⟨i.val, i.isLt.trans j.isLt⟩) < L j) ∧
        ∀ g : Fin m → UnitAddCircle → ℝ,
          (∀ r, Continuous (g r)) → (∀ r z, 0 ≤ g r z) →
          colorL1Distance (blockModelColors p b q ell L) g ≤ e0 →
          ((∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar)-300*delta^2-nu ≤
             ∫ z, Real.sqrt (blockTotal g z) ∂phaseHaar) ∧
          ((∑ r, ∫ z, g r z*
              ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖^2 ∂phaseHaar) ≤
            (∫ z, blockPreviousError p b A k z ∂phaseHaar)+4/delta+nu) := by
  have hn : 0 < n := by
    by_contra hh
    have hz : n = 0 := Nat.eq_zero_of_not_pos hh
    simp only [hz,Nat.cast_zero,zero_mul] at hn0
    linarith
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  have hAb : ∀ z, ‖A z‖ ≤ C := fun z => hC z (mem_univ z)
  let W : ℝ := (C+2+1/ell+(k:ℝ)+1)^2
  have hW : 0 ≤ W := sq_nonneg _
  let e0 : ℝ := min ((nu/2)^2) ((nu/2)/(W+1))
  have he0 : 0 < e0 := lt_min (sq_pos_of_pos (by linarith))
    (div_pos (by linarith) (by linarith))
  refine ⟨e0,he0,?_⟩
  intro B
  obtain ⟨L,hL,hB,hS,hE⟩ := block_model_diagonal hp hc b hb hq hqB
    (CircleBounded.continuous hA) k hell hs hd hd1 hn0 hn1 hmass hcenter
    (show 0 < nu/2 by linarith) B
  refine ⟨L,hL,hB,?_⟩
  intro g hgc hg hclose
  have hmodels := continuous_blockModelColors hc b hq ell L
  have hmodel0 := blockModelColors_nonneg hp hb hqB hell.le hs L
  have hsqrt : Real.sqrt (colorL1Distance (blockModelColors p b q ell L) g) ≤ nu/2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith, hclose.trans (min_le_left _ _)⟩
  have hweight : W*colorL1Distance (blockModelColors p b q ell L) g ≤ nu/2 := by
    have he := hclose.trans (min_le_right _ _)
    have hprod := (le_div_iff₀ (show 0 < W+1 by linarith)).1 he
    have hnE := colorL1Distance_nonneg (blockModelColors p b q ell L) g
    nlinarith
  constructor
  · have hstab := color_hellinger_stability hmodel0 hg hmodels hgc
    have heq : blockTotal (blockModelColors p b q ell L) =
        fun z => blockModelDensity p b q n ell z (fun i => L i • z) := rfl
    rw [heq] at hstab
    linarith
  · let w : Fin m → UnitAddCircle → ℝ := fun r z =>
      ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*b r‖^2
    have hwc (r : Fin m) : Continuous (w r) := by
      exact (((hA.add (continuous_blockPhaseEstimator_diagonal hq ell L)).sub continuous_const).norm.pow 2)
    have hwb (r : Fin m) (z : UnitAddCircle) : 0 ≤ w r z ∧ w r z ≤ W :=
      ⟨sq_nonneg _,block_estimator_weight_bound hn hell hqB hAb hb k L r z⟩
    have hstab := color_weighted_stability hmodels hgc hwc hwb
    rw [integral_blockErrorTest_diagonal hc b hq hA k ell L] at hE
    change (∑ r, ∫ z, g r z*w r z ∂phaseHaar) ≤ _
    change (∑ r, ∫ z, blockModelColors p b q ell L r z*w r z ∂phaseHaar) ≤ _ at hE
    linarith

end ThreeTorus
end
end

end OAI

theorem OMA.solution : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m n p b q A k l d v S E hp hc hb hq hqB hA hl hl6 hd hd1 hn0 hn1 hmass hcenter hv
  exact OAI.ThreeTorus.block_diagonal_transfer hp hc b hb hq hqB hA k hl hl6 hd hd1 hn0 hn1 hmass hcenter hv
