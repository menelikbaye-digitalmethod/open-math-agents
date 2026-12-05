import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture

/-!
Proof of the one-point Liouville average $\frac{1}{N} \sum_{n=1}^N \lambda(n) \to 0$
(equivalent to the Prime Number Theorem), via the Dirichlet series identity
$L(\lambda, s) = \zeta(2s)/\zeta(s)$, analytic continuation across $\operatorname{Re}(s) \ge 1$
using `riemannZeta_ne_zero_of_one_le_re`, a rectangular Newman Tauberian argument, and
Kronecker's lemma.
-/

-- Problem: One-Point Liouville Average
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/ChowlaLiouvilleConjecture.lean:69 (declaration ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.one_point)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators Topology ComplexOrder Interval
open Complex Filter MeasureTheory Set

namespace ChowlaOnePointProof

/-! ### Section 1: Arithmetic identity `λ * ζ = 1_sq` and Dirichlet series `L(λ, s) = ζ(2s)/ζ(s)` -/

private lemma coprime_isSquare_mul_iff {m n : ℕ} (hc : m.Coprime n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨a * b, by rw [ha, hb]; ring⟩⟩
  rw [← sq] at hk
  obtain ⟨a, rfl⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hc) hk
  obtain ⟨b, rfl⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hc.symm) ((mul_comm _ _).trans hk)
  exact ⟨⟨a, sq a⟩, ⟨b, sq b⟩⟩

private def sqArith : ArithmeticFunction ℤ where
  toFun n := if n ≠ 0 ∧ IsSquare n then 1 else 0
  map_zero' := by simp

private lemma isMultiplicative_sqArith : sqArith.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [sqArith]
  · intro m n hc
    by_cases hm : m = 0
    · simp [hm, sqArith]
    by_cases hn : n = 0
    · simp [hn, sqArith]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [sqArith, ArithmeticFunction.coe_mk, hm, hn, hmn, ne_eq, not_false_eq_true,
      true_and, coprime_isSquare_mul_iff hc]
    by_cases h1 : IsSquare m <;> by_cases h2 : IsSquare n <;> simp [h1, h2]

private lemma isSquare_prime_pow_iff {p k : ℕ} (hp : p.Prime) : IsSquare (p ^ k) ↔ Even k := by
  constructor
  · rintro ⟨m, hm⟩
    have hm0 : m ≠ 0 := by
      intro h; rw [h, mul_zero] at hm; exact pow_ne_zero k hp.ne_zero hm
    have hcf : ArithmeticFunction.cardFactors (p ^ k) =
        ArithmeticFunction.cardFactors (m * m) := congrArg _ hm
    rw [ArithmeticFunction.cardFactors_apply_prime_pow hp,
      ArithmeticFunction.cardFactors_mul hm0 hm0] at hcf
    exact ⟨ArithmeticFunction.cardFactors m, hcf⟩
  · rintro ⟨r, rfl⟩
    exact ⟨p ^ r, by rw [pow_add]⟩

private lemma liouville_mul_zeta_eq_sqArith :
    ArithmeticFunction.liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = sqArith := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ArithmeticFunction.isMultiplicative_liouville.mul ArithmeticFunction.isMultiplicative_zeta.natCast)
    _ isMultiplicative_sqArith]
  intro p k hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp [ArithmeticFunction.liouville_apply, ArithmeticFunction.cardFactors_apply_prime_pow hp,
    hp.ne_zero, neg_one_geom_sum]
  by_cases h : Even k <;> simp [sqArith, hp.ne_zero, isSquare_prime_pow_iff hp, Nat.even_add_one, h]

private def lamC : ℕ → ℂ := fun n => (ArithmeticFunction.liouville n : ℂ)

private lemma norm_lamC_le_one (n : ℕ) : ‖lamC n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [lamC, hn]
  · simp [lamC, ArithmeticFunction.liouville_apply hn]

private lemma LSeriesSummable_lamC {s : ℂ} (hs : 1 < s.re) : LSeriesSummable lamC s := by
  have h1 : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  refine Summable.of_norm_bounded h1.norm fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Pi.one_apply, norm_one]
    exact div_le_div_of_nonneg_right (norm_lamC_le_one n) (norm_nonneg _)

private lemma LSeries_sqArith_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (sqArith n : ℂ)) s = riemannZeta (2 * s) := by
  have h2s : 1 < (2 * s).re := by simp; linarith
  rw [← LSeries_one_eq_riemannZeta h2s]
  unfold LSeries
  have hterm : ∀ m : ℕ, LSeries.term (fun n => (sqArith n : ℂ)) s (m ^ 2) =
      LSeries.term 1 (2 * s) m := by
    intro m
    by_cases hm : m = 0
    · simp [hm, LSeries.term]
    · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
      have hsq : IsSquare (m ^ 2) := ⟨m, sq m⟩
      simp only [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm2,
        Pi.one_apply, sqArith, ArithmeticFunction.coe_mk, hm2, hsq, ne_eq,
        not_false_eq_true, and_self, ↓reduceIte, Int.cast_one]
      congr 1
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul m 2 s]
      norm_num
  have htsum : (∑' m : ℕ, LSeries.term (fun n => (sqArith n : ℂ)) s (m ^ 2)) =
      ∑' n : ℕ, LSeries.term (fun n => (sqArith n : ℂ)) s n := by
    refine Function.Injective.tsum_eq (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) fun n hn => ?_
    by_contra hnot
    apply hn
    by_cases hn0 : n = 0
    · simp [LSeries.term, hn0]
    · have hnsq : ¬ IsSquare n := by
        rintro ⟨m, rfl⟩
        exact hnot ⟨m, by ring⟩
      simp [sqArith, hn0, hnsq]
  rw [← htsum]
  exact tsum_congr hterm

private lemma LSeries_lamC_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries lamC s = riemannZeta (2 * s) / riemannZeta s := by
  have hconv := LSeries_convolution' (LSeriesSummable_lamC hs) (LSeriesSummable_one_iff.mpr hs)
  have hfun : (LSeries.convolution lamC (1 : ℕ → ℂ)) = fun n => (sqArith n : ℂ) := by
    ext n
    rw [LSeries.convolution_def]
    have h := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℂ)) liouville_mul_zeta_eq_sqArith
    rw [ArithmeticFunction.mul_apply, Int.cast_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hp).2 |> fun hn =>
      right_ne_zero_of_mul (by rwa [(Nat.mem_divisorsAntidiagonal.mp hp).1])
    simp [lamC, ArithmeticFunction.zeta_apply, hp2]
  rw [hfun, LSeries_sqArith_eq_riemannZeta hs, LSeries_one_eq_riemannZeta hs] at hconv
  exact eq_div_of_mul_eq (riemannZeta_ne_zero_of_one_lt_re hs) hconv.symm

/-! ### Section 2: Analytic continuation of `G(z) = ζ(2(1+z))/ζ(1+z)` past `Re(z) ≥ 0` -/

private noncomputable def zetaMulSubOne (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * riemannZeta s

private lemma differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne := by
  have h : ∀ s ≠ (1 : ℂ), DifferentiableAt ℂ zetaMulSubOne s := fun s hs =>
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds hs] with w hw; simp [zetaMulSubOne, hw])
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact h s hs
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with t ht using h t ht
  have : zetaMulSubOne = Function.update (fun s => (s - 1) * riemannZeta s) 1 1 := by
    ext s; by_cases hs : s = 1 <;> simp [zetaMulSubOne, hs]
  rw [this]
  simpa only [continuousAt_update_same] using riemannZeta_residue_one

private noncomputable def G (z : ℂ) : ℂ :=
  (z * riemannZeta (2 * (1 + z))) / zetaMulSubOne (1 + z)

private lemma G_zero : G 0 = 0 := by
  simp [G, zetaMulSubOne]

private lemma G_eq_LSeries {z : ℂ} (hz : 0 < z.re) : G z = LSeries lamC (1 + z) := by
  have hre : 1 < (1 + z).re := by simp; linarith
  have hz0 : z ≠ 0 := by intro h; rw [h, zero_re] at hz; linarith
  have h1z : 1 + z ≠ 1 := by intro h; exact hz0 (by linear_combination h)
  rw [LSeries_lamC_eq hre, G, zetaMulSubOne, if_neg h1z]
  have hsub : 1 + z - 1 = z := by ring
  rw [hsub, mul_div_mul_left _ _ hz0]

private def Udom : Set ℂ :=
  {z | -(1 / 2 : ℝ) < z.re ∧ zetaMulSubOne (1 + z) ≠ 0}

private lemma isOpen_Udom : IsOpen Udom := by
  refine IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re) ?_
  exact isOpen_ne.preimage (differentiable_zetaMulSubOne.continuous.comp (continuous_const.add continuous_id))

private lemma halfPlane_subset_Udom : {z : ℂ | 0 ≤ z.re} ⊆ Udom := by
  intro z hz
  change 0 ≤ z.re at hz
  refine ⟨by linarith, ?_⟩
  by_cases hz0 : z = 0
  · simp [hz0, zetaMulSubOne]
  · have h1z : 1 + z ≠ 1 := by intro h; exact hz0 (by linear_combination h)
    rw [zetaMulSubOne, if_neg h1z, show 1 + z - 1 = z by ring]
    exact mul_ne_zero hz0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))

private lemma differentiableOn_G_Udom : DifferentiableOn ℂ G Udom := by
  intro z hz
  have h2ne1 : 2 * (1 + z) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [hz.1]
  have hnum : DifferentiableAt ℂ (fun w => w * riemannZeta (2 * (1 + w))) z :=
    differentiableAt_id.mul ((differentiableAt_riemannZeta h2ne1).comp z
      (differentiableAt_const 2 |>.mul (differentiableAt_const 1 |>.add differentiableAt_id)))
  have hden : DifferentiableAt ℂ (fun w => zetaMulSubOne (1 + w)) z :=
    differentiable_zetaMulSubOne.differentiableAt.comp z
      (differentiableAt_const 1 |>.add differentiableAt_id)
  exact (hnum.div hden hz.2).differentiableWithinAt

/-! ### Section 3: Explicit boundary integral of `1 / z` around `[−del, T] × [−T, T]` -/

private noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

private lemma rectInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[c, d]])) :
    rectInt f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (a + c * I) (b + d * I)
  simpa [rectInt, smul_eq_mul] using h (by simpa using hf)

private lemma horizontal_inv_integral (a b y₀ : ℝ) (hy : y₀ ≠ 0) :
    (∫ x : ℝ in a..b, ((x : ℂ) + y₀ * I)⁻¹) =
      (((Real.log (b ^ 2 + y₀ ^ 2) / 2 : ℝ) : ℂ) - ((Real.arctan (b / y₀) : ℝ) : ℂ) * I) -
      (((Real.log (a ^ 2 + y₀ ^ 2) / 2 : ℝ) : ℂ) - ((Real.arctan (a / y₀) : ℝ) : ℂ) * I) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ =>
    ((Real.log (x ^ 2 + y₀ ^ 2) / 2 : ℝ) : ℂ) - (Real.arctan (x / y₀) : ℂ) * I) (fun x _ => ?_)
    (?_ : ContinuousOn (fun x : ℝ => ((x : ℂ) + y₀ * I)⁻¹) _).intervalIntegrable
  swap
  · exact ContinuousOn.inv₀ (by fun_prop) fun x _ => by simp [Complex.ext_iff, hy]
  have hp : x ^ 2 + y₀ ^ 2 ≠ 0 := by positivity
  convert ((((hasDerivAt_pow 2 x).add_const (y₀ ^ 2)).log hp).div_const 2).ofReal_comp.sub
    ((((hasDerivAt_id x).div_const y₀).arctan).ofReal_comp.mul_const I) using 1 <;> try rfl
  apply Complex.ext <;> simp only [inv_re, inv_im, normSq_add_mul_I, add_re, add_im, sub_re, sub_im,
    mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, id] <;> field_simp <;> ring

private lemma vertical_inv_integral (x₀ c d : ℝ) (hx : x₀ ≠ 0) :
    I * (∫ y : ℝ in c..d, ((x₀ : ℂ) + y * I)⁻¹) =
      (((Real.log (x₀ ^ 2 + d ^ 2) / 2 : ℝ) : ℂ) + ((Real.arctan (d / x₀) : ℝ) : ℂ) * I) -
      (((Real.log (x₀ ^ 2 + c ^ 2) / 2 : ℝ) : ℂ) + ((Real.arctan (c / x₀) : ℝ) : ℂ) * I) := by
  rw [← intervalIntegral.integral_const_mul]
  have : ∀ y : ℝ, I * ((x₀ : ℂ) + y * I)⁻¹ = ((y : ℂ) + ((-x₀ : ℝ) : ℂ) * I)⁻¹ := fun y => by
    rw [show (y : ℂ) + ((-x₀ : ℝ) : ℂ) * I = (x₀ + y * I) * -I by push_cast; ring_nf; simp,
      mul_inv, inv_neg, Complex.inv_I, neg_neg, mul_comm]
  simp_rw [this, horizontal_inv_integral c d (-x₀) (neg_ne_zero.2 hx), neg_sq, div_neg,
    Real.arctan_neg, add_comm (d ^ 2), add_comm (c ^ 2)]
  push_cast
  ring

private lemma rectInt_inv (del T : ℝ) (hdel : 0 < del) (hT : 0 < T) :
    rectInt (fun z => z⁻¹) (-del) T (-T) T = 2 * Real.pi * I := by
  unfold rectInt
  rw [horizontal_inv_integral (-del) T (-T) (neg_ne_zero.mpr hT.ne'),
    horizontal_inv_integral (-del) T T hT.ne',
    vertical_inv_integral T (-T) T hT.ne',
    vertical_inv_integral (-del) (-T) T (neg_ne_zero.mpr hdel.ne')]
  have := Real.arctan_inv_of_pos (div_pos hdel hT)
  rw [inv_div] at this
  simp only [neg_div, div_neg, neg_neg, div_self hT.ne', Real.arctan_neg, Real.arctan_one, neg_sq,
    this]
  push_cast
  ring

/-! ### Section 4: Cauchy integral formula for `F(z) * (1 / z + z / T^2)` on `[−del, T] × [−T, T]` -/

private noncomputable def K (T : ℝ) (z : ℂ) : ℂ :=
  z⁻¹ + z / (T : ℂ) ^ 2

private lemma cauchy_rect_kernel {F : ℂ → ℂ} {del T : ℝ} (hdel : 0 < del) (hT : 0 < T)
    (hF : DifferentiableOn ℂ F ([[-del, T]] ×ℂ [[-T, T]])) :
    rectInt (fun z => F z * K T z) (-del) T (-T) T = 2 * Real.pi * I * F 0 := by
  have hmem0 : [[-del, T]] ×ℂ [[-T, T]] ∈ 𝓝 (0 : ℂ) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    refine Filter.mem_of_superset (((isOpen_Ioo (a := -del) (b := T)).reProdIm
      (isOpen_Ioo (a := -T) (b := T))).mem_nhds ?_) ?_
    · simp [Complex.mem_reProdIm, hdel, hT]
    · exact Set.inter_subset_inter (preimage_mono Ioo_subset_Icc_self)
        (preimage_mono Ioo_subset_Icc_self)
  set R := [[-del, T]] ×ℂ [[-T, T]]
  have hd1 : DifferentiableOn ℂ (dslope F 0) R := (Complex.differentiableOn_dslope hmem0).mpr hF
  have hd3 : DifferentiableOn ℂ (fun z => F z * (z / (T : ℂ) ^ 2)) R :=
    hF.mul (differentiableOn_id.div_const _)
  have e : ∀ (γ : ℝ → ℂ) (a b : ℝ), Continuous γ → (∀ t ∈ [[a, b]], γ t ∈ R ∧ γ t ≠ 0) →
      ∫ t in a..b, F (γ t) * K T (γ t) = (∫ t in a..b, dslope F 0 (γ t)) +
        F 0 * (∫ t in a..b, (γ t)⁻¹) + ∫ t in a..b, F (γ t) * (γ t / (T : ℂ) ^ 2) := by
    intro γ a b hγ h
    have c : ∀ g : ℂ → ℂ, ContinuousOn g R → IntervalIntegrable (fun t => g (γ t)) volume a b :=
      fun g hg => (hg.comp hγ.continuousOn fun t ht => (h t ht).1).intervalIntegrable
    have i2 : IntervalIntegrable (fun t => F 0 * (γ t)⁻¹) volume a b :=
      (continuousOn_const.mul (hγ.continuousOn.inv₀ fun t ht => (h t ht).2)).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (c _ hd1.continuousOn) i2,
      ← intervalIntegral.integral_add ((c _ hd1.continuousOn).add i2) (c _ hd3.continuousOn)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hz := (h t ht).2
    simp only [dslope_of_ne _ hz, slope_def_field, sub_zero, K]
    field_simp
    ring
  have m : ∀ x y : ℝ, x ∈ [[-del, T]] → y ∈ [[-T, T]] → (x + y * I : ℂ) ∈ R := fun x y hx hy => by
    simpa [R, Complex.mem_reProdIm] using ⟨hx, hy⟩
  have e1 := e (fun x : ℝ => x + ((-T : ℝ) : ℂ) * I) (-del) T (by fun_prop) fun t ht =>
    ⟨m _ _ ht Set.left_mem_uIcc, fun h => by simpa [hT.ne'] using congrArg im h⟩
  have e2 := e (fun x : ℝ => x + ((T : ℝ) : ℂ) * I) (-del) T (by fun_prop) fun t ht =>
    ⟨m _ _ ht Set.right_mem_uIcc, fun h => by simpa [hT.ne'] using congrArg im h⟩
  have e3 := e (fun y : ℝ => ((T : ℝ) : ℂ) + y * I) (-T) T (by fun_prop) fun t ht =>
    ⟨m _ _ Set.right_mem_uIcc ht, fun h => by simpa [hT.ne'] using congrArg re h⟩
  have e4 := e (fun y : ℝ => ((-del : ℝ) : ℂ) + y * I) (-T) T (by fun_prop) fun t ht =>
    ⟨m _ _ Set.left_mem_uIcc ht, fun h => by simpa [hdel.ne'] using congrArg re h⟩
  have z1 := rectInt_eq_zero_of_differentiableOn hd1
  have z3 := rectInt_eq_zero_of_differentiableOn hd3
  have := rectInt_inv del T hdel hT
  simp only [rectInt] at z1 z3 this ⊢
  linear_combination e1 - e2 + I * e3 - I * e4 + z1 + z3 + F 0 * this

/-! ### Section 5: Kernel bounds, Dirichlet tail/partial-sum bounds, and Rectangular Newman Theorem -/

private lemma norm_K_horiz (T x : ℝ) (hT : 0 < T) (s : ℝ) (hs : s = T ∨ s = -T) :
    ‖K T ((x : ℂ) + s * I)‖ ≤ 2 * |x| / T ^ 2 := by
  have hs2 : s ^ 2 = T ^ 2 := by rcases hs with rfl | rfl <;> ring
  have hz_ne : (x : ℂ) + s * I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    rcases hs with rfl | rfl <;> linarith
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hK : K T ((x : ℂ) + s * I) =
      (((x ^ 2 : ℝ) : ℂ) + ((2 * x * s : ℝ) : ℂ) * I) / (((x : ℂ) + s * I) * (T : ℂ) ^ 2) := by
    unfold K
    have hs2C : (s : ℂ) ^ 2 = (T : ℂ) ^ 2 := by exact_mod_cast hs2
    field_simp [hz_ne, hT_ne]
    push_cast
    ring_nf
    rw [I_sq]
    ring_nf
    rw [hs2C]
    ring
  rw [hK, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have hnum_le : ‖(((x ^ 2 : ℝ) : ℂ) + ((2 * x * s : ℝ) : ℂ) * I)‖ ≤
      2 * |x| * ‖(x : ℂ) + s * I‖ := by
    have hsq : ‖(((x ^ 2 : ℝ) : ℂ) + ((2 * x * s : ℝ) : ℂ) * I)‖ ^ 2 ≤
        (2 * |x| * ‖(x : ℂ) + s * I‖) ^ 2 := by
      have h1 : ‖(((x ^ 2 : ℝ) : ℂ) + ((2 * x * s : ℝ) : ℂ) * I)‖ ^ 2 =
          (x ^ 2) ^ 2 + (2 * x * s) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      have h2 : ‖(x : ℂ) + s * I‖ ^ 2 = x ^ 2 + s ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      rw [h1, show (2 * |x| * ‖(x : ℂ) + s * I‖) ^ 2 = 4 * |x| ^ 2 * ‖(x : ℂ) + s * I‖ ^ 2 by ring,
        sq_abs, h2]
      nlinarith [sq_nonneg x, sq_nonneg s]
    nlinarith [norm_nonneg (((x ^ 2 : ℝ) : ℂ) + ((2 * x * s : ℝ) : ℂ) * I),
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg x)) (norm_nonneg ((x : ℂ) + s * I))]
  have hznorm_pos : 0 < ‖(x : ℂ) + s * I‖ := norm_pos_iff.mpr hz_ne
  rw [div_le_div_iff₀ (mul_pos hznorm_pos (pow_pos hT 2)) (pow_pos hT 2)]
  nlinarith [pow_pos hT 2]

private lemma norm_K_vert (T x y : ℝ) (hT : 0 < T) (hx : x = T ∨ x = -T) (hy : |y| ≤ T) :
    ‖K T ((x : ℂ) + y * I)‖ ≤ 3 / T := by
  have hx2 : x ^ 2 = T ^ 2 := by rcases hx with rfl | rfl <;> ring
  have hnorm_sq : ‖(x : ℂ) + y * I‖ ^ 2 = T ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← hx2]
    simp [sq]
  have hnorm_ge : T ≤ ‖(x : ℂ) + y * I‖ := by
    nlinarith [norm_nonneg ((x : ℂ) + y * I), sq_nonneg y]
  have hnorm_le : ‖(x : ℂ) + y * I‖ ≤ 2 * T := by
    have hy2 : y ^ 2 ≤ T ^ 2 := by nlinarith [abs_le.mp hy]
    nlinarith [norm_nonneg ((x : ℂ) + y * I)]
  calc ‖K T ((x : ℂ) + y * I)‖
      ≤ ‖((x : ℂ) + y * I)⁻¹‖ + ‖((x : ℂ) + y * I) / (T : ℂ) ^ 2‖ := norm_add_le _ _
    _ = ‖(x : ℂ) + y * I‖⁻¹ + ‖(x : ℂ) + y * I‖ / T ^ 2 := by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    _ ≤ T⁻¹ + (2 * T) / T ^ 2 := by
        gcongr
    _ = 3 / T := by
        field_simp [hT.ne']
        ring

private noncomputable def GN (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, lamC n / (n : ℂ) ^ (1 + z)

private lemma differentiable_GN (N : ℕ) : Differentiable ℂ (GN N) := by
  unfold GN
  refine Differentiable.fun_sum fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)
  refine differentiable_const (lamC n) |>.div ?_ (fun z => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))
  exact Differentiable.const_cpow (differentiable_const 1 |>.add differentiable_id) (Or.inl hn0)

private lemma norm_G_sub_GN_mul_cpow_le (N : ℕ) (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.re) :
    ‖(G z - GN N z) * (N : ℂ) ^ z‖ ≤ 1 / z.re := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : -(1 + z.re) < -1 := by linarith
  have hs := LSeriesSummable_lamC (s := 1 + z) (by simp; linarith)
  have hf : ∀ n : ℕ, ‖LSeries.term lamC (1 + z) n‖ ≤ (n : ℝ) ^ (-(1 + z.re)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero, norm_zero]; positivity
    rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      add_re, one_re, Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
    exact div_le_div_of_nonneg_right (norm_lamC_le_one n) (by positivity)
  have hfin : GN N z = ∑ n ∈ Finset.range (N + 1), LSeries.term lamC (1 + z) n := by
    unfold GN
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < N + 1)]
    have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := rfl
    rw [LSeries.term_zero, zero_add, hIco]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [LSeries.term_of_ne_zero (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)]
  rw [G_eq_LSeries hz, LSeries, hfin, ← hs.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left,
    norm_mul, norm_natCast_cpow_of_pos (by omega)]
  have := AntitoneOn.tsum_comp_add_le_integral N (f := fun u : ℝ => u ^ (-(1 + z.re)))
    (fun a ha b _ hab => Real.rpow_le_rpow_of_nonpos (hN0.trans_le ha) hab (by linarith))
    (integrableOn_Ioi_rpow_of_lt hp hN0) fun t ht => Real.rpow_nonneg (hN0.trans ht).le _
  rw [integral_Ioi_rpow_of_lt hp hN0, show -(1 + z.re) + 1 = -z.re by ring] at this
  calc _ ≤ (-(N : ℝ) ^ (-z.re) / -z.re) * N ^ z.re := by
        gcongr
        exact (norm_tsum_le_tsum_norm (hs.norm.comp_injective (add_left_injective _))).trans
          (((hs.norm.comp_injective (add_left_injective _)).tsum_le_tsum (fun k => hf _)
            ((summable_nat_add_iff (N + 1)).2 (Real.summable_nat_rpow.2 hp))).trans this)
    _ = 1 / z.re := by
        rw [neg_div_neg_eq, div_mul_eq_mul_div, ← Real.rpow_add hN0, neg_add_cancel, Real.rpow_zero]

private lemma sum_rpow_left_le (N : ℕ) (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (x - 1)) ≤ (N : ℝ) ^ x / x + (N : ℝ) ^ (x - 1) := by
  have hI : ∫ u in ((1 : ℕ) : ℝ)..(N : ℝ), u ^ (x - 1) = ((N : ℝ) ^ x - 1) / x := by
    rw [Nat.cast_one, integral_rpow (Or.inl (by linarith))]; norm_num
  have hd : ((N : ℝ) ^ x - 1) / x ≤ (N : ℝ) ^ x / x := by gcongr; linarith
  have hp := Real.rpow_nonneg (Nat.cast_nonneg N) (x - 1)
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rcases le_or_gt x 1 with h | h
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ← Finset.sum_Ico_add' (c := 1)]
    have h1 := AntitoneOn.sum_le_integral_Ico hN (f := fun u : ℝ => u ^ (x - 1))
      fun a ha b _ hab => Real.rpow_le_rpow_of_nonpos (by simp at ha; linarith [ha.1]) hab (by linarith)
    have : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
    rw [hI, sub_div] at h1
    rw [Nat.cast_one, Real.one_rpow]
    linarith
  · rw [Finset.sum_Ico_succ_top hN]
    have := MonotoneOn.sum_le_integral_Ico hN (f := fun u : ℝ => u ^ (x - 1))
      fun a ha b _ hab => Real.rpow_le_rpow (by simp at ha; linarith [ha.1]) hab (by linarith)
    rw [hI] at this
    linarith

private lemma norm_GN_mul_cpow_le (N : ℕ) (hN : 1 ≤ N) {z : ℂ} (hz : z.re < 0) :
    ‖GN N z * (N : ℂ) ^ z‖ ≤ 1 / (-z.re) + 1 / (N : ℝ) := by
  have hx : 0 < -z.re := neg_pos.mpr hz
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hGN : ‖GN N z‖ ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ ((-z.re) - 1) := by
    unfold GN
    calc ‖∑ n ∈ Finset.Icc 1 N, lamC n / (n : ℂ) ^ (1 + z)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖lamC n / (n : ℂ) ^ (1 + z)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ ((-z.re) - 1) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
          rw [norm_div, Complex.norm_natCast_cpow_of_pos hn0, add_re, one_re,
            show (-z.re) - 1 = -(1 + z.re) by ring, Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
          exact div_le_div_of_nonneg_right (norm_lamC_le_one n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < N)]
  calc ‖GN N z‖ * (N : ℝ) ^ z.re
      ≤ ((N : ℝ) ^ (-z.re) / (-z.re) + (N : ℝ) ^ ((-z.re) - 1)) * (N : ℝ) ^ z.re := by
        exact mul_le_mul_of_nonneg_right (hGN.trans (sum_rpow_left_le N hN hx))
          (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    _ = 1 / (-z.re) + 1 / (N : ℝ) := by
        rw [add_mul, div_mul_eq_mul_div, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
          neg_add_cancel, Real.rpow_zero, show (-z.re) - 1 + z.re = -1 by ring,
          Real.rpow_neg_one, one_div, one_div]

private lemma integral_rpow_neg_delta_zero (N : ℕ) (hN : 2 ≤ N) {del : ℝ} (_hdel : 0 < del) :
    (∫ x in (-del)..(0 : ℝ), (N : ℝ) ^ x) ≤ 1 / Real.log (N : ℝ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hderiv : ∀ x ∈ Set.uIcc (-del) (0 : ℝ),
      HasDerivAt (fun t : ℝ => (N : ℝ) ^ t / Real.log (N : ℝ)) ((N : ℝ) ^ x) x := by
    intro x _
    have h : HasDerivAt (fun t : ℝ => (N : ℝ) ^ t / Real.log (N : ℝ))
        (((N : ℝ) ^ x * Real.log (N : ℝ)) / Real.log (N : ℝ)) x :=
      ((Real.hasStrictDerivAt_const_rpow hNpos x).hasDerivAt).div_const (Real.log (N : ℝ))
    rwa [mul_div_cancel_right₀ _ hlog_pos.ne'] at h
  have hcont : ContinuousOn (fun t : ℝ => (N : ℝ) ^ t) (Set.uIcc (-del) (0 : ℝ)) :=
    (Continuous.rpow continuous_const continuous_id (fun _ => Or.inl hNpos.ne')).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.rpow_zero, ← sub_div]
  gcongr
  linarith [Real.rpow_nonneg hNpos.le (-del)]

open intervalIntegral Real in
private lemma tendsto_GN_zero : Tendsto (fun N : ℕ => GN N 0) atTop (𝓝 (G 0)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set T := 10 / ε
  have hT : 0 < T := by positivity
  obtain ⟨r, hr, hsub⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_thickening_subset_open
    isOpen_Udom fun z (hz : z ∈ Icc 0 T ×ℂ Icc (-T) T) => halfPlane_subset_Udom hz.1.1
  set del := min (r / 2) (T / 2)
  have hdel : 0 < del := by positivity
  have h1 : del ≤ r / 2 := min_le_left _ _
  have h2 : del ≤ T / 2 := min_le_right _ _
  have hRe : [[-del, T]] ×ℂ [[-T, T]] = Icc (-del) T ×ℂ Icc (-T) T := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
  have hGd : DifferentiableOn ℂ G ([[-del, T]] ×ℂ [[-T, T]]) :=
    differentiableOn_G_Udom.mono fun z hz => hsub <| by
      rw [hRe] at hz
      refine Metric.mem_thickening_iff.2 ⟨⟨max 0 z.re, z.im⟩,
        ⟨⟨le_max_left _ _, max_le hT.le hz.1.2⟩, hz.2⟩, (Complex.dist_of_im_eq (by rfl)).trans_lt ?_⟩
      rw [Real.dist_eq]
      show |z.re - max 0 z.re| < r
      rw [abs_sub_lt_iff]
      rcases max_cases 0 z.re with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> constructor <;> linarith [hz.1.1]
  have hK : ContinuousOn (K T) {0}ᶜ := continuousOn_inv₀.add (continuous_id.div_const _).continuousOn
  let A := Icc (-del) 0 ×ℂ {-T, T} ∪ {-del} ×ℂ Icc (-T) T
  have hA : A ⊆ [[-del, T]] ×ℂ [[-T, T]] ∩ {0}ᶜ := by
    rw [hRe]
    rintro z (⟨⟨h3, h4⟩, h5 | h5⟩ | ⟨h3, h4, h5⟩) <;> refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩ <;>
      simp_all <;> linarith
  obtain ⟨M, hM⟩ := ((isCompact_Icc.reProdIm (Set.toFinite _).isCompact).union
    (isCompact_singleton.reProdIm isCompact_Icc)).exists_bound_of_continuousOn
    (f := fun z => G z * K T z) (s := A)
    ((hGd.continuousOn.mono (hA.trans inter_subset_left)).mul (hK.mono (hA.trans inter_subset_right)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((-del : ℝ) : ℂ) (.inr ⟨by simp, by simp [hT.le]⟩))
  have hMain : ∀ N : ℕ, 2 ≤ N → ‖G 0 - GN N 0‖ ≤
      (20 / T + 10 / N + 2 * M / Real.log N + 2 * T * M * (N : ℝ) ^ (-del)) / (2 * π) := by
    intro N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hc : Differentiable ℂ fun z : ℂ => (N : ℂ) ^ z :=
      .const_cpow differentiable_id (.inl (by exact_mod_cast hN0.ne'))
    let H := fun z => (G z - GN N z) * (N : ℂ) ^ z * K T z
    let H1 := fun z => G z * (N : ℂ) ^ z * K T z
    let H2 := fun z => GN N z * (N : ℂ) ^ z * K T z
    have hC : rectInt H (-del) T (-T) T = 2 * π * I * (G 0 - GN N 0) := by
      simpa using cauchy_rect_kernel hdel hT ((hGd.sub (differentiable_GN N).differentiableOn).mul
        hc.differentiableOn)
    have hZ : rectInt H2 (-T) (-del) (-T) T = 0 := rectInt_eq_zero_of_differentiableOn fun z hz =>
      (((differentiable_GN N).mul hc).differentiableAt.mul ((differentiableAt_inv (by
        rintro rfl; have := hz.1; simp [uIcc_of_le (by linarith : -T ≤ -del)] at this; linarith)).add
        (differentiableAt_id.div_const _))).differentiableWithinAt
    have bH : ∀ x s : ℝ, 0 < x → ‖H (x + s * I)‖ ≤ 1 / x * ‖K T (x + s * I)‖ := fun x s hx => by
      simp only [H]
      simpa using mul_le_mul_of_nonneg_right
        (norm_G_sub_GN_mul_cpow_le N (by omega) (z := x + s * I) (by simpa)) (norm_nonneg (K T (x + s * I)))
    have bH2 : ∀ x s : ℝ, x < 0 → ‖H2 (x + s * I)‖ ≤ (1 / -x + 1 / N) * ‖K T (x + s * I)‖ :=
      fun x s hx => by
        simp only [H2]
        simpa using mul_le_mul_of_nonneg_right
          (norm_GN_mul_cpow_le N (by omega) (z := x + s * I) (by simpa)) (norm_nonneg (K T (x + s * I)))
    have bH1 : ∀ x s : ℝ, (x : ℂ) + s * I ∈ A → ‖H1 (x + s * I)‖ ≤ M * N ^ x := fun x s h => by
      simp only [H1]
      rw [mul_right_comm, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
      simpa using mul_le_mul_of_nonneg_right (hM _ h) (Real.rpow_nonneg hN0.le x)
    have ii : ∀ {f : ℂ → ℂ} {S : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}, a ≤ b → ContinuousOn f S →
        Continuous γ → (∀ t ∈ Icc a b, γ t ∈ S) → IntervalIntegrable (fun t => f (γ t)) volume a b :=
      fun hab hf hγ h => (hf.comp hγ.continuousOn fun t ht =>
        h t (by rwa [uIcc_of_le hab] at ht)).intervalIntegrable
    have cH : ContinuousOn H ([[-del, T]] ×ℂ [[-T, T]] ∩ {0}ᶜ) :=
      (((hGd.continuousOn.sub (differentiable_GN N).continuous.continuousOn).mul
        hc.continuous.continuousOn).mono inter_subset_left).mul (hK.mono inter_subset_right)
    have cH1 : ContinuousOn H1 ([[-del, T]] ×ℂ [[-T, T]] ∩ {0}ᶜ) :=
      ((hGd.continuousOn.mul hc.continuous.continuousOn).mono inter_subset_left).mul
        (hK.mono inter_subset_right)
    have cH2 : ContinuousOn H2 {0}ᶜ := ((differentiable_GN N).continuous.mul hc.continuous).continuousOn.mul hK
    have mR : ∀ u v : ℝ, -del ≤ u → u ≤ T → -T ≤ v → v ≤ T → (u ≠ 0 ∨ v ≠ 0) →
        (u : ℂ) + v * I ∈ [[-del, T]] ×ℂ [[-T, T]] ∩ {0}ᶜ := fun u v h1 h2 h3 h4 h5 =>
      ⟨hRe ▸ ⟨by simpa using ⟨h1, h2⟩, by simpa using ⟨h3, h4⟩⟩, fun h => by
        simp [Complex.ext_iff] at h; tauto⟩
    have hL : ∀ s : ℝ, (s = T ∨ s = -T) → ‖(∫ x in (-del)..T, H (x + s * I)) -
        ∫ x in (-T)..(-del), H2 (x + s * I)‖ ≤ 4 / T + 2 / N + M / Real.log N := by
      intro s hs
      have hs' : -T ≤ s ∧ s ≤ T ∧ s ≠ 0 := by
        rcases hs with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> first | linarith | simp [hT.ne']
      have γc : Continuous fun t : ℝ => (t : ℂ) + s * I := by fun_prop
      have i1 := fun a b (hab : a ≤ b) (ha : -del ≤ a) (hb : b ≤ T) => ii hab cH γc fun t ht =>
        mR t s (by linarith [ht.1]) (by linarith [ht.2]) hs'.1 hs'.2.1 (.inr hs'.2.2)
      have i2 := fun a b (hab : a ≤ b) (ha : -del ≤ a) (hb : b ≤ T) => ii hab cH1 γc fun t ht =>
        mR t s (by linarith [ht.1]) (by linarith [ht.2]) hs'.1 hs'.2.1 (.inr hs'.2.2)
      have i3 := fun a b (hab : a ≤ b) => ii hab cH2 γc fun t _ h => by
        simp [Complex.ext_iff] at h; exact hs'.2.2 h.2
      have e1 := integral_add_adjacent_intervals (i1 (-del) 0 (by linarith) le_rfl
        hT.le) (i1 0 T hT.le (by linarith) le_rfl)
      have e2 := integral_add_adjacent_intervals (i3 (-T) (-del) (by linarith))
        (i3 (-del) 0 (by linarith))
      have e3 := intervalIntegral.integral_sub (i2 (-del) 0 (by linarith) le_rfl hT.le)
        (i3 (-del) 0 (by linarith))
      have e4 : ∫ x in (-del)..0, H (x + s * I) =
          ∫ x in (-del)..0, (H1 (x + s * I) - H2 (x + s * I)) := by
        congr 1; ext; simp only [H, H1, H2]; ring
      have b1 : ‖∫ x in (0 : ℝ)..T, H (x + s * I)‖ ≤ 2 / T := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / T ^ 2)
          fun x hx => ?_).trans_eq ?_
        · rw [uIoc_of_le hT.le] at hx
          have := norm_K_horiz T x hT s hs
          rw [abs_of_pos hx.1] at this
          exact (bH x s hx.1).trans ((mul_le_mul_of_nonneg_left this (one_div_pos.2 hx.1).le).trans_eq
            (by field_simp [hx.1.ne']))
        · rw [sub_zero, abs_of_pos hT]; field_simp
      have b2 : ‖∫ x in (-del)..0, H1 (x + s * I)‖ ≤ M / Real.log N := by
        refine (norm_integral_le_of_norm_le (by linarith) (.of_forall fun x hx =>
          bH1 x s (.inl ⟨by simpa using ⟨hx.1.le, hx.2⟩, by rcases hs with rfl | rfl <;> simp⟩))
          ((continuous_const.mul (continuous_const.rpow continuous_id fun _ =>
            .inl hN0.ne')).intervalIntegrable _ _)).trans ?_
        rw [intervalIntegral.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (integral_rpow_neg_delta_zero N hN hdel) hM0).trans_eq
          (mul_one_div _ _)
      have b3 : ‖∫ x in (-T)..0, H2 (x + s * I)‖ ≤ 2 / T + 2 / N := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / T ^ 2 + 2 / (N * T))
          fun x hx => ?_).trans_eq ?_
        · rw [uIoc_of_le (by linarith)] at hx
          have hK := norm_K_horiz T x hT s hs
          rcases hx.2.lt_or_eq with h | rfl
          · rw [abs_of_neg h] at hK
            have := neg_pos.2 h
            refine (bH2 x s h).trans ((mul_le_mul_of_nonneg_left hK (by positivity)).trans ?_)
            rw [show (1 / -x + 1 / N) * (2 * -x / T ^ 2) = 2 / T ^ 2 + 2 * -x / (N * T ^ 2) by
              field_simp [h.ne]; ring, add_le_add_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_right (by linarith [hx.1] : -x ≤ T) (mul_pos hN0 hT).le]
          · simp at hK
            simp [H2, hK]
            positivity
        · rw [sub_neg_eq_add, zero_add, abs_of_pos hT]; field_simp
      rw [← e1, eq_sub_of_add_eq e2, e4, e3]
      convert norm_sub_le_of_le (norm_add_le_of_le b1 b2) b3 using 1
      · congr 1; ring
      · ring
    have γv : ∀ u : ℝ, Continuous fun t : ℝ => (u : ℂ) + t * I := fun u => by fun_prop
    have e5 := intervalIntegral.integral_sub (ii (by linarith) cH1 (γv (-del)) fun t ht =>
        mR _ t le_rfl (by linarith) ht.1 ht.2 (.inl (by simp [hdel.ne'])))
      (ii (by linarith) cH2 (γv (-del)) fun t _ h => by simp [Complex.ext_iff, hdel.ne'] at h)
    have e6 : ∫ y in (-T)..T, H ((-del : ℝ) + y * I) =
        ∫ y in (-T)..T, (H1 ((-del : ℝ) + y * I) - H2 ((-del : ℝ) + y * I)) := by
      congr 1; ext; simp only [H, H1, H2]; ring
    have v1 : ‖∫ y in (-T)..T, H (T + y * I)‖ ≤ 6 / T := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / T * (3 / T))
        fun y hy => ?_).trans_eq ?_
      · rw [uIoc_of_le (by linarith)] at hy
        exact (bH T y hT).trans (by gcongr; exact norm_K_vert T T y hT (.inl rfl) (abs_le.2 ⟨hy.1.le, hy.2⟩))
      · rw [sub_neg_eq_add, abs_of_pos (by linarith)]; field_simp; ring
    have v2 : ‖∫ y in (-T)..T, H1 ((-del : ℝ) + y * I)‖ ≤ 2 * T * M * N ^ (-del) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
        bH1 (-del) y (.inr ⟨by simp, ?_⟩)).trans_eq ?_
      · rw [uIoc_of_le (by linarith)] at hy; simpa using ⟨hy.1.le, hy.2⟩
      · rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    have v3 : ‖∫ y in (-T)..T, H2 ((-T : ℝ) + y * I)‖ ≤ 6 / T + 6 / N := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 / T + 1 / N) * (3 / T))
        fun y hy => ?_).trans_eq ?_
      · rw [uIoc_of_le (by linarith)] at hy
        refine (bH2 (-T) y (by linarith)).trans ?_
        rw [neg_neg]; gcongr; exact norm_K_vert T (-T) y hT (.inr rfl) (abs_le.2 ⟨hy.1.le, hy.2⟩)
      · rw [sub_neg_eq_add, abs_of_pos (by linarith)]; field_simp; ring
    have hD : 2 * π * I * (G 0 - GN N 0) =
        ((∫ x in (-del)..T, H (x + (-T : ℝ) * I)) - ∫ x in (-T)..(-del), H2 (x + (-T : ℝ) * I)) -
        ((∫ x in (-del)..T, H (x + T * I)) - ∫ x in (-T)..(-del), H2 (x + T * I)) +
        I * ((∫ y in (-T)..T, H (T + y * I)) - (∫ y in (-T)..T, H1 ((-del : ℝ) + y * I)) +
          ∫ y in (-T)..T, H2 ((-T : ℝ) + y * I)) := by
      simp only [rectInt] at hC hZ
      rw [e6, e5] at hC
      linear_combination -hC + hZ
    rw [le_div_iff₀ (by positivity), show ‖G 0 - GN N 0‖ * (2 * π) =
      ‖2 * π * I * (G 0 - GN N 0)‖ by simp [abs_of_pos pi_pos]; ring, hD]
    exact (norm_add_le_of_le (norm_sub_le_of_le (hL _ (.inr rfl)) (hL _ (.inl rfl)))
      ((norm_mul_le _ _).trans (by
        simp only [Complex.norm_I, one_mul]; exact norm_add_le_of_le (norm_sub_le_of_le v1 v2) v3))).trans_eq
      (by ring)
  have hlim : Tendsto (fun N : ℕ => (20 / T + 10 / N + 2 * M / Real.log N +
      2 * T * M * (N : ℝ) ^ (-del)) / (2 * π)) atTop
      (𝓝 ((20 / T + 0 + 0 + 2 * T * M * 0) / (2 * π))) := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    exact ((((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h)).add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp h))).add
      (((tendsto_rpow_neg_atTop hdel).comp h).const_mul _)).div_const _)
  have hlt : (20 / T + 0 + 0 + 2 * T * M * 0) / (2 * π) < ε := by
    simp only [T]; field_simp; nlinarith [pi_gt_three]
  filter_upwards [hlim.eventually (gt_mem_nhds hlt), eventually_ge_atTop 2] with N h1 h2
  rw [dist_comm, dist_eq_norm]
  exact (hMain N h2).trans_lt h1

/-! ### Section 6: Kronecker's Lemma and conclusion -/

private lemma abel_sum_kronecker (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, a n) =
      (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ)) -
      ∑ k ∈ Finset.range N, (∑ n ∈ Finset.Icc 1 k, a n / (n : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

lemma one_point_proof :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  let S : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / (n : ℝ)
  have hS : Tendsto S atTop (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto (G 0)).comp tendsto_GN_zero
    rw [G_zero, zero_re] at hre
    refine hre.congr fun N => ?_
    simp only [Function.comp_apply, GN, Complex.re_sum, S, lamC]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Complex.div_natCast_re]
  refine (by simpa using hS.sub hS.cesaro :
    Tendsto (fun N : ℕ => S N - (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, S k) atTop (𝓝 0)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [abel_sum_kronecker (fun n => (ArithmeticFunction.liouville n : ℝ)) N]
  simp only [S]
  field_simp [hN0]

end ChowlaOnePointProof

theorem OMA.solution : type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.one_point :=
  ChowlaOnePointProof.one_point_proof
