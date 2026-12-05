import OMAStatements.S_mo_374847
import Mathlib

open scoped Topology Complex
open Set Filter Metric MeasureTheory Complex

namespace OMA.P_mo_374847

/-! ### Section 1: Rectangles and 1D Cauchy Integral Formula -/

def ORect (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}

def CRect (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

lemma ORect_eq_reProdIm (a b c d : ℝ) :
    ORect a b c d = Ioo a b ×ℂ Ioo c d := by
  ext z; simp [ORect, reProdIm, mem_Ioo, and_assoc]

lemma CRect_eq_reProdIm (a b c d : ℝ) :
    CRect a b c d = Icc a b ×ℂ Icc c d := by
  ext z; simp [CRect, reProdIm, mem_Icc, and_assoc]

lemma isOpen_ORect (a b c d : ℝ) : IsOpen (ORect a b c d) := by
  rw [ORect_eq_reProdIm]
  exact isOpen_Ioo.reProdIm isOpen_Ioo

lemma isCompact_CRect (a b c d : ℝ) : IsCompact (CRect a b c d) := by
  rw [CRect_eq_reProdIm]
  exact isCompact_Icc.reProdIm isCompact_Icc

lemma convex_CRect (a b c d : ℝ) : Convex ℝ (CRect a b c d) := by
  rintro z ⟨hz1, hz2, hz3, hz4⟩ w ⟨hw1, hw2, hw3, hw4⟩ α β hα hβ hαβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [add_re, smul_re, smul_eq_mul]
    have h1 : α * a ≤ α * z.re := mul_le_mul_of_nonneg_left hz1 hα
    have h2 : β * a ≤ β * w.re := mul_le_mul_of_nonneg_left hw1 hβ
    linarith [show α * a + β * a = a by rw [← add_mul, hαβ, one_mul]]
  · simp only [add_re, smul_re, smul_eq_mul]
    have h1 : α * z.re ≤ α * b := mul_le_mul_of_nonneg_left hz2 hα
    have h2 : β * w.re ≤ β * b := mul_le_mul_of_nonneg_left hw2 hβ
    linarith [show α * b + β * b = b by rw [← add_mul, hαβ, one_mul]]
  · simp only [add_im, smul_im, smul_eq_mul]
    have h1 : α * c ≤ α * z.im := mul_le_mul_of_nonneg_left hz3 hα
    have h2 : β * c ≤ β * w.im := mul_le_mul_of_nonneg_left hw3 hβ
    linarith [show α * c + β * c = c by rw [← add_mul, hαβ, one_mul]]
  · simp only [add_im, smul_im, smul_eq_mul]
    have h1 : α * z.im ≤ α * d := mul_le_mul_of_nonneg_left hz4 hα
    have h2 : β * w.im ≤ β * d := mul_le_mul_of_nonneg_left hw4 hβ
    linarith [show α * d + β * d = d by rw [← add_mul, hαβ, one_mul]]

lemma ORect_subset_CRect (a b c d : ℝ) : ORect a b c d ⊆ CRect a b c d := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le⟩

lemma CRect_mono {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    CRect a₁ b₁ c₁ d₁ ⊆ CRect a₂ b₂ c₂ d₂ := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨ha.trans h1, h2.trans hb, hc.trans h3, h4.trans hd⟩

lemma ORect_mono {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hc : c₂ ≤ c₁) (hd : d₁ ≤ d₂) :
    ORect a₁ b₁ c₁ d₁ ⊆ ORect a₂ b₂ c₂ d₂ := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨lt_of_le_of_lt ha h1, lt_of_lt_of_le h2 hb, lt_of_le_of_lt hc h3, lt_of_lt_of_le h4 hd⟩

lemma CRect_subset_ORect {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₂ < a₁) (hb : b₁ < b₂) (hc : c₂ < c₁) (hd : d₁ < d₂) :
    CRect a₁ b₁ c₁ d₁ ⊆ ORect a₂ b₂ c₂ d₂ := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨lt_of_lt_of_le ha h1, lt_of_le_of_lt h2 hb, lt_of_lt_of_le hc h3, lt_of_le_of_lt h4 hd⟩

/-- Helper for the 4 corners of the rectangle integral of `(ζ - z)⁻¹`. -/
lemma log_I_mul_of_re_pos_im_neg {u : ℂ} (hre : 0 < u.re) (him : u.im < 0) :
    Complex.log (I * u) - Complex.log u = I * (Real.pi / 2) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hre
  have harg_lt : u.arg < 0 := Complex.arg_neg_iff.mpr him
  have harg_gt : -(Real.pi / 2) < u.arg := by
    by_contra hle
    push Not at hle
    have hcos_pos : 0 < Real.cos u.arg := by
      rw [Complex.cos_arg hu0]
      exact div_pos hre (norm_pos_iff.mpr hu0)
    have hneg_ge : Real.pi / 2 ≤ -u.arg := by linarith
    have hneg_le : -u.arg ≤ Real.pi := by linarith [Complex.neg_pi_lt_arg u]
    have hcos_nonpos : Real.cos u.arg ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hneg_ge (by linarith [Real.pi_pos])
    linarith
  have hexp : Complex.exp (Complex.log u + I * (Real.pi / 2)) = I * u := by
    rw [Complex.exp_add, Complex.exp_log hu0]
    have : Complex.exp (I * (Real.pi / 2)) = I := by
      rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    rw [this, mul_comm]
  have him_gt : -Real.pi < (Complex.log u + I * (Real.pi / 2)).im := by
    simp only [add_im, log_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, div_ofNat_re,
      div_ofNat_im, zero_mul, one_mul, zero_add]
    linarith [Real.pi_pos]
  have him_le : (Complex.log u + I * (Real.pi / 2)).im ≤ Real.pi := by
    simp only [add_im, log_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, div_ofNat_re,
      div_ofNat_im, zero_mul, one_mul, zero_add]
    linarith [Real.pi_pos]
  have hlog : Complex.log (I * u) = Complex.log u + I * (Real.pi / 2) := by
    rw [← hexp, Complex.log_exp him_gt him_le]
  rw [hlog]; ring

/-- Fundamental theorem of calculus for `log(c * (t - w))` along a horizontal segment. -/
lemma integral_inv_horiz {a b y : ℝ} {z c : ℂ} (_hab : a ≤ b)
    (hslit : ∀ x ∈ uIcc a b, c * ((x : ℂ) + (y : ℂ) * I - z) ∈ slitPlane) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - z)⁻¹) =
      Complex.log (c * ((b : ℂ) + (y : ℂ) * I - z)) -
      Complex.log (c * ((a : ℂ) + (y : ℂ) * I - z)) := by
  have hc0 : c ≠ 0 := by
    intro hc
    have h := hslit a left_mem_uIcc
    simp [hc, Complex.zero_notMem_slitPlane] at h
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.log (c * ((t : ℂ) + (y : ℂ) * I - z)))
        (((x : ℂ) + (y : ℂ) * I - z)⁻¹) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I - z) 1 x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).sub_const z
    have h2 : HasDerivAt (fun t : ℝ => c * ((t : ℂ) + (y : ℂ) * I - z)) c x := by
      simpa using h1.const_mul c
    have h4 : HasDerivAt (fun t : ℝ => Complex.log (c * ((t : ℂ) + (y : ℂ) * I - z)))
        ((c * ((x : ℂ) + (y : ℂ) * I - z))⁻¹ * c) x :=
      HasDerivAt.comp x (Complex.hasDerivAt_log (hslit x hx)) h2
    have hne : (x : ℂ) + (y : ℂ) * I - z ≠ 0 := by
      intro h0
      have h := hslit x hx
      rw [h0, mul_zero] at h
      exact Complex.zero_notMem_slitPlane h
    convert h4 using 1
    field_simp [hc0, hne]
  have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.inv₀ ?_ ?_
    · exact (Complex.continuous_ofReal.continuousOn.add continuousOn_const).sub continuousOn_const
    · intro x hx h0
      have h := hslit x hx
      rw [h0, mul_zero] at h
      exact Complex.zero_notMem_slitPlane h
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Fundamental theorem of calculus for `log(c * (x + t * I - z))` along a vertical segment. -/
lemma integral_inv_vert {c₀ d₀ x : ℝ} {z c : ℂ} (_hcd : c₀ ≤ d₀)
    (hslit : ∀ y ∈ uIcc c₀ d₀, c * ((x : ℂ) + (y : ℂ) * I - z) ∈ slitPlane) :
    I * (∫ y : ℝ in c₀..d₀, ((x : ℂ) + (y : ℂ) * I - z)⁻¹) =
      Complex.log (c * ((x : ℂ) + (d₀ : ℂ) * I - z)) -
      Complex.log (c * ((x : ℂ) + (c₀ : ℂ) * I - z)) := by
  have hc0 : c ≠ 0 := by
    intro hc
    have h := hslit c₀ left_mem_uIcc
    simp [hc, Complex.zero_notMem_slitPlane] at h
  have hderiv : ∀ y ∈ uIcc c₀ d₀,
      HasDerivAt (fun t : ℝ => Complex.log (c * ((x : ℂ) + (t : ℂ) * I - z)))
        (I * ((x : ℂ) + (y : ℂ) * I - z)⁻¹) y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I - z) I y := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).sub_const z
    have h2 : HasDerivAt (fun t : ℝ => c * ((x : ℂ) + (t : ℂ) * I - z)) (c * I) y := by
      simpa using h1.const_mul c
    have h4 : HasDerivAt (fun t : ℝ => Complex.log (c * ((x : ℂ) + (t : ℂ) * I - z)))
        ((c * ((x : ℂ) + (y : ℂ) * I - z))⁻¹ * (c * I)) y :=
      HasDerivAt.comp y (Complex.hasDerivAt_log (hslit y hy)) h2
    have hne : (x : ℂ) + (y : ℂ) * I - z ≠ 0 := by
      intro h0
      have h := hslit y hy
      rw [h0, mul_zero] at h
      exact Complex.zero_notMem_slitPlane h
    convert h4 using 1
    field_simp [hc0, hne]
  have hint : IntervalIntegrable (fun y : ℝ => I * ((x : ℂ) + (y : ℂ) * I - z)⁻¹) volume c₀ d₀ := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ ?_)
    · exact (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).sub
        continuousOn_const
    · intro y hy h0
      have h := hslit y hy
      rw [h0, mul_zero] at h
      exact Complex.zero_notMem_slitPlane h
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Boundary rectangle integral of `(ζ - z)⁻¹` equals `2 * π * I` for `z ∈ ORect a b c d`. -/
lemma boundaryRect_inv_sub {a b c d : ℝ} {z : ℂ} (hz : z ∈ ORect a b c d) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹) -
    (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹) +
    I * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹) -
    I * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹) = 2 * Real.pi * I := by
  rcases hz with ⟨ha, hb, hc, hd⟩
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hbot := integral_inv_horiz (a := a) (b := b) (y := c) (z := z) (c := I) hab (fun x _ => by
    left; simp; linarith)
  have htop := integral_inv_horiz (a := a) (b := b) (y := d) (z := z) (c := -I) hab (fun x _ => by
    left; simp; linarith)
  have hright := integral_inv_vert (c₀ := c) (d₀ := d) (x := b) (z := z) (c := 1) hcd (fun y _ => by
    left; simp; linarith)
  have hleft := integral_inv_vert (c₀ := c) (d₀ := d) (x := a) (z := z) (c := -1) hcd (fun y _ => by
    left; simp; linarith)
  rw [hbot, htop, hright, hleft]
  set w1 : ℂ := (b : ℂ) + (d : ℂ) * I - z
  set w2 : ℂ := (a : ℂ) + (d : ℂ) * I - z
  set w3 : ℂ := (a : ℂ) + (c : ℂ) * I - z
  set w4 : ℂ := (b : ℂ) + (c : ℂ) * I - z
  have c4 : Complex.log (I * w4) - Complex.log (1 * w4) = I * (Real.pi / 2) := by
    rw [one_mul]
    exact log_I_mul_of_re_pos_im_neg (by simp [w4]; linarith) (by simp [w4]; linarith)
  have c1 : Complex.log (1 * w1) - Complex.log (-I * w1) = I * (Real.pi / 2) := by
    have h := log_I_mul_of_re_pos_im_neg (u := -I * w1)
      (by simp [w1]; linarith) (by simp [w1]; linarith)
    have hmul : I * (-I * w1) = 1 * w1 := by
      calc I * (-I * w1) = -(I * I) * w1 := by ring
        _ = 1 * w1 := by rw [I_mul_I]; ring
    rwa [hmul] at h
  have c2 : Complex.log (-I * w2) - Complex.log (-1 * w2) = I * (Real.pi / 2) := by
    have h := log_I_mul_of_re_pos_im_neg (u := -1 * w2)
      (by simp [w2]; linarith) (by simp [w2]; linarith)
    have hmul : I * (-1 * w2) = -I * w2 := by ring
    rwa [hmul] at h
  have c3 : Complex.log (-1 * w3) - Complex.log (I * w3) = I * (Real.pi / 2) := by
    have h := log_I_mul_of_re_pos_im_neg (u := I * w3)
      (by simp [w3]; linarith) (by simp [w3]; linarith)
    have hmul : I * (I * w3) = -1 * w3 := by
      calc I * (I * w3) = (I * I) * w3 := by ring
        _ = -1 * w3 := by rw [I_mul_I]
    rwa [hmul] at h
  calc (Complex.log (I * w4) - Complex.log (I * w3)) -
        (Complex.log (-I * w1) - Complex.log (-I * w2)) +
        (Complex.log (1 * w1) - Complex.log (1 * w4)) -
        (Complex.log (-1 * w2) - Complex.log (-1 * w3))
      = (Complex.log (I * w4) - Complex.log (1 * w4)) +
        (Complex.log (1 * w1) - Complex.log (-I * w1)) +
        (Complex.log (-I * w2) - Complex.log (-1 * w2)) +
        (Complex.log (-1 * w3) - Complex.log (I * w3)) := by ring
    _ = I * (Real.pi / 2) + I * (Real.pi / 2) + I * (Real.pi / 2) + I * (Real.pi / 2) := by
        rw [c4, c1, c2, c3]
    _ = 2 * Real.pi * I := by ring

/-- Cauchy integral formula on a rectangle for Banach-space-valued holomorphic functions. -/
theorem cauchy_rect_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b c d : ℝ} {f : ℂ → E} (hfc : ContinuousOn f (CRect a b c d))
    (hfd : DifferentiableOn ℂ f (ORect a b c d)) {z : ℂ} (hz : z ∈ ORect a b c d) :
    (2 * (Real.pi : ℂ) * I) • f z =
      (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I)) +
      I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((a : ℂ) + (y : ℂ) * I)) := by
  have hab : a ≤ b := (hz.1.trans hz.2.1).le
  have hcd : c ≤ d := (hz.2.2.1.trans hz.2.2.2).le
  let g : ℂ → E := fun ζ => if ζ = z then deriv f z else (ζ - z)⁻¹ • (f ζ - f z)
  have hfd_z : DifferentiableAt ℂ f z := hfd.differentiableAt ((isOpen_ORect a b c d).mem_nhds hz)
  have hgc : ContinuousOn g (CRect a b c d) := by
    intro ζ hζ
    by_cases hζz : ζ = z
    · subst hζz
      have hlim : Tendsto g (𝓝[≠] ζ) (𝓝 (deriv f ζ)) := by
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hfd_z.hasDerivAt)
        refine hslope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w ≠ ζ := hw
        simp only [g, hne, ↓reduceIte, slope_def_module]
      have hcont : ContinuousAt g ζ :=
        continuousAt_iff_punctured_nhds.mpr (by simpa [g] using hlim)
      exact hcont.continuousWithinAt
    · have hcont_inv : ContinuousWithinAt (fun w => (w - z)⁻¹ • (f w - f z)) (CRect a b c d) ζ := by
        refine ContinuousWithinAt.smul ?_ ((hfc ζ hζ).sub continuousWithinAt_const)
        exact ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr hζz))
      refine hcont_inv.congr_of_eventuallyEq ?_ (by simp [g, hζz])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hζz)] with w hw
      simp [g, hw]
  have hgd : ∀ w ∈ Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d) \ {z},
      DifferentiableAt ℂ g w := by
    intro w ⟨hw, hwz⟩
    rw [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd, ← ORect_eq_reProdIm] at hw
    have hwne : w ≠ z := by simpa using hwz
    have hdw : DifferentiableAt ℂ f w := hfd.differentiableAt ((isOpen_ORect a b c d).mem_nhds hw)
    have hdiff : DifferentiableAt ℂ (fun ζ => (ζ - z)⁻¹ • (f ζ - f z)) w :=
      ((differentiableAt_id.sub_const z).inv (sub_ne_zero.mpr hwne)).smul (hdw.sub_const (f z))
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hwne] with ζ hζ
    simp [g, hζ]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    g ⟨a, c⟩ ⟨b, d⟩ {z} (countable_singleton z)
    (by
      have heq : uIcc a b ×ℂ uIcc c d = CRect a b c d := by
        rw [CRect_eq_reProdIm, uIcc_of_le hab, uIcc_of_le hcd]
      simpa [heq] using hgc)
    (by simpa using hgd)
  -- Helper to rewrite each edge integral of `g` into `(ζ - z)⁻¹ • f ζ - (ζ - z)⁻¹ • f z`
  have edge_horiz : ∀ y : ℝ, y ∈ ({c, d} : Set ℝ) →
      (∫ x : ℝ in a..b, g ((x : ℂ) + (y : ℂ) * I)) =
        (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I)) -
        (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - z)⁻¹) • f z := by
    intro y hy
    have hne : ∀ x ∈ uIcc a b, (x : ℂ) + (y : ℂ) * I ≠ z := by
      intro x _ h0
      have him : y = z.im := by simpa using congrArg Complex.im h0
      rcases hy with rfl | rfl <;> linarith [hz.2.2.1, hz.2.2.2]
    have hmem : ∀ x ∈ uIcc a b, (x : ℂ) + (y : ℂ) * I ∈ CRect a b c d := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      rcases hy with rfl | rfl
      · exact ⟨by simpa using hx.1, by simpa using hx.2, by simp, by simpa using hcd⟩
      · exact ⟨by simpa using hx.1, by simpa using hx.2, by simpa using hcd, by simp⟩
    have hcongr : EqOn (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I))
        (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I) -
          ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f z) (uIcc a b) := by
      intro x hx
      simp only [g, hne x hx, ↓reduceIte, smul_sub]
    rw [intervalIntegral.integral_congr hcongr]
    have hcont1 : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I))
        (uIcc a b) := by
      refine ContinuousOn.smul ?_ (hfc.comp ?_ hmem)
      · exact ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).sub continuousOn_const).inv₀
          (fun x hx => sub_ne_zero.mpr (hne x hx))
      · exact Complex.continuous_ofReal.continuousOn.add continuousOn_const
    have hcont2 : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹) (uIcc a b) :=
      ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).sub continuousOn_const).inv₀
        (fun x hx => sub_ne_zero.mpr (hne x hx))
    have hcont2' : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f z) (uIcc a b) :=
      hcont2.smul continuousOn_const
    rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2'.intervalIntegrable]
    rw [intervalIntegral.integral_smul_const]
  have edge_vert : ∀ x : ℝ, x ∈ ({a, b} : Set ℝ) →
      (∫ y : ℝ in c..d, g ((x : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - z)⁻¹) • f z := by
    intro x hx
    have hne : ∀ y ∈ uIcc c d, (x : ℂ) + (y : ℂ) * I ≠ z := by
      intro y _ h0
      have hre : x = z.re := by simpa using congrArg Complex.re h0
      rcases hx with rfl | rfl <;> linarith [hz.1, hz.2.1]
    have hmem : ∀ y ∈ uIcc c d, (x : ℂ) + (y : ℂ) * I ∈ CRect a b c d := by
      intro y hy
      rw [uIcc_of_le hcd] at hy
      rcases hx with rfl | rfl
      · exact ⟨by simp, by simpa using hab, by simpa using hy.1, by simpa using hy.2⟩
      · exact ⟨by simpa using hab, by simp, by simpa using hy.1, by simpa using hy.2⟩
    have hcongr : EqOn (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * I))
        (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I) -
          ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f z) (uIcc c d) := by
      intro y hy
      simp only [g, hne y hy, ↓reduceIte, smul_sub]
    rw [intervalIntegral.integral_congr hcongr]
    have hcont1 : ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (y : ℂ) * I))
        (uIcc c d) := by
      refine ContinuousOn.smul ?_ (hfc.comp ?_ hmem)
      · exact ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).sub
          continuousOn_const).inv₀ (fun y hy => sub_ne_zero.mpr (hne y hy))
      · exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    have hcont2 : ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹) (uIcc c d) :=
      ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).sub
        continuousOn_const).inv₀ (fun y hy => sub_ne_zero.mpr (hne y hy))
    have hcont2' : ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I - z)⁻¹ • f z) (uIcc c d) :=
      hcont2.smul continuousOn_const
    rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2'.intervalIntegrable]
    rw [intervalIntegral.integral_smul_const]
  simp only at hrect
  rw [edge_horiz c (by simp), edge_horiz d (by simp),
      edge_vert b (by simp), edge_vert a (by simp)] at hrect
  have hinv := boundaryRect_inv_sub hz
  have hsmul : ((∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹) +
      I * (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹) -
      I * (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹)) • f z =
      (2 * (Real.pi : ℂ) * I) • f z := by
    rw [hinv]
  rw [← hsmul]
  simp only [sub_smul, add_smul, mul_smul] at hrect ⊢
  rw [smul_sub, smul_sub] at hrect
  set A1 := ∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)
  set A2 := ∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I)
  set A3 := I • ∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I)
  set A4 := I • ∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((a : ℂ) + (y : ℂ) * I)
  set B1 := (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹) • f z
  set B2 := (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹) • f z
  set B3 := I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹) • f z
  set B4 := I • (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹) • f z
  have heq : (A1 - A2 + A3 - A4) - (B1 - B2 + B3 - B4) = 0 := by
    rw [← hrect]; abel
  exact (sub_eq_zero.mp heq).symm

/-- Analyticity and norm bound for a 1D Cauchy-type line integral. -/
lemma analyticOnNhd_cauchy_line_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {u v : ℝ} (huv : u ≤ v) {γ : ℝ → ℂ} {g : ℝ → E}
    (hγ : ContinuousOn γ (Icc u v)) (hg : ContinuousOn g (Icc u v))
    {U : Set ℂ} (hU : IsOpen U) (hdisj : ∀ z ∈ U, ∀ t ∈ Icc u v, γ t ≠ z) :
    AnalyticOnNhd ℂ (fun z => ∫ t in u..v, (γ t - z)⁻¹ • g t) U := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => ?_) hU
  -- Find positive distance from `z₀` to `γ '' Icc u v`
  have hcomp : IsCompact (Icc u v) := isCompact_Icc
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ t ∈ Icc u v, 2 * δ ≤ ‖γ t - z₀‖ := by
    by_cases hne : (Icc u v).Nonempty
    · have hcont : ContinuousOn (fun t => ‖γ t - z₀‖) (Icc u v) :=
        (hγ.sub continuousOn_const).norm
      obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
      have hpos : 0 < ‖γ t₀ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj z₀ hz₀ t₀ ht₀))
      refine ⟨‖γ t₀ - z₀‖ / 2, half_pos hpos, fun t ht => ?_⟩
      have hle : ‖γ t₀ - z₀‖ ≤ ‖γ t - z₀‖ := hmin ht
      linarith
    · exact ⟨1, one_pos, fun t ht => (hne ⟨t, ht⟩).elim⟩
  obtain ⟨Mg, hMg⟩ : ∃ Mg : ℝ, ∀ t ∈ Icc u v, ‖g t‖ ≤ Mg := by
    obtain ⟨Mg, hMg⟩ := (hcomp.image_of_continuousOn hg).isBounded.subset_closedBall 0
    refine ⟨max Mg 0, fun t ht => ?_⟩
    have h := hMg (mem_image_of_mem g ht)
    simp only [mem_closedBall_zero_iff] at h
    exact h.trans (le_max_left _ _)
  have hMg_nn : 0 ≤ max Mg 0 := le_max_right _ _
  have hball : Metric.ball z₀ δ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδpos
  have hnorm_ge : ∀ z ∈ Metric.ball z₀ δ, ∀ t ∈ uIcc u v, δ ≤ ‖γ t - z‖ := by
    intro z hz t ht
    rw [uIcc_of_le huv] at ht
    have h1 := hδ t ht
    have h2 : ‖z - z₀‖ < δ := by simpa [dist_eq_norm] using hz
    have h3 : ‖γ t - z₀‖ ≤ ‖γ t - z‖ + ‖z - z₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (γ t - z) (z - z₀)
    linarith
  have hderiv : HasDerivAt (fun z => ∫ t in u..v, (γ t - z)⁻¹ • g t)
      (∫ t in u..v, ((γ t - z₀) ^ 2)⁻¹ • g t) z₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t => (γ t - z)⁻¹ • g t)
      (F' := fun z t => ((γ t - z) ^ 2)⁻¹ • g t)
      (bound := fun _ => (δ ^ 2)⁻¹ * max Mg 0)
      hball ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hball] with z hz
      have hc : ContinuousOn (fun t => (γ t - z)⁻¹ • g t) (uIcc u v) := by
        rw [uIcc_of_le huv]
        refine ContinuousOn.smul ?_ hg
        exact (hγ.sub continuousOn_const).inv₀ fun t ht h0 => by
          have h := hnorm_ge z hz t (by rwa [uIcc_of_le huv])
          have h0' : γ t - z = 0 := h0
          rw [h0', norm_zero] at h; linarith
      exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hc : ContinuousOn (fun t => (γ t - z₀)⁻¹ • g t) (uIcc u v) := by
        rw [uIcc_of_le huv]
        refine ContinuousOn.smul ?_ hg
        exact (hγ.sub continuousOn_const).inv₀ fun t ht => sub_ne_zero.mpr (hdisj z₀ hz₀ t ht)
      exact hc.intervalIntegrable
    · have hc : ContinuousOn (fun t => ((γ t - z₀) ^ 2)⁻¹ • g t) (uIcc u v) := by
        rw [uIcc_of_le huv]
        refine ContinuousOn.smul ?_ hg
        exact ((hγ.sub continuousOn_const).pow 2).inv₀ fun t ht =>
          pow_ne_zero 2 (sub_ne_zero.mpr (hdisj z₀ hz₀ t ht))
      exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine ae_of_all _ fun t ht => fun z hz => ?_
      have ht' : t ∈ uIcc u v := Set.uIoc_subset_uIcc ht
      have hge := hnorm_ge z hz t ht'
      have ht'' : t ∈ Icc u v := by rwa [uIcc_of_le huv] at ht'
      rw [norm_smul, norm_inv, norm_pow]
      have h1 : (‖γ t - z‖ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hδpos) (pow_le_pow_left₀ hδpos.le hge 2)
      exact mul_le_mul h1 ((hMg t ht'').trans (le_max_left _ _)) (norm_nonneg _)
        (inv_nonneg.mpr (sq_nonneg _))
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun t ht => fun z hz => ?_
      have ht' : t ∈ uIcc u v := Set.uIoc_subset_uIcc ht
      have hne : γ t - z ≠ 0 := by
        intro h0
        have h := hnorm_ge z hz t ht'
        rw [h0, norm_zero] at h; linarith
      have hd1 : HasDerivAt (fun w => (γ t - w)⁻¹) (((γ t - z) ^ 2)⁻¹) z := by
        have hsub : HasDerivAt (fun w => γ t - w) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub (γ t)
        have hinv := hsub.inv hne
        rw [neg_neg, one_div] at hinv
        exact hinv
      exact hd1.smul_const (g t)
  exact hderiv.differentiableAt.differentiableWithinAt

lemma norm_cauchy_line_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : ℝ} (huv : u ≤ v) {γ : ℝ → ℂ} {g : ℝ → E}
    {z : ℂ} {δ M₀ : ℝ} (hδ : 0 < δ) (_hM₀ : 0 ≤ M₀)
    (hdist : ∀ t ∈ Icc u v, δ ≤ ‖γ t - z‖) (hbound : ∀ t ∈ Icc u v, ‖g t‖ ≤ M₀) :
    ‖∫ t in u..v, (γ t - z)⁻¹ • g t‖ ≤ (v - u) * δ⁻¹ * M₀ := by
  have hle : ∀ t ∈ uIoc u v, ‖(γ t - z)⁻¹ • g t‖ ≤ δ⁻¹ * M₀ := by
    intro t ht
    have ht' : t ∈ Icc u v := by
      rw [uIoc_of_le huv] at ht
      exact ⟨ht.1.le, ht.2⟩
    rw [norm_smul, norm_inv]
    exact mul_le_mul (inv_anti₀ hδ (hdist t ht')) (hbound t ht') (norm_nonneg _)
      (inv_nonneg.mpr hδ.le)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h
  linarith

/-- Additive splitting of a holomorphic function on a rectangle `CRect a b c d`. -/
noncomputable def splitL1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b c d : ℝ) (f : ℂ → E) (z : ℂ) : E :=
  (2 * (Real.pi : ℂ) * I)⁻¹ •
    ((∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)) -
     (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I)) +
     I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I)))

noncomputable def splitL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a c d : ℝ) (f : ℂ → E) (z : ℂ) : E :=
  (2 * (Real.pi : ℂ) * I)⁻¹ •
    (-(I • (∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((a : ℂ) + (y : ℂ) * I))))

lemma splitL1_add_splitL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b c d : ℝ} {f : ℂ → E} (hfc : ContinuousOn f (CRect a b c d))
    (hfd : DifferentiableOn ℂ f (ORect a b c d)) {z : ℂ} (hz : z ∈ ORect a b c d) :
    splitL1 a b c d f z + splitL2 a c d f z = f z := by
  have h := cauchy_rect_formula hfc hfd hz
  have hne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold splitL1 splitL2
  rw [← smul_add, ← sub_eq_add_neg, ← h, inv_smul_smul₀ hne]

lemma analyticOnNhd_splitL1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℂ → E} (hfc : ContinuousOn f (CRect a b c d)) :
    AnalyticOnNhd ℂ (splitL1 a b c d f) {z : ℂ | z.re < b ∧ c < z.im ∧ z.im < d} := by
  set U := {z : ℂ | z.re < b ∧ c < z.im ∧ z.im < d}
  have hU : IsOpen U := by
    have : U = (Complex.re ⁻¹' Iio b) ∩ ((Complex.im ⁻¹' Ioi c) ∩ (Complex.im ⁻¹' Iio d)) := by
      ext z; simp [U]
    rw [this]
    exact (isOpen_Iio.preimage Complex.continuous_re).inter
      ((isOpen_Ioi.preimage Complex.continuous_im).inter (isOpen_Iio.preimage Complex.continuous_im))
  have h1 : AnalyticOnNhd ℂ (fun z => ∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)) U := by
    apply analyticOnNhd_cauchy_line_integral hab
      (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
      (hfc.comp (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
        (fun x hx => ⟨by simpa using hx.1, by simpa using hx.2, by simp, by simpa using hcd⟩))
      hU
    intro z hz t _ h0
    have : c = z.im := by simpa using congrArg Complex.im h0
    linarith [hz.2.1]
  have h2 : AnalyticOnNhd ℂ (fun z => ∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I)) U := by
    apply analyticOnNhd_cauchy_line_integral hab
      (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
      (hfc.comp (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
        (fun x hx => ⟨by simpa using hx.1, by simpa using hx.2, by simpa using hcd, by simp⟩))
      hU
    intro z hz t _ h0
    have : d = z.im := by simpa using congrArg Complex.im h0
    linarith [hz.2.2]
  have h3 : AnalyticOnNhd ℂ (fun z => ∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I)) U := by
    apply analyticOnNhd_cauchy_line_integral hcd
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      (hfc.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        (fun y hy => ⟨by simpa using hab, by simp, by simpa using hy.1, by simpa using hy.2⟩))
      hU
    intro z hz t _ h0
    have : b = z.re := by simpa using congrArg Complex.re h0
    linarith [hz.1]
  exact analyticOnNhd_const.smul ((h1.sub h2).add (analyticOnNhd_const.smul h3))

lemma analyticOnNhd_splitL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℂ → E} (hfc : ContinuousOn f (CRect a b c d)) :
    AnalyticOnNhd ℂ (splitL2 a c d f) {z : ℂ | a < z.re} := by
  set U := {z : ℂ | a < z.re}
  have hU : IsOpen U := isOpen_Ioi.preimage Complex.continuous_re
  have h4 : AnalyticOnNhd ℂ (fun z => ∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((a : ℂ) + (y : ℂ) * I)) U := by
    apply analyticOnNhd_cauchy_line_integral hcd
      (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      (hfc.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        (fun y hy => ⟨by simp, by simpa using hab, by simpa using hy.1, by simpa using hy.2⟩))
      hU
    intro z hz t _ h0
    have : a = z.re := by simpa using congrArg Complex.re h0
    have hza : a < z.re := hz
    linarith
  exact analyticOnNhd_const.smul (analyticOnNhd_const.smul h4).neg

lemma norm_splitL1_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b c d δ M₀ : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hδ : 0 < δ) (hM₀ : 0 ≤ M₀)
    {f : ℂ → E} (hf : ∀ z ∈ CRect a b c d, ‖f z‖ ≤ M₀)
    {z : ℂ} (hzre : z.re ≤ b - δ) (hzim1 : c + δ ≤ z.im) (hzim2 : z.im ≤ d - δ) :
    ‖splitL1 a b c d f z‖ ≤ ((2 * (b - a) + (d - c)) / (2 * Real.pi * δ)) * M₀ := by
  unfold splitL1
  rw [norm_smul, norm_inv]
  have hpi : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  rw [hpi]
  have h1 : ‖∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)‖ ≤
      (b - a) * δ⁻¹ * M₀ := by
    refine norm_cauchy_line_integral_le hab hδ hM₀ (fun x _ => ?_) (fun x hx => hf _ ?_)
    · calc δ ≤ z.im - c := by linarith
        _ ≤ |c - z.im| := by rw [abs_sub_comm]; exact le_abs_self _
        _ = |((x : ℂ) + (c : ℂ) * I - z).im| := by simp
        _ ≤ ‖(x : ℂ) + (c : ℂ) * I - z‖ := Complex.abs_im_le_norm _
    · exact ⟨by simpa using hx.1, by simpa using hx.2, by simp, by simpa using hcd⟩
  have h2 : ‖∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I)‖ ≤
      (b - a) * δ⁻¹ * M₀ := by
    refine norm_cauchy_line_integral_le hab hδ hM₀ (fun x _ => ?_) (fun x hx => hf _ ?_)
    · calc δ ≤ d - z.im := by linarith
        _ ≤ |d - z.im| := le_abs_self _
        _ = |((x : ℂ) + (d : ℂ) * I - z).im| := by simp
        _ ≤ ‖(x : ℂ) + (d : ℂ) * I - z‖ := Complex.abs_im_le_norm _
    · exact ⟨by simpa using hx.1, by simpa using hx.2, by simpa using hcd, by simp⟩
  have h3 : ‖I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I))‖ ≤
      (d - c) * δ⁻¹ * M₀ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine norm_cauchy_line_integral_le hcd hδ hM₀ (fun y _ => ?_) (fun y hy => hf _ ?_)
    · calc δ ≤ b - z.re := by linarith
        _ ≤ |b - z.re| := le_abs_self _
        _ = |((b : ℂ) + (y : ℂ) * I - z).re| := by simp
        _ ≤ ‖(b : ℂ) + (y : ℂ) * I - z‖ := Complex.abs_re_le_norm _
    · exact ⟨by simpa using hab, by simp, by simpa using hy.1, by simpa using hy.2⟩
  have hsum : ‖(∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I)) +
      I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I))‖ ≤
      (2 * (b - a) + (d - c)) * δ⁻¹ * M₀ := by
    calc _ ≤ ‖(∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)) -
              (∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I))‖ +
            ‖I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I))‖ :=
          norm_add_le _ _
      _ ≤ (‖∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (c : ℂ) * I)‖ +
            ‖∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - z)⁻¹ • f ((x : ℂ) + (d : ℂ) * I)‖) +
            ‖I • (∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((b : ℂ) + (y : ℂ) * I))‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((b - a) * δ⁻¹ * M₀ + (b - a) * δ⁻¹ * M₀) + (d - c) * δ⁻¹ * M₀ := by linarith
      _ = (2 * (b - a) + (d - c)) * δ⁻¹ * M₀ := by ring
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * ((2 * (b - a) + (d - c)) * δ⁻¹ * M₀) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity))
    _ = ((2 * (b - a) + (d - c)) / (2 * Real.pi * δ)) * M₀ := by ring

lemma norm_splitL2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b c d δ M₀ : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hδ : 0 < δ) (hM₀ : 0 ≤ M₀)
    {f : ℂ → E} (hf : ∀ z ∈ CRect a b c d, ‖f z‖ ≤ M₀)
    {z : ℂ} (hzre : a + δ ≤ z.re) :
    ‖splitL2 a c d f z‖ ≤ ((d - c) / (2 * Real.pi * δ)) * M₀ := by
  unfold splitL2
  rw [norm_smul, norm_inv, norm_neg, norm_smul, Complex.norm_I, one_mul]
  have hpi : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  rw [hpi]
  have h4 : ‖∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - z)⁻¹ • f ((a : ℂ) + (y : ℂ) * I)‖ ≤
      (d - c) * δ⁻¹ * M₀ := by
    refine norm_cauchy_line_integral_le hcd hδ hM₀ (fun y _ => ?_) (fun y hy => hf _ ?_)
    · calc δ ≤ z.re - a := by linarith
        _ ≤ |a - z.re| := by rw [abs_sub_comm]; exact le_abs_self _
        _ = |((a : ℂ) + (y : ℂ) * I - z).re| := by simp
        _ ≤ ‖(a : ℂ) + (y : ℂ) * I - z‖ := Complex.abs_re_le_norm _
    · exact ⟨by simp, by simpa using hab, by simpa using hy.1, by simpa using hy.2⟩
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * ((d - c) * δ⁻¹ * M₀) :=
        mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr (by positivity))
    _ = ((d - c) / (2 * Real.pi * δ)) * M₀ := by ring

/-! ### Section 2: Small-Matrix Cartan Splitting via Quadratic-Shrinking Iteration -/

lemma isUnit_of_norm_sub_one_lt_one {A : Type*} [NormedRing A] [CompleteSpace A]
    {x : A} (hx : ‖x - 1‖ < 1) : IsUnit x := by
  have h : ‖1 - x‖ < 1 := by rwa [norm_sub_rev]
  simpa using (Units.oneSub (1 - x) h).isUnit

/-- Uniform convergence of a sequence with geometrically bounded successive differences. -/
lemma tendstoUniformlyOn_of_geom_diff {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {G : ℕ → α → E} {S : Set α} {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdiff : ∀ k, ∀ z ∈ S, ‖G (k + 1) z - G k z‖ ≤ C * r ^ k) :
    ∃ Q : α → E, TendstoUniformlyOn G Q atTop S := by
  have htel_aux : ∀ {G' : ℕ → E} {m n : ℕ}, m ≤ n →
      G' n - G' m = ∑ k ∈ Finset.Ico m n, (G' (k + 1) - G' k) := by
    intro G' m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, ← ih]
      abel
  have hbound : ∀ m n, m ≤ n → ∀ z ∈ S, ‖G n z - G m z‖ ≤ C * r ^ m / (1 - r) := by
    intro m n hmn z hz
    have htel : G n z - G m z = ∑ k ∈ Finset.Ico m n, (G (k + 1) z - G k z) :=
      htel_aux (G' := fun k => G k z) hmn
    have hsum : ‖G n z - G m z‖ ≤ ∑ k ∈ Finset.Ico m n, C * r ^ k := by
      rw [htel]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hdiff k z hz)
    have hgeom : ∑ k ∈ Finset.Ico m n, r ^ k ≤ r ^ m / (1 - r) := by
      have h1 : (1 - r) * ∑ k ∈ Finset.Ico m n, r ^ k = r ^ m - r ^ n := by
        have h2 : ∑ k ∈ Finset.Ico m n, (r ^ k - r ^ (k + 1)) = r ^ m - r ^ n := by
          clear htel hsum
          induction n, hmn using Nat.le_induction with
          | base => simp
          | succ n hmn ih =>
            rw [Finset.sum_Ico_succ_top hmn, ih]
            ring
        calc (1 - r) * ∑ k ∈ Finset.Ico m n, r ^ k
            = ∑ k ∈ Finset.Ico m n, (1 - r) * r ^ k := Finset.mul_sum ..
          _ = ∑ k ∈ Finset.Ico m n, (r ^ k - r ^ (k + 1)) := by
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = r ^ m - r ^ n := h2
      have hpos : 0 < 1 - r := sub_pos.mpr hr1
      rw [le_div_iff₀ hpos, mul_comm, h1]
      linarith [pow_nonneg hr0 n]
    calc ‖G n z - G m z‖ ≤ ∑ k ∈ Finset.Ico m n, C * r ^ k := hsum
      _ = C * ∑ k ∈ Finset.Ico m n, r ^ k := (Finset.mul_sum ..).symm
      _ ≤ C * (r ^ m / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hC
      _ = C * r ^ m / (1 - r) := by ring
  have hcauchy : ∀ z ∈ S, CauchySeq (fun k => G k z) := by
    intro z hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun m : ℕ => C * r ^ m / (1 - r)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => r ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      simpa using (h1.const_mul C).div_const (1 - r)
    obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 ε hε |>.exists_forall_of_atTop
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [dist_eq_norm, norm_sub_rev]
      exact (hbound m n hmn z hz).trans_lt (hN m hm)
    · rw [dist_eq_norm]
      exact (hbound n m hnm z hz).trans_lt (hN n hn)
  choose Q hQ using fun z : S => cauchySeq_tendsto_of_complete (hcauchy z.1 z.2)
  classical
  let Q' : α → E := fun z => if hz : z ∈ S then Q ⟨z, hz⟩ else 0
  refine ⟨Q', ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun m : ℕ => C * r ^ m / (1 - r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => r ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa using (h1.const_mul C).div_const (1 - r)
  obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 (ε / 2) (half_pos hε) |>.exists_forall_of_atTop
  filter_upwards [Filter.eventually_ge_atTop N] with m hm z hz
  have hlim : Tendsto (fun n => ‖G n z - G m z‖) atTop (𝓝 ‖Q' z - G m z‖) := by
    have hq : Tendsto (fun n => G n z) atTop (𝓝 (Q' z)) := by
      simpa [Q', hz] using hQ ⟨z, hz⟩
    exact (hq.sub tendsto_const_nhds).norm
  have hle : ‖Q' z - G m z‖ ≤ C * r ^ m / (1 - r) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop m] with n hn
    exact hbound m n hn z hz
  rw [dist_eq_norm]
  exact hle.trans_lt ((hN m hm).trans (half_lt_self hε))

/-- Small-matrix Cartan splitting via quadratic-shrinking 1D Cauchy iteration. -/
theorem small_cartan_split {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (h1 : ‖(1 : A)‖ ≤ 1)
    {a₁ a₂ a₂' b₁' b₁ b₂ c c' d' d : ℝ}
    (ha₁ : a₁ < a₂) (ha₂ : a₂ < a₂') (hab : a₂' < b₁') (hb₁ : b₁' < b₁) (hb₂ : b₁ < b₂)
    (hc : c < c') (hcd : c' < d') (hd : d' < d) :
    ∃ ε > 0, ∀ (F : ℂ → A),
      ContinuousOn F (CRect a₂ b₁ c d) →
      DifferentiableOn ℂ F (ORect a₂ b₁ c d) →
      (∀ z ∈ CRect a₂ b₁ c d, ‖F z - 1‖ ≤ ε) →
      ∃ (F₁ F₂ : ℂ → A),
        AnalyticOnNhd ℂ F₁ (ORect a₁ b₁' c' d') ∧
        AnalyticOnNhd ℂ F₂ (ORect a₂' b₂ c' d') ∧
        (∀ z ∈ ORect a₁ b₁' c' d', IsUnit (F₁ z)) ∧
        (∀ z ∈ ORect a₂' b₂ c' d', IsUnit (F₂ z)) ∧
        (∀ z ∈ ORect a₂' b₁' c' d', F z = F₁ z * Ring.inverse (F₂ z)) := by
  let δ : ℝ := min (min (a₂' - a₂) (b₁ - b₁')) (min (c' - c) (d - d'))
  have hδ : 0 < δ := by
    simp only [δ, lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hδ_a : δ ≤ a₂' - a₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_b : δ ≤ b₁ - b₁' := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_c : δ ≤ c' - c := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_d : δ ≤ d - d' := (min_le_right _ _).trans (min_le_right _ _)
  let P : ℝ := 2 * (b₁ - a₂) + (d - c)
  have hP : 0 < P := by simp only [P]; linarith
  let C₀ : ℝ := max 1 (P / (Real.pi * δ))
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀_ge1
  have hC₀_ge : P / (Real.pi * δ) ≤ C₀ := le_max_right _ _
  let ε : ℝ := 1 / (64 * C₀ ^ 2)
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, fun F hFc hFd hFnorm => ?_⟩
  let s : ℕ → ℝ := fun k => δ * (1 - (1 / 2 : ℝ) ^ k)
  let ax : ℕ → ℝ := fun k => a₂ + s k
  let bx : ℕ → ℝ := fun k => b₁ - s k
  let cx : ℕ → ℝ := fun k => c + s k
  let dx : ℕ → ℝ := fun k => d - s k
  have hs_lt : ∀ k, s k < δ := fun k => by
    simp only [s]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    nlinarith
  have hs_nonneg : ∀ k, 0 ≤ s k := fun k => by
    simp only [s]
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hs_step : ∀ k, s (k + 1) = s k + δ / 2 ^ (k + 1) := fun k => by
    simp only [s]
    rw [pow_succ, one_div, inv_pow]
    ring
  have hax_lt : ∀ k, ax k < a₂' := fun k => by simp only [ax]; linarith [hs_lt k]
  have hbx_gt : ∀ k, b₁' < bx k := fun k => by simp only [bx]; linarith [hs_lt k]
  have hcx_lt : ∀ k, cx k < c' := fun k => by simp only [cx]; linarith [hs_lt k]
  have hdx_gt : ∀ k, d' < dx k := fun k => by simp only [dx]; linarith [hs_lt k]
  have habx : ∀ k, ax k ≤ bx k := fun k => by linarith [hax_lt k, hbx_gt k]
  have hcdx : ∀ k, cx k ≤ dx k := fun k => by linarith [hcx_lt k, hdx_gt k]
  -- Define the sequence `h k`, `u1 k`, `u2 k`
  let h : ℕ → ℂ → A := Nat.rec (fun z => F z - 1)
    (fun k hk z =>
      (1 - splitL1 (ax k) (bx k) (cx k) (dx k) hk z) * (1 + hk z) *
      (1 - splitL2 (ax k) (cx k) (dx k) hk z) - 1)
  let u1 : ℕ → ℂ → A := fun k => splitL1 (ax k) (bx k) (cx k) (dx k) (h k)
  let u2 : ℕ → ℂ → A := fun k => splitL2 (ax k) (cx k) (dx k) (h k)
  have hh0 : h 0 = fun z => F z - 1 := rfl
  have hh_succ : ∀ k z, h (k + 1) z = (1 - u1 k z) * (1 + h k z) * (1 - u2 k z) - 1 :=
    fun _ _ => rfl
  -- Key splitter bound at step k
  have hconst_le : ∀ k, (2 * (bx k - ax k) + (dx k - cx k)) / (2 * Real.pi * (δ / 2 ^ (k + 1))) ≤
      C₀ * 2 ^ k := fun k => by
    have hP_le : 2 * (bx k - ax k) + (dx k - cx k) ≤ P := by
      simp only [ax, bx, cx, dx, P]; linarith [hs_nonneg k]
    have hden_pos : 0 < 2 * Real.pi * (δ / 2 ^ (k + 1)) := by positivity
    calc (2 * (bx k - ax k) + (dx k - cx k)) / (2 * Real.pi * (δ / 2 ^ (k + 1)))
        ≤ P / (2 * Real.pi * (δ / 2 ^ (k + 1))) :=
          div_le_div_of_nonneg_right hP_le hden_pos.le
      _ = (P / (Real.pi * δ)) * 2 ^ k := by
          rw [pow_succ]; field_simp
      _ ≤ C₀ * 2 ^ k := mul_le_mul_of_nonneg_right hC₀_ge (by positivity)
  -- Main induction on `k`
  have hind : ∀ k,
      ContinuousOn (h k) (CRect (ax k) (bx k) (cx k) (dx k)) ∧
      DifferentiableOn ℂ (h k) (ORect (ax k) (bx k) (cx k) (dx k)) ∧
      (∀ z ∈ CRect (ax k) (bx k) (cx k) (dx k), ‖h k z‖ ≤ ε / 8 ^ k) := by
    intro k
    induction k with
    | zero =>
      have hax0 : ax 0 = a₂ := by simp [ax, s]
      have hbx0 : bx 0 = b₁ := by simp [bx, s]
      have hcx0 : cx 0 = c := by simp [cx, s]
      have hdx0 : dx 0 = d := by simp [dx, s]
      rw [hax0, hbx0, hcx0, hdx0, hh0]
      refine ⟨hFc.sub continuousOn_const, hFd.sub (differentiableOn_const 1), fun z hz => ?_⟩
      simpa using hFnorm z hz
    | succ k ih =>
      rcases ih with ⟨ihc, ihd, ihn⟩
      have hu1_an : AnalyticOnNhd ℂ (u1 k) {z : ℂ | z.re < bx k ∧ cx k < z.im ∧ z.im < dx k} :=
        analyticOnNhd_splitL1 (habx k) (hcdx k) ihc
      have hu2_an : AnalyticOnNhd ℂ (u2 k) {z : ℂ | ax k < z.re} :=
        analyticOnNhd_splitL2 (habx k) (hcdx k) ihc
      have hsub1 : ORect (ax k) (bx k) (cx k) (dx k) ⊆ {z : ℂ | z.re < bx k ∧ cx k < z.im ∧ z.im < dx k} :=
        fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩
      have hsub2 : ORect (ax k) (bx k) (cx k) (dx k) ⊆ {z : ℂ | ax k < z.re} :=
        fun z hz => hz.1
      have hnext_diff : DifferentiableOn ℂ (h (k + 1)) (ORect (ax k) (bx k) (cx k) (dx k)) := by
        have h1d : DifferentiableOn ℂ (u1 k) (ORect (ax k) (bx k) (cx k) (dx k)) :=
          (hu1_an.mono hsub1).differentiableOn
        have h2d : DifferentiableOn ℂ (u2 k) (ORect (ax k) (bx k) (cx k) (dx k)) :=
          (hu2_an.mono hsub2).differentiableOn
        refine ((((differentiableOn_const 1).sub h1d).mul ((differentiableOn_const 1).add ihd)).mul
          ((differentiableOn_const 1).sub h2d)).sub (differentiableOn_const 1)
      have hstep_pos : 0 < δ / 2 ^ (k + 1) := by positivity
      have hcr_sub : CRect (ax (k + 1)) (bx (k + 1)) (cx (k + 1)) (dx (k + 1)) ⊆
          ORect (ax k) (bx k) (cx k) (dx k) :=
        CRect_subset_ORect (by simp only [ax, hs_step]; linarith)
          (by simp only [bx, hs_step]; linarith)
          (by simp only [cx, hs_step]; linarith)
          (by simp only [dx, hs_step]; linarith)
      refine ⟨hnext_diff.continuousOn.mono hcr_sub,
        hnext_diff.mono ((ORect_subset_CRect _ _ _ _).trans hcr_sub), fun z hz => ?_⟩
      have hzO : z ∈ ORect (ax k) (bx k) (cx k) (dx k) := hcr_sub hz
      have hsplit : u1 k z + u2 k z = h k z := splitL1_add_splitL2 ihc ihd hzO
      have hεk_nn : 0 ≤ ε / 8 ^ k := by positivity
      have hu1_le : ‖u1 k z‖ ≤ C₀ * 2 ^ k * (ε / 8 ^ k) := by
        have h := norm_splitL1_le (habx k) (hcdx k) hstep_pos hεk_nn ihn
          (z := z) (by simp only [bx, hs_step] at hz; linarith [hz.2.1])
          (by simp only [cx, hs_step] at hz; linarith [hz.2.2.1])
          (by simp only [dx, hs_step] at hz; linarith [hz.2.2.2])
        exact h.trans (mul_le_mul_of_nonneg_right (hconst_le k) hεk_nn)
      have hu2_le : ‖u2 k z‖ ≤ C₀ * 2 ^ k * (ε / 8 ^ k) := by
        have h := norm_splitL2_le (habx k) (hcdx k) hstep_pos hεk_nn ihn
          (z := z) (by simp only [ax, hs_step] at hz; linarith [hz.1])
        have hle_p : (dx k - cx k) / (2 * Real.pi * (δ / 2 ^ (k + 1))) ≤
            (2 * (bx k - ax k) + (dx k - cx k)) / (2 * Real.pi * (δ / 2 ^ (k + 1))) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith [habx k]
        exact h.trans (mul_le_mul_of_nonneg_right (hle_p.trans (hconst_le k)) hεk_nn)
      set η : ℝ := C₀ * 2 ^ k * (ε / 8 ^ k)
      have hη_nn : 0 ≤ η := by positivity
      have hη_eq : η = C₀ * ε / 4 ^ k := by
        simp only [η]
        have : (8 : ℝ) ^ k = 2 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
        rw [this]; field_simp
      have hη_le1 : η ≤ 1 := by
        rw [hη_eq]
        have h14 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
        have hce : C₀ * ε ≤ 1 := by
          simp only [ε]
          have : C₀ * (1 / (64 * C₀ ^ 2)) = 1 / (64 * C₀) := by field_simp
          rw [this, div_le_one (by positivity)]
          linarith
        exact (div_le_self (by positivity) h14).trans hce
      have halg : h (k + 1) z =
          -(u1 k z * u1 k z) - (u2 k z * u2 k z) - (u1 k z * u2 k z) +
          (u1 k z * u1 k z) * u2 k z + u1 k z * (u2 k z * u2 k z) := by
        rw [hh_succ, ← hsplit]
        noncomm_ring
      have hnorm_next : ‖h (k + 1) z‖ ≤ 5 * η ^ 2 := by
        rw [halg]
        have t1 : ‖-(u1 k z * u1 k z)‖ ≤ η ^ 2 := by
          rw [norm_neg, sq]
          exact (norm_mul_le _ _).trans (mul_le_mul hu1_le hu1_le (norm_nonneg _) hη_nn)
        have t2 : ‖u2 k z * u2 k z‖ ≤ η ^ 2 := by
          rw [sq]
          exact (norm_mul_le _ _).trans (mul_le_mul hu2_le hu2_le (norm_nonneg _) hη_nn)
        have t3 : ‖u1 k z * u2 k z‖ ≤ η ^ 2 := by
          rw [sq]
          exact (norm_mul_le _ _).trans (mul_le_mul hu1_le hu2_le (norm_nonneg _) hη_nn)
        have t4 : ‖(u1 k z * u1 k z) * u2 k z‖ ≤ η ^ 2 := by
          have h12 : ‖u1 k z * u1 k z‖ ≤ η ^ 2 := by simpa [norm_neg] using t1
          calc ‖(u1 k z * u1 k z) * u2 k z‖ ≤ ‖u1 k z * u1 k z‖ * ‖u2 k z‖ := norm_mul_le _ _
            _ ≤ η ^ 2 * η := mul_le_mul h12 hu2_le (norm_nonneg _) (sq_nonneg _)
            _ ≤ η ^ 2 * 1 := mul_le_mul_of_nonneg_left hη_le1 (sq_nonneg _)
            _ = η ^ 2 := mul_one _
        have t5 : ‖u1 k z * (u2 k z * u2 k z)‖ ≤ η ^ 2 := by
          calc ‖u1 k z * (u2 k z * u2 k z)‖ ≤ ‖u1 k z‖ * ‖u2 k z * u2 k z‖ := norm_mul_le _ _
            _ ≤ η * η ^ 2 := mul_le_mul hu1_le t2 (norm_nonneg _) hη_nn
            _ ≤ 1 * η ^ 2 := mul_le_mul_of_nonneg_right hη_le1 (sq_nonneg _)
            _ = η ^ 2 := one_mul _
        calc _ ≤ ‖-(u1 k z * u1 k z) - u2 k z * u2 k z - u1 k z * u2 k z +
                    (u1 k z * u1 k z) * u2 k z‖ + ‖u1 k z * (u2 k z * u2 k z)‖ := norm_add_le _ _
          _ ≤ (‖-(u1 k z * u1 k z) - u2 k z * u2 k z - u1 k z * u2 k z‖ +
                ‖(u1 k z * u1 k z) * u2 k z‖) + ‖u1 k z * (u2 k z * u2 k z)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖-(u1 k z * u1 k z) - u2 k z * u2 k z‖ + ‖u1 k z * u2 k z‖) +
                ‖(u1 k z * u1 k z) * u2 k z‖) + ‖u1 k z * (u2 k z * u2 k z)‖ :=
              add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
          _ ≤ (((‖-(u1 k z * u1 k z)‖ + ‖u2 k z * u2 k z‖) + ‖u1 k z * u2 k z‖) +
                ‖(u1 k z * u1 k z) * u2 k z‖) + ‖u1 k z * (u2 k z * u2 k z)‖ :=
              add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
          _ ≤ 5 * η ^ 2 := by linarith
      have hquad : 5 * η ^ 2 ≤ ε / 8 ^ (k + 1) := by
        rw [hη_eq]
        have h16 : (8 : ℝ) ^ k ≤ (4 ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have h5 : 5 * C₀ ^ 2 * ε = 5 / 64 := by
          simp only [ε]; field_simp
        calc 5 * (C₀ * ε / 4 ^ k) ^ 2
            = (5 * C₀ ^ 2 * ε) * (ε / (4 ^ k) ^ 2) := by ring
          _ = (5 / 64) * (ε / (4 ^ k) ^ 2) := by rw [h5]
          _ ≤ (1 / 8) * (ε / 8 ^ k) := by
              have hdiv : ε / (4 ^ k) ^ 2 ≤ ε / 8 ^ k :=
                div_le_div_of_nonneg_left hε_pos.le (by positivity) h16
              have hdiv_nn : 0 ≤ ε / 8 ^ k := by positivity
              nlinarith
          _ = ε / 8 ^ (k + 1) := by rw [pow_succ]; ring
      exact hnorm_next.trans hquad
  -- Uniform bounds on `u1 k` on `ORect a₁ b₁' c' d'` and `u2 k` on `ORect a₂' b₂ c' d'`
  have hu1_bound : ∀ k, ∀ z ∈ ORect a₁ b₁' c' d', ‖u1 k z‖ ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro k z hz
    have hstep_pos : 0 < δ / 2 ^ (k + 1) := by positivity
    have hεk_nn : 0 ≤ ε / 8 ^ k := by positivity
    have h := norm_splitL1_le (habx k) (hcdx k) hstep_pos hεk_nn (hind k).2.2
      (z := z) (by simp only [bx]; linarith [hz.2.1, hs_step k, hs_lt (k + 1), hδ_b])
      (by simp only [cx]; linarith [hz.2.2.1, hs_step k, hs_lt (k + 1), hδ_c])
      (by simp only [dx]; linarith [hz.2.2.2, hs_step k, hs_lt (k + 1), hδ_d])
    have h2 : ‖u1 k z‖ ≤ C₀ * 2 ^ k * (ε / 8 ^ k) :=
      h.trans (mul_le_mul_of_nonneg_right (hconst_le k) hεk_nn)
    have h3 : C₀ * 2 ^ k * (ε / 8 ^ k) = (1 / (64 * C₀)) * (1 / 4 : ℝ) ^ k := by
      simp only [ε]
      have : (8 : ℝ) ^ k = 2 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
      rw [this, one_div_pow]; field_simp
    have h4 : 1 / (64 * C₀) ≤ 1 / 64 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      linarith
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have hu2_bound : ∀ k, ∀ z ∈ ORect a₂' b₂ c' d', ‖u2 k z‖ ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro k z hz
    have hstep_pos : 0 < δ / 2 ^ (k + 1) := by positivity
    have hεk_nn : 0 ≤ ε / 8 ^ k := by positivity
    have h := norm_splitL2_le (habx k) (hcdx k) hstep_pos hεk_nn (hind k).2.2
      (z := z) (by simp only [ax]; linarith [hz.1, hs_step k, hs_lt (k + 1), hδ_a])
    have hle_p : (dx k - cx k) / (2 * Real.pi * (δ / 2 ^ (k + 1))) ≤
        (2 * (bx k - ax k) + (dx k - cx k)) / (2 * Real.pi * (δ / 2 ^ (k + 1))) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [habx k]
    have h2 : ‖u2 k z‖ ≤ C₀ * 2 ^ k * (ε / 8 ^ k) :=
      h.trans (mul_le_mul_of_nonneg_right (hle_p.trans (hconst_le k)) hεk_nn)
    have h3 : C₀ * 2 ^ k * (ε / 8 ^ k) = (1 / (64 * C₀)) * (1 / 4 : ℝ) ^ k := by
      simp only [ε]
      have : (8 : ℝ) ^ k = 2 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
      rw [this, one_div_pow]; field_simp
    have h4 : 1 / (64 * C₀) ≤ 1 / 64 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      linarith
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  -- Partial products P1 and P2
  let P1 : ℕ → ℂ → A := Nat.rec (fun _ => 1) (fun k Pk z => (1 - u1 k z) * Pk z)
  let P2 : ℕ → ℂ → A := Nat.rec (fun _ => 1) (fun k Pk z => Pk z * (1 - u2 k z))
  have hP1_0 : ∀ z, P1 0 z = 1 := fun _ => rfl
  have hP1_succ : ∀ k z, P1 (k + 1) z = (1 - u1 k z) * P1 k z := fun _ _ => rfl
  have hP2_0 : ∀ z, P2 0 z = 1 := fun _ => rfl
  have hP2_succ : ∀ k z, P2 (k + 1) z = P2 k z * (1 - u2 k z) := fun _ _ => rfl
  have hP1_diff : ∀ k, DifferentiableOn ℂ (P1 k) (ORect a₁ b₁' c' d') := by
    intro k
    induction k with
    | zero => exact differentiableOn_const 1
    | succ k ih =>
      have hu1d : DifferentiableOn ℂ (u1 k) (ORect a₁ b₁' c' d') := by
        refine ((analyticOnNhd_splitL1 (habx k) (hcdx k) (hind k).1).mono ?_).differentiableOn
        intro z hz
        exact ⟨hz.2.1.trans (hbx_gt k), (hcx_lt k).trans hz.2.2.1, hz.2.2.2.trans (hdx_gt k)⟩
      exact ((differentiableOn_const 1).sub hu1d).mul ih
  have hP2_diff : ∀ k, DifferentiableOn ℂ (P2 k) (ORect a₂' b₂ c' d') := by
    intro k
    induction k with
    | zero => exact differentiableOn_const 1
    | succ k ih =>
      have hu2d : DifferentiableOn ℂ (u2 k) (ORect a₂' b₂ c' d') := by
        refine ((analyticOnNhd_splitL2 (habx k) (hcdx k) (hind k).1).mono ?_).differentiableOn
        intro z hz
        exact (hax_lt k).trans hz.1
      exact ih.mul ((differentiableOn_const 1).sub hu2d)
  have hP1_bound : ∀ k, ∀ z ∈ ORect a₁ b₁' c' d',
      ‖P1 k z - 1‖ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) ∧ ‖P1 k z‖ ≤ 2 := by
    intro k z hz
    induction k with
    | zero =>
      rw [hP1_0]
      simp only [sub_self, norm_zero, pow_zero, mul_zero, le_refl, true_and]
      linarith
    | succ k ih =>
      rcases ih with ⟨ih1, ih2⟩
      have hsub : P1 (k + 1) z - 1 = (P1 k z - 1) - u1 k z * P1 k z := by
        rw [hP1_succ]; noncomm_ring
      have h1' : ‖P1 (k + 1) z - 1‖ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
        rw [hsub]
        have hm : ‖u1 k z * P1 k z‖ ≤ (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by
          calc ‖u1 k z * P1 k z‖ ≤ ‖u1 k z‖ * ‖P1 k z‖ := norm_mul_le _ _
            _ ≤ ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k) * 2 :=
                mul_le_mul (hu1_bound k z hz) ih2 (norm_nonneg _) (by positivity)
            _ = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
        calc ‖(P1 k z - 1) - u1 k z * P1 k z‖ ≤ ‖P1 k z - 1‖ + ‖u1 k z * P1 k z‖ := norm_sub_le _ _
          _ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) + (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k :=
              add_le_add ih1 hm
          _ = (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      refine ⟨h1', ?_⟩
      have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
      calc ‖P1 (k + 1) z‖ = ‖(P1 (k + 1) z - 1) + 1‖ := by abel_nf
        _ ≤ ‖P1 (k + 1) z - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
        _ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) + 1 := add_le_add h1' h1
        _ ≤ 2 := by nlinarith
  have hP2_bound : ∀ k, ∀ z ∈ ORect a₂' b₂ c' d',
      ‖P2 k z - 1‖ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) ∧ ‖P2 k z‖ ≤ 2 := by
    intro k z hz
    induction k with
    | zero =>
      rw [hP2_0]
      simp only [sub_self, norm_zero, pow_zero, mul_zero, le_refl, true_and]
      linarith
    | succ k ih =>
      rcases ih with ⟨ih1, ih2⟩
      have hsub : P2 (k + 1) z - 1 = (P2 k z - 1) - P2 k z * u2 k z := by
        rw [hP2_succ]; noncomm_ring
      have h1' : ‖P2 (k + 1) z - 1‖ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
        rw [hsub]
        have hm : ‖P2 k z * u2 k z‖ ≤ (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by
          calc ‖P2 k z * u2 k z‖ ≤ ‖P2 k z‖ * ‖u2 k z‖ := norm_mul_le _ _
            _ ≤ 2 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k) :=
                mul_le_mul ih2 (hu2_bound k z hz) (norm_nonneg _) (by norm_num)
            _ = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
        calc ‖(P2 k z - 1) - P2 k z * u2 k z‖ ≤ ‖P2 k z - 1‖ + ‖P2 k z * u2 k z‖ := norm_sub_le _ _
          _ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) + (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k :=
              add_le_add ih1 hm
          _ = (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      refine ⟨h1', ?_⟩
      have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
      calc ‖P2 (k + 1) z‖ = ‖(P2 (k + 1) z - 1) + 1‖ := by abel_nf
        _ ≤ ‖P2 (k + 1) z - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
        _ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) + 1 := add_le_add h1' h1
        _ ≤ 2 := by nlinarith
  -- Uniform limits Q1 and Q2
  obtain ⟨Q1, hQ1⟩ := tendstoUniformlyOn_of_geom_diff (G := P1) (S := ORect a₁ b₁' c' d')
    (C := 1 / 32) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) fun k z hz => by
      have hsub : P1 (k + 1) z - P1 k z = -(u1 k z * P1 k z) := by rw [hP1_succ]; noncomm_ring
      rw [hsub, norm_neg]
      calc ‖u1 k z * P1 k z‖ ≤ ‖u1 k z‖ * ‖P1 k z‖ := norm_mul_le _ _
        _ ≤ ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k) * 2 :=
            mul_le_mul (hu1_bound k z hz) (hP1_bound k z hz).2 (norm_nonneg _) (by positivity)
        _ = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
  obtain ⟨Q2, hQ2⟩ := tendstoUniformlyOn_of_geom_diff (G := P2) (S := ORect a₂' b₂ c' d')
    (C := 1 / 32) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) fun k z hz => by
      have hsub : P2 (k + 1) z - P2 k z = -(P2 k z * u2 k z) := by rw [hP2_succ]; noncomm_ring
      rw [hsub, norm_neg]
      calc ‖P2 k z * u2 k z‖ ≤ ‖P2 k z‖ * ‖u2 k z‖ := norm_mul_le _ _
        _ ≤ 2 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k) :=
            mul_le_mul (hP2_bound k z hz).2 (hu2_bound k z hz) (norm_nonneg _) (by norm_num)
        _ = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
  have hQ1_an : AnalyticOnNhd ℂ Q1 (ORect a₁ b₁' c' d') :=
    (hQ1.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hP1_diff)
      (isOpen_ORect _ _ _ _)).analyticOnNhd (isOpen_ORect _ _ _ _)
  have hQ2_an : AnalyticOnNhd ℂ Q2 (ORect a₂' b₂ c' d') :=
    (hQ2.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hP2_diff)
      (isOpen_ORect _ _ _ _)).analyticOnNhd (isOpen_ORect _ _ _ _)
  have hQ1_unit : ∀ z ∈ ORect a₁ b₁' c' d', IsUnit (Q1 z) := by
    intro z hz
    apply isUnit_of_norm_sub_one_lt_one
    have hlim : Tendsto (fun k => ‖P1 k z - 1‖) atTop (𝓝 ‖Q1 z - 1‖) :=
      ((hQ1.tendsto_at hz).sub tendsto_const_nhds).norm
    have hle : ‖Q1 z - 1‖ ≤ 1 / 24 := by
      refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      linarith [(hP1_bound k z hz).1]
    linarith
  have hQ2_unit : ∀ z ∈ ORect a₂' b₂ c' d', IsUnit (Q2 z) := by
    intro z hz
    apply isUnit_of_norm_sub_one_lt_one
    have hlim : Tendsto (fun k => ‖P2 k z - 1‖) atTop (𝓝 ‖Q2 z - 1‖) :=
      ((hQ2.tendsto_at hz).sub tendsto_const_nhds).norm
    have hle : ‖Q2 z - 1‖ ≤ 1 / 24 := by
      refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      linarith [(hP2_bound k z hz).1]
    linarith
  -- Product identity on `ORect a₂' b₁' c' d'`
  have hprod : ∀ k z, P1 k z * F z * P2 k z = 1 + h k z := by
    intro k z
    induction k with
    | zero => rw [hP1_0, hP2_0, hh0]; simp
    | succ k ih =>
      calc P1 (k + 1) z * F z * P2 (k + 1) z
          = (1 - u1 k z) * (P1 k z * F z * P2 k z) * (1 - u2 k z) := by
              rw [hP1_succ, hP2_succ]; noncomm_ring
        _ = (1 - u1 k z) * (1 + h k z) * (1 - u2 k z) := by rw [ih]
        _ = 1 + h (k + 1) z := by rw [hh_succ]; abel
  refine ⟨fun z => Ring.inverse (Q1 z), Q2,
    analyticOnNhd_inverse.comp hQ1_an hQ1_unit, hQ2_an,
    fun z hz => (hQ1_unit z hz).ringInverse, hQ2_unit, fun z hz => ?_⟩
  have hz1 : z ∈ ORect a₁ b₁' c' d' := ORect_mono (ha₁.trans ha₂).le le_rfl le_rfl le_rfl hz
  have hz2 : z ∈ ORect a₂' b₂ c' d' := ORect_mono le_rfl (hb₁.trans hb₂).le le_rfl le_rfl hz
  have hlim_lhs : Tendsto (fun k => P1 k z * F z * P2 k z) atTop (𝓝 (Q1 z * F z * Q2 z)) :=
    ((hQ1.tendsto_at hz1).mul tendsto_const_nhds).mul (hQ2.tendsto_at hz2)
  have hlim_rhs : Tendsto (fun k => 1 + h k z) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k => h k z) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (hind k).2.2 z ?_) ?_
      · exact ⟨(hax_lt k).le.trans hz.1.le, hz.2.1.le.trans (hbx_gt k).le,
          (hcx_lt k).le.trans hz.2.2.1.le, hz.2.2.2.le.trans (hdx_gt k).le⟩
      · have h8 : Tendsto (fun k : ℕ => ((1 / 8 : ℝ) ^ k)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [div_eq_mul_inv, one_div, inv_pow] using h8.const_mul ε
    simpa using tendsto_const_nhds.add h0
  have heq1 : Q1 z * F z * Q2 z = 1 :=
    tendsto_nhds_unique hlim_lhs (by simpa only [hprod] using hlim_rhs)
  rcases hQ1_unit z hz1 with ⟨q1, hq1⟩
  rcases hQ2_unit z hz2 with ⟨q2, hq2⟩
  dsimp only
  rw [← hq1, ← hq2] at heq1 ⊢
  rw [Ring.inverse_unit, Ring.inverse_unit]
  calc F z = ((↑q1⁻¹ * ↑q1 : A) * F z) * (↑q2 * ↑q2⁻¹ : A) := by
        rw [Units.inv_mul, Units.mul_inv, one_mul, mul_one]
    _ = ↑q1⁻¹ * (↑q1 * F z * ↑q2) * ↑q2⁻¹ := by simp only [mul_assoc]
    _ = ↑q1⁻¹ * 1 * ↑q2⁻¹ := by rw [heq1]
    _ = ↑q1⁻¹ * ↑q2⁻¹ := by rw [mul_one]

/-! ### Section 3: Runge Polynomial Approximation & Entire Invertible Approximation -/

/-- Finite geometric series remainder identity in `ℂ`. -/
lemma inv_one_sub_sub_geom_sum {q : ℂ} (hq : q ≠ 1) (N : ℕ) :
    (1 - q)⁻¹ - ∑ k ∈ Finset.range N, q ^ k = q ^ N * (1 - q)⁻¹ := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hgeom : (1 - q) * ∑ k ∈ Finset.range N, q ^ k = 1 - q ^ N := by
    have := mul_geom_sum q N
    linear_combination -this
  apply mul_left_cancel₀ h1q
  rw [mul_sub, mul_inv_cancel₀ h1q, hgeom]
  calc 1 - (1 - q ^ N) = q ^ N * 1 := by ring
    _ = q ^ N * ((1 - q) * (1 - q)⁻¹) := by rw [mul_inv_cancel₀ h1q]
    _ = (1 - q) * (q ^ N * (1 - q)⁻¹) := by ring

/-- Approximate `(w - z)⁻¹` uniformly on `CRect a b c d` by an entire function, for `w ∉ CRect a b c d`. -/
lemma approx_inv_sub_entire {a b c d : ℝ} {w : ℂ} (hw : w ∉ CRect a b c d) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ z ∈ CRect a b c d, ‖(w - z)⁻¹ - p z‖ < ε := by
  -- Find a unit direction `u` pushing away from `CRect a b c d`
  obtain ⟨u, η, hu_norm, hη_pos, hsep⟩ :
      ∃ (u : ℂ) (η : ℝ), ‖u‖ = 1 ∧ 0 < η ∧ ∀ z ∈ CRect a b c d, η ≤ ((w - z) * starRingEnd ℂ u).re := by
    by_cases h1 : b < w.re
    · refine ⟨1, w.re - b, by simp, by linarith, fun z hz => ?_⟩
      simp; linarith [hz.2.1]
    · by_cases h2 : w.re < a
      · refine ⟨-1, a - w.re, by simp, by linarith, fun z hz => ?_⟩
        simp; linarith [hz.1]
      · by_cases h3 : d < w.im
        · refine ⟨I, w.im - d, by simp, by linarith, fun z hz => ?_⟩
          simp; linarith [hz.2.2.2]
        · have h4 : w.im < c := by
            by_contra hle
            exact hw ⟨by linarith, by linarith, by linarith, by linarith⟩
          refine ⟨-I, c - w.im, by simp, by linarith, fun z hz => ?_⟩
          simp; linarith [hz.2.2.1]
  have hu_conj : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one]
  -- Choose `R > 0` large so `‖z‖ ≤ ‖w₁‖ / 2` for all `z ∈ CRect a b c d`
  let Mz : ℝ := max |a| |b| + max |c| |d|
  have hMz : ∀ z ∈ CRect a b c d, ‖z‖ ≤ Mz := by
    intro z hz
    have hre : |z.re| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨by linarith [hz.1, neg_abs_le a, le_max_left |a| |b|],
             by linarith [hz.2.1, le_abs_self b, le_max_right |a| |b|]⟩
    have him : |z.im| ≤ max |c| |d| := by
      rw [abs_le]
      exact ⟨by linarith [hz.2.2.1, neg_abs_le c, le_max_left |c| |d|],
             by linarith [hz.2.2.2, le_abs_self d, le_max_right |c| |d|]⟩
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ Mz := add_le_add hre him
  let R : ℝ := 2 * Mz + ‖w‖ + 1
  have hMz_nn : 0 ≤ Mz := by positivity
  have hR_pos : 0 < R := by simp only [R]; positivity
  let w₁ : ℂ := w + (R : ℂ) * u
  have hw₁_norm : 2 * Mz + 1 ≤ ‖w₁‖ := by
    have h1 : ‖(R : ℂ) * u‖ = R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hu_norm, mul_one]
    have h2 : ‖(R : ℂ) * u‖ ≤ ‖w₁‖ + ‖w‖ := by
      have : (R : ℂ) * u = w₁ - w := by simp [w₁]
      rw [this]
      exact norm_sub_le _ _
    simp only [R] at h1
    linarith
  have hw₁_pos : 0 < ‖w₁‖ := by linarith
  have hw₁_ne : w₁ ≠ 0 := norm_pos_iff.mp hw₁_pos
  have hw₁_sub_w : w₁ - w = (R : ℂ) * u := by simp [w₁]
  have hw₁_sub_w_norm : ‖w₁ - w‖ = R := by
    rw [hw₁_sub_w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, hu_norm, mul_one]
  have hdist_ge : ∀ z ∈ CRect a b c d, R + η ≤ ‖w₁ - z‖ := by
    intro z hz
    have hmul : ‖(w₁ - z) * starRingEnd ℂ u‖ = ‖w₁ - z‖ := by
      rw [norm_mul, Complex.norm_conj, hu_norm, mul_one]
    rw [← hmul]
    have hre : ((w₁ - z) * starRingEnd ℂ u).re = ((w - z) * starRingEnd ℂ u).re + R := by
      have heq : (w₁ - z) * starRingEnd ℂ u = (w - z) * starRingEnd ℂ u + (R : ℂ) := by
        simp only [w₁]
        calc (w + ↑R * u - z) * starRingEnd ℂ u
            = (w - z) * starRingEnd ℂ u + ↑R * (u * starRingEnd ℂ u) := by ring
          _ = (w - z) * starRingEnd ℂ u + ↑R := by rw [hu_conj, mul_one]
      rw [heq]; simp
    calc R + η ≤ ((w - z) * starRingEnd ℂ u).re + R := by linarith [hsep z hz]
      _ = ((w₁ - z) * starRingEnd ℂ u).re := hre.symm
      _ ≤ ‖(w₁ - z) * starRingEnd ℂ u‖ := Complex.re_le_norm _
  -- Step 1: pick N₁ so geometric tail in `q = (w₁ - w) / (w₁ - z)` is `< ε / 2`
  let r₁ : ℝ := R / (R + η)
  have hr₁0 : 0 ≤ r₁ := by positivity
  have hr₁1 : r₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htend1 : Tendsto (fun N : ℕ => η⁻¹ * r₁ ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₁0 hr₁1).const_mul η⁻¹
  obtain ⟨N₁, hN₁⟩ := ((tendsto_order.mp htend1).2 (ε / 2) (half_pos hε)).exists
  -- Step 2: polynomial `P(t) = ∑ m ∈ range N₁, (w₁ - w)^m * t^(m+1)` is continuous on closedBall 0 (2 * η⁻¹)
  let P : ℂ → ℂ := fun t => ∑ m ∈ Finset.range N₁, (w₁ - w) ^ m * t ^ (m + 1)
  have hP_diff : Differentiable ℂ P := by
    refine Differentiable.fun_sum fun m _ => ?_
    exact (differentiable_id.pow (m + 1)).const_mul _
  have hP_uc : UniformContinuousOn P (Metric.closedBall 0 (2 * η⁻¹)) :=
    (isCompact_closedBall 0 (2 * η⁻¹)).uniformContinuousOn_of_continuous hP_diff.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hP_uc
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hP_uc (ε / 2) (half_pos hε)
  -- Pick N₂ so `g(z) = ∑ k ∈ range N₂, w₁⁻¹ * (z / w₁)^k` is within `min δ₂ η⁻¹` of `(w₁ - z)⁻¹`
  let δ' : ℝ := min δ₂ η⁻¹
  have hδ'_pos : 0 < δ' := lt_min hδ₂_pos (inv_pos.mpr hη_pos)
  have htend2 : Tendsto (fun N : ℕ => 2 * ‖w₁‖⁻¹ * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (2 * ‖w₁‖⁻¹)
  obtain ⟨N₂, hN₂⟩ := ((tendsto_order.mp htend2).2 δ' hδ'_pos).exists
  let g : ℂ → ℂ := fun z => ∑ k ∈ Finset.range N₂, w₁⁻¹ * (z / w₁) ^ k
  have hg_diff : Differentiable ℂ g := by
    refine Differentiable.fun_sum fun k _ => ?_
    exact ((differentiable_id.div_const w₁).pow k).const_mul _
  refine ⟨fun z => P (g z), hP_diff.comp hg_diff, fun z hz => ?_⟩
  have hne1 : w₁ - z ≠ 0 := by
    intro h0; have := hdist_ge z hz; rw [h0, norm_zero] at this; linarith
  have hne2 : w - z ≠ 0 := fun h0 => hw (by rwa [sub_eq_zero.mp h0])
  -- Bound 1: `‖(w - z)⁻¹ - P ((w₁ - z)⁻¹)‖ < ε / 2`
  have hb1 : ‖(w - z)⁻¹ - P ((w₁ - z)⁻¹)‖ < ε / 2 := by
    set q : ℂ := (w₁ - w) / (w₁ - z)
    have hq_norm : ‖q‖ ≤ r₁ := by
      rw [norm_div, hw₁_sub_w_norm]
      exact div_le_div_of_nonneg_left hR_pos.le (by linarith) (hdist_ge z hz)
    have hq_ne1 : q ≠ 1 := by
      intro h1; have := hq_norm; rw [h1, norm_one] at this; linarith
    have hid : (w - z)⁻¹ = (w₁ - z)⁻¹ * (1 - q)⁻¹ := by
      have h1q : 1 - q = (w - z) / (w₁ - z) := by
        simp only [q]; field_simp [hne1]; ring
      rw [h1q]; field_simp [hne1, hne2]
    have hP_eq : P ((w₁ - z)⁻¹) = (w₁ - z)⁻¹ * ∑ m ∈ Finset.range N₁, q ^ m := by
      simp only [P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [q, div_pow, pow_succ]
      ring
    have hdiff : (w - z)⁻¹ - P ((w₁ - z)⁻¹) = (w₁ - z)⁻¹ * (q ^ N₁ * (1 - q)⁻¹) := by
      rw [hid, hP_eq, ← mul_sub, inv_one_sub_sub_geom_sum hq_ne1 N₁]
    have h1q_ge : 1 - r₁ ≤ ‖1 - q‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - q‖ + ‖q‖ := by simpa using norm_add_le (1 - q) q
      rw [norm_one] at htri
      linarith
    have h1q_pos : 0 < 1 - r₁ := sub_pos.mpr hr₁1
    have h1q_val : 1 - r₁ = η / (R + η) := by simp only [r₁]; field_simp [show R + η ≠ 0 by linarith]; ring
    rw [hdiff, norm_mul, norm_mul, norm_inv, norm_pow, norm_inv]
    have hle : ‖w₁ - z‖⁻¹ * (‖q‖ ^ N₁ * ‖1 - q‖⁻¹) ≤ η⁻¹ * r₁ ^ N₁ := by
      have a1 : ‖w₁ - z‖⁻¹ ≤ (R + η)⁻¹ := inv_anti₀ (by linarith) (hdist_ge z hz)
      have a2 : ‖q‖ ^ N₁ ≤ r₁ ^ N₁ := pow_le_pow_left₀ (norm_nonneg _) hq_norm N₁
      have a3 : ‖1 - q‖⁻¹ ≤ (1 - r₁)⁻¹ := inv_anti₀ h1q_pos h1q_ge
      calc ‖w₁ - z‖⁻¹ * (‖q‖ ^ N₁ * ‖1 - q‖⁻¹)
          ≤ (R + η)⁻¹ * (r₁ ^ N₁ * (1 - r₁)⁻¹) := by
            refine mul_le_mul a1 (mul_le_mul a2 a3 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = η⁻¹ * r₁ ^ N₁ := by
            rw [h1q_val]; field_simp [hη_pos.ne', show R + η ≠ 0 by linarith]
    exact hle.trans_lt hN₁
  -- Bound 2: `‖(w₁ - z)⁻¹ - g z‖ < δ'`
  have hb2 : ‖(w₁ - z)⁻¹ - g z‖ < δ' := by
    set q₂ : ℂ := z / w₁
    have hq₂_norm : ‖q₂‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ hw₁_pos]
      linarith [hMz z hz, hw₁_norm]
    have hq₂_ne1 : q₂ ≠ 1 := by
      intro h1; rw [h1, norm_one] at hq₂_norm; linarith
    have hid2 : (w₁ - z)⁻¹ = w₁⁻¹ * (1 - q₂)⁻¹ := by
      have h1q : 1 - q₂ = (w₁ - z) / w₁ := by simp only [q₂]; field_simp [hw₁_ne]
      rw [h1q]; field_simp [hw₁_ne, hne1]
    have hg_eq : g z = w₁⁻¹ * ∑ k ∈ Finset.range N₂, q₂ ^ k := by
      simp only [g, q₂, Finset.mul_sum]
    have hdiff2 : (w₁ - z)⁻¹ - g z = w₁⁻¹ * (q₂ ^ N₂ * (1 - q₂)⁻¹) := by
      rw [hid2, hg_eq, ← mul_sub, inv_one_sub_sub_geom_sum hq₂_ne1 N₂]
    have h1q₂_ge : 1 / 2 ≤ ‖1 - q₂‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 - q₂‖ + ‖q₂‖ := by simpa using norm_add_le (1 - q₂) q₂
      rw [norm_one] at htri
      linarith
    rw [hdiff2, norm_mul, norm_mul, norm_inv, norm_pow, norm_inv]
    have hle : ‖w₁‖⁻¹ * (‖q₂‖ ^ N₂ * ‖1 - q₂‖⁻¹) ≤ 2 * ‖w₁‖⁻¹ * (1 / 2 : ℝ) ^ N₂ := by
      have a2 : ‖q₂‖ ^ N₂ ≤ (1 / 2 : ℝ) ^ N₂ := pow_le_pow_left₀ (norm_nonneg _) hq₂_norm N₂
      have a3 : ‖1 - q₂‖⁻¹ ≤ 2 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1q₂_ge
        norm_num at this; exact this
      calc ‖w₁‖⁻¹ * (‖q₂‖ ^ N₂ * ‖1 - q₂‖⁻¹)
          ≤ ‖w₁‖⁻¹ * ((1 / 2 : ℝ) ^ N₂ * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul a2 a3 (by positivity) (by positivity)) (by positivity)
        _ = 2 * ‖w₁‖⁻¹ * (1 / 2 : ℝ) ^ N₂ := by ring
    exact hle.trans_lt hN₂
  -- Combine via uniform continuity of `P` on `closedBall 0 (2 * η⁻¹)`
  have hmem1 : (w₁ - z)⁻¹ ∈ Metric.closedBall (0 : ℂ) (2 * η⁻¹) := by
    rw [mem_closedBall_zero_iff, norm_inv]
    have : ‖w₁ - z‖⁻¹ ≤ η⁻¹ := inv_anti₀ hη_pos (by linarith [hdist_ge z hz])
    linarith [inv_pos.mpr hη_pos]
  have hmem2 : g z ∈ Metric.closedBall (0 : ℂ) (2 * η⁻¹) := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖(w₁ - z)⁻¹‖ ≤ η⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ hη_pos (by linarith [hdist_ge z hz])
    have h2 : ‖g z - (w₁ - z)⁻¹‖ < η⁻¹ := by
      rw [norm_sub_rev]; exact hb2.trans_le (min_le_right _ _)
    have htri : ‖g z‖ ≤ ‖g z - (w₁ - z)⁻¹‖ + ‖(w₁ - z)⁻¹‖ := by
      simpa using norm_add_le (g z - (w₁ - z)⁻¹) (w₁ - z)⁻¹
    linarith
  have hb3 : ‖P ((w₁ - z)⁻¹) - P (g z)‖ < ε / 2 := by
    have hdist_lt : dist (w₁ - z)⁻¹ (g z) < δ₂ := by
      rw [dist_eq_norm]; exact hb2.trans_le (min_le_left _ _)
    simpa [dist_eq_norm] using hδ₂ _ hmem1 _ hmem2 hdist_lt
  calc ‖(w - z)⁻¹ - P (g z)‖
      = ‖((w - z)⁻¹ - P ((w₁ - z)⁻¹)) + (P ((w₁ - z)⁻¹) - P (g z))‖ := by ring_nf
    _ ≤ ‖(w - z)⁻¹ - P ((w₁ - z)⁻¹)‖ + ‖P ((w₁ - z)⁻¹) - P (g z)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hb1 hb3
    _ = ε := add_halves ε

/-- Riemann sum approximation of a 1D Cauchy line integral on a compact set `K` disjoint from `γ '' [u, v]`. -/
lemma riemann_approx_cauchy_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    {u v : ℝ} (huv : u < v) {γ : ℝ → ℂ} {g : ℝ → E}
    (hγ : ContinuousOn γ (Icc u v)) (hg : ContinuousOn g (Icc u v))
    {K : Set ℂ} (hK : IsCompact K) (hdisj : ∀ z ∈ K, ∀ t ∈ Icc u v, γ t ≠ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (w : Fin N → ℂ) (c : Fin N → E),
      (∀ j, w j ∈ γ '' Icc u v) ∧
      ∀ z ∈ K, ‖(∫ t in u..v, (γ t - z)⁻¹ • g t) - ∑ j, (w j - z)⁻¹ • c j‖ < ε := by
  let Φ : ℂ × ℝ → E := fun p => (γ p.2 - p.1)⁻¹ • g p.2
  have hΦ_cont : ContinuousOn Φ (K ×ˢ Icc u v) := by
    refine ContinuousOn.smul ?_ (hg.comp continuousOn_snd fun p hp => hp.2)
    refine ((hγ.comp continuousOn_snd fun p hp => hp.2).sub continuousOn_fst).inv₀ ?_
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact sub_ne_zero.mpr (hdisj z hz t ht)
  have hΦ_uc : UniformContinuousOn Φ (K ×ˢ Icc u v) :=
    (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont
  rw [Metric.uniformContinuousOn_iff] at hΦ_uc
  have hlen : 0 < v - u := sub_pos.mpr huv
  obtain ⟨δ, hδ_pos, hδ⟩ := hΦ_uc (ε / (2 * (v - u))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((v - u) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this; simp at hN; linarith [div_pos hlen hδ_pos]
  let h : ℝ := (v - u) / N
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  let pts : ℕ → ℝ := fun j => u + j * h
  have hpts_mem : ∀ j ≤ N, pts j ∈ Icc u v := fun j hj => by
    refine ⟨?_, ?_⟩
    · simp only [pts]; linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le]
    · simp only [pts, h]
      have hj' : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
      have h1 : (j : ℝ) * ((v - u) / (N : ℝ)) ≤ (N : ℝ) * ((v - u) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hj' (by positivity)
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')] at h1
      linarith
  have hpts0 : pts 0 = u := by simp [pts]
  have hptsN : pts N = v := by
    simp only [pts, h]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
    ring
  refine ⟨N, fun j => γ (pts j.1), fun j => (h : ℂ) • g (pts j.1),
    fun j => mem_image_of_mem γ (hpts_mem j.1 j.2.le), fun z hz => ?_⟩
  have hcont_z : ContinuousOn (fun t => Φ (z, t)) (Icc u v) :=
    hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz, ht⟩
  have hsplit : (∫ t in u..v, (γ t - z)⁻¹ • g t) =
      ∑ j ∈ Finset.range N, ∫ t in pts j..pts (j + 1), Φ (z, t) := by
    rw [← hpts0, ← hptsN]
    symm
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk => ?_
    have hk_sub : uIcc (pts k) (pts (k + 1)) ⊆ Icc u v := by
      have hle : pts k ≤ pts (k + 1) := by
        simp only [pts, Nat.cast_add, Nat.cast_one]; linarith
      rw [uIcc_of_le hle]
      intro t ht
      exact ⟨(hpts_mem k hk.le).1.trans ht.1, ht.2.trans (hpts_mem (k + 1) hk).2⟩
    exact (hcont_z.mono hk_sub).intervalIntegrable
  have hsum_eq : ∑ j : Fin N, (γ (pts j.1) - z)⁻¹ • ((h : ℂ) • g (pts j.1)) =
      ∑ j ∈ Finset.range N, ∫ _ in pts j..pts (j + 1), Φ (z, pts j) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (γ (pts k) - z)⁻¹ • ((h : ℂ) • g (pts k))) N]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const]
    have hsub : pts (k + 1) - pts k = h := by simp only [pts, Nat.cast_add, Nat.cast_one]; ring
    rw [hsub]
    simp only [Φ, Complex.coe_smul]
    rw [smul_comm]
  rw [hsplit, hsum_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      ‖(∫ t in pts k..pts (k + 1), Φ (z, t)) - (∫ _ in pts k..pts (k + 1), Φ (z, pts k))‖ ≤
        h * (ε / (2 * (v - u))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hle : pts k ≤ pts (k + 1) := by simp only [pts, Nat.cast_add, Nat.cast_one]; linarith
    have hk_sub : uIcc (pts k) (pts (k + 1)) ⊆ Icc u v := by
      rw [uIcc_of_le hle]
      intro t ht
      exact ⟨(hpts_mem k hk.le).1.trans ht.1, ht.2.trans (hpts_mem (k + 1) hk).2⟩
    rw [← intervalIntegral.integral_sub (hcont_z.mono hk_sub).intervalIntegrable intervalIntegrable_const]
    have hpt_bound : ∀ t ∈ uIoc (pts k) (pts (k + 1)),
        ‖Φ (z, t) - Φ (z, pts k)‖ ≤ ε / (2 * (v - u)) := by
      intro t ht
      rw [uIoc_of_le hle] at ht
      have ht_mem : t ∈ Icc u v := hk_sub (by rw [uIcc_of_le hle]; exact ⟨ht.1.le, ht.2⟩)
      have hdist : dist (z, t) (z, pts k) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        have hsub : pts (k + 1) - pts k = h := by simp only [pts, Nat.cast_add, Nat.cast_one]; ring
        linarith [ht.2, hh_lt]
      simpa [dist_eq_norm] using (hδ (z, t) ⟨hz, ht_mem⟩ (z, pts k) ⟨hz, hpts_mem k hk.le⟩ hdist).le
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bound
    have hsub : pts (k + 1) - pts k = h := by simp only [pts, Nat.cast_add, Nat.cast_one]; ring
    rw [hsub, abs_of_nonneg hh_pos.le] at this
    linarith
  calc ‖∑ k ∈ Finset.range N, ((∫ t in pts k..pts (k + 1), Φ (z, t)) -
          (∫ _ in pts k..pts (k + 1), Φ (z, pts k)))‖
      ≤ ∑ k ∈ Finset.range N,
          ‖(∫ t in pts k..pts (k + 1), Φ (z, t)) - (∫ _ in pts k..pts (k + 1), Φ (z, pts k))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, h * (ε / (2 * (v - u))) := Finset.sum_le_sum hterm
    _ = N * (h * (ε / (2 * (v - u)))) := by simp
    _ = ε / 2 := by
        simp only [h]; field_simp [hlen.ne', (Nat.cast_ne_zero.mpr hN_pos.ne')]
    _ < ε := half_lt_self hε

/-- Runge approximation on rectangles for Banach-space-valued holomorphic functions. -/
theorem runge_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a a' b' b c c' d' d : ℝ}
    (ha : a < a') (hab : a' < b') (hb : b' < b) (hc : c < c') (hcd : c' < d') (hd : d' < d)
    {L : ℂ → E} (hL : AnalyticOnNhd ℂ L (ORect a b c d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ → E, Differentiable ℂ P ∧ ∀ z ∈ CRect a' b' c' d', ‖L z - P z‖ < ε := by
  let a₂ := (a + a') / 2
  let b₂ := (b' + b) / 2
  let c₂ := (c + c') / 2
  let d₂ := (d' + d) / 2
  have ha₂ : a < a₂ ∧ a₂ < a' := ⟨by simp only [a₂]; linarith, by simp only [a₂]; linarith⟩
  have hb₂ : b' < b₂ ∧ b₂ < b := ⟨by simp only [b₂]; linarith, by simp only [b₂]; linarith⟩
  have hc₂ : c < c₂ ∧ c₂ < c' := ⟨by simp only [c₂]; linarith, by simp only [c₂]; linarith⟩
  have hd₂ : d' < d₂ ∧ d₂ < d := ⟨by simp only [d₂]; linarith, by simp only [d₂]; linarith⟩
  have hK_sub : CRect a₂ b₂ c₂ d₂ ⊆ ORect a b c d :=
    CRect_subset_ORect ha₂.1 hb₂.2 hc₂.1 hd₂.2
  have hLc : ContinuousOn L (CRect a₂ b₂ c₂ d₂) := hL.continuousOn.mono hK_sub
  have hLd : DifferentiableOn ℂ L (ORect a₂ b₂ c₂ d₂) :=
    hL.differentiableOn.mono ((ORect_subset_CRect _ _ _ _).trans hK_sub)
  have hK' : IsCompact (CRect a' b' c' d') := isCompact_CRect _ _ _ _
  -- Helper to approximate a single Cauchy line integral by an entire function
  have approx_edge : ∀ {u v : ℝ} (huv : u < v) {γ : ℝ → ℂ} {g : ℝ → E},
      ContinuousOn γ (Icc u v) → ContinuousOn g (Icc u v) →
      (∀ t ∈ Icc u v, γ t ∉ CRect a' b' c' d') →
      ∀ δ > 0, ∃ P : ℂ → E, Differentiable ℂ P ∧
        ∀ z ∈ CRect a' b' c' d', ‖(∫ t in u..v, (γ t - z)⁻¹ • g t) - P z‖ < δ := by
    intro u v huv γ g hγ hg hout δ hδ
    obtain ⟨N, w, coeff, hw_mem, hriem⟩ := riemann_approx_cauchy_line huv hγ hg hK'
      (fun z hz t ht h0 => hout t ht (h0 ▸ hz)) (half_pos hδ)
    have happrox_j : ∀ j : Fin N, ∃ pj : ℂ → ℂ, Differentiable ℂ pj ∧
        ∀ z ∈ CRect a' b' c' d', ‖(w j - z)⁻¹ • coeff j - pj z • coeff j‖ < δ / (2 * (N + 1)) := by
      intro j
      obtain ⟨t, ht, hwt⟩ := hw_mem j
      have hwj_out : w j ∉ CRect a' b' c' d' := hwt ▸ hout t ht
      have hpos : 0 < δ / (2 * (N + 1) * (‖coeff j‖ + 1)) := by positivity
      obtain ⟨pj, hpj_diff, hpj_err⟩ := approx_inv_sub_entire hwj_out hpos
      refine ⟨pj, hpj_diff, fun z hz => ?_⟩
      rw [← sub_smul, norm_smul]
      calc ‖(w j - z)⁻¹ - pj z‖ * ‖coeff j‖
          ≤ ‖(w j - z)⁻¹ - pj z‖ * (‖coeff j‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (δ / (2 * (N + 1) * (‖coeff j‖ + 1))) * (‖coeff j‖ + 1) :=
            mul_lt_mul_of_pos_right (hpj_err z hz) (by positivity)
        _ = δ / (2 * (N + 1)) := by field_simp [show ‖coeff j‖ + 1 ≠ 0 by positivity]
    choose pj hpj_diff hpj_err using happrox_j
    refine ⟨fun z => ∑ j : Fin N, pj j z • coeff j,
      Differentiable.fun_sum fun j _ => (hpj_diff j).smul_const _, fun z hz => ?_⟩
    have hsum_err : ‖(∑ j : Fin N, (w j - z)⁻¹ • coeff j) - ∑ j : Fin N, pj j z • coeff j‖ < δ / 2 := by
      rw [← Finset.sum_sub_distrib]
      have hle : ‖∑ j : Fin N, ((w j - z)⁻¹ • coeff j - pj j z • coeff j)‖ ≤
          ∑ j : Fin N, ‖(w j - z)⁻¹ • coeff j - pj j z • coeff j‖ := norm_sum_le _ _
      by_cases hN0 : N = 0
      · subst hN0; simp [half_pos hδ]
      · have hlt : ∑ j : Fin N, ‖(w j - z)⁻¹ • coeff j - pj j z • coeff j‖ <
            ∑ _j : Fin N, δ / (2 * (N + 1)) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩)
            fun j _ => hpj_err j z hz
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
        have hle2 : (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) ≤ δ / 2 := by
          have : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc (N : ℝ) * (δ / (2 * ((N : ℝ) + 1))) = (δ / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by
                field_simp
            _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = δ / 2 := mul_one _
        exact hle.trans_lt (hlt.trans_le hle2)
    calc ‖(∫ t in u..v, (γ t - z)⁻¹ • g t) - ∑ j : Fin N, pj j z • coeff j‖
        = ‖((∫ t in u..v, (γ t - z)⁻¹ • g t) - ∑ j : Fin N, (w j - z)⁻¹ • coeff j) +
            ((∑ j : Fin N, (w j - z)⁻¹ • coeff j) - ∑ j : Fin N, pj j z • coeff j)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖(∫ t in u..v, (γ t - z)⁻¹ • g t) - ∑ j : Fin N, (w j - z)⁻¹ • coeff j‖ +
          ‖(∑ j : Fin N, (w j - z)⁻¹ • coeff j) - ∑ j : Fin N, pj j z • coeff j‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hriem z hz) hsum_err
      _ = δ := add_halves δ
  have hδ4 : 0 < Real.pi * ε / 2 := by positivity
  obtain ⟨P1, hP1d, hP1e⟩ := approx_edge (u := a₂) (v := b₂) (by linarith [ha₂.2, hb₂.1])
    (γ := fun x => (x : ℂ) + (c₂ : ℂ) * I) (g := fun x => L ((x : ℂ) + (c₂ : ℂ) * I))
    (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
    (hLc.comp (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
      fun x hx => ⟨by simpa using hx.1, by simpa using hx.2, by simp, by simp; linarith [hc₂.2, hd₂.1]⟩)
    (fun x _ hmem => by simp [CRect] at hmem; linarith [hmem.2.2.1, hc₂.2]) _ hδ4
  obtain ⟨P2, hP2d, hP2e⟩ := approx_edge (u := a₂) (v := b₂) (by linarith [ha₂.2, hb₂.1])
    (γ := fun x => (x : ℂ) + (d₂ : ℂ) * I) (g := fun x => L ((x : ℂ) + (d₂ : ℂ) * I))
    (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
    (hLc.comp (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
      fun x hx => ⟨by simpa using hx.1, by simpa using hx.2, by simp; linarith [hc₂.2, hd₂.1], by simp⟩)
    (fun x _ hmem => by simp [CRect] at hmem; linarith [hmem.2.2.2, hd₂.1]) _ hδ4
  obtain ⟨P3, hP3d, hP3e⟩ := approx_edge (u := c₂) (v := d₂) (by linarith [hc₂.2, hd₂.1])
    (γ := fun y => (b₂ : ℂ) + (y : ℂ) * I) (g := fun y => L ((b₂ : ℂ) + (y : ℂ) * I))
    (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
    (hLc.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      fun y hy => ⟨by simp; linarith [ha₂.2, hb₂.1], by simp, by simpa using hy.1, by simpa using hy.2⟩)
    (fun y _ hmem => by simp [CRect] at hmem; linarith [hmem.2.1, hb₂.1]) _ hδ4
  obtain ⟨P4, hP4d, hP4e⟩ := approx_edge (u := c₂) (v := d₂) (by linarith [hc₂.2, hd₂.1])
    (γ := fun y => (a₂ : ℂ) + (y : ℂ) * I) (g := fun y => L ((a₂ : ℂ) + (y : ℂ) * I))
    (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
    (hLc.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      fun y hy => ⟨by simp, by simp; linarith [ha₂.2, hb₂.1], by simpa using hy.1, by simpa using hy.2⟩)
    (fun y _ hmem => by simp [CRect] at hmem; linarith [hmem.1, ha₂.2]) _ hδ4
  let P : ℂ → E := fun z =>
    (2 * (Real.pi : ℂ) * I)⁻¹ • (P1 z - P2 z + I • P3 z - I • P4 z)
  refine ⟨P, (((hP1d.sub hP2d).add (hP3d.const_smul I)).sub (hP4d.const_smul I)).const_smul _,
    fun z hz => ?_⟩
  have hzO : z ∈ ORect a₂ b₂ c₂ d₂ := CRect_subset_ORect ha₂.2 hb₂.1 hc₂.2 hd₂.1 hz
  have hcauchy := cauchy_rect_formula hLc hLd hzO
  have hne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hL_eq : L z = (2 * (Real.pi : ℂ) * I)⁻¹ •
      ((∫ x : ℝ in a₂..b₂, ((x : ℂ) + (c₂ : ℂ) * I - z)⁻¹ • L ((x : ℂ) + (c₂ : ℂ) * I)) -
       (∫ x : ℝ in a₂..b₂, ((x : ℂ) + (d₂ : ℂ) * I - z)⁻¹ • L ((x : ℂ) + (d₂ : ℂ) * I)) +
       I • (∫ y : ℝ in c₂..d₂, ((b₂ : ℂ) + (y : ℂ) * I - z)⁻¹ • L ((b₂ : ℂ) + (y : ℂ) * I)) -
       I • (∫ y : ℝ in c₂..d₂, ((a₂ : ℂ) + (y : ℂ) * I - z)⁻¹ • L ((a₂ : ℂ) + (y : ℂ) * I))) := by
    rw [← hcauchy, inv_smul_smul₀ hne]
  rw [hL_eq]
  simp only [P, ← smul_sub, norm_smul, norm_inv]
  have hpi : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  rw [hpi]
  set I1 := ∫ x : ℝ in a₂..b₂, ((x : ℂ) + (c₂ : ℂ) * I - z)⁻¹ • L ((x : ℂ) + (c₂ : ℂ) * I)
  set I2 := ∫ x : ℝ in a₂..b₂, ((x : ℂ) + (d₂ : ℂ) * I - z)⁻¹ • L ((x : ℂ) + (d₂ : ℂ) * I)
  set I3 := ∫ y : ℝ in c₂..d₂, ((b₂ : ℂ) + (y : ℂ) * I - z)⁻¹ • L ((b₂ : ℂ) + (y : ℂ) * I)
  set I4 := ∫ y : ℝ in c₂..d₂, ((a₂ : ℂ) + (y : ℂ) * I - z)⁻¹ • L ((a₂ : ℂ) + (y : ℂ) * I)
  have hrearr : (I1 - I2 + I • I3 - I • I4) - (P1 z - P2 z + I • P3 z - I • P4 z) =
      (I1 - P1 z) - (I2 - P2 z) + I • (I3 - P3 z) - I • (I4 - P4 z) := by
    simp only [smul_sub]; abel
  rw [hrearr]
  have hbound : ‖(I1 - P1 z) - (I2 - P2 z) + I • (I3 - P3 z) - I • (I4 - P4 z)‖ < 2 * Real.pi * ε := by
    have t1 := hP1e z hz
    have t2 := hP2e z hz
    have t3 : ‖I • (I3 - P3 z)‖ < Real.pi * ε / 2 := by
      rw [norm_smul, Complex.norm_I, one_mul]; exact hP3e z hz
    have t4 : ‖I • (I4 - P4 z)‖ < Real.pi * ε / 2 := by
      rw [norm_smul, Complex.norm_I, one_mul]; exact hP4e z hz
    calc _ ≤ ‖(I1 - P1 z) - (I2 - P2 z) + I • (I3 - P3 z)‖ + ‖I • (I4 - P4 z)‖ := norm_sub_le _ _
      _ ≤ (‖(I1 - P1 z) - (I2 - P2 z)‖ + ‖I • (I3 - P3 z)‖) + ‖I • (I4 - P4 z)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖I1 - P1 z‖ + ‖I2 - P2 z‖) + ‖I • (I3 - P3 z)‖) + ‖I • (I4 - P4 z)‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ < ((Real.pi * ε / 2 + Real.pi * ε / 2) + Real.pi * ε / 2) + Real.pi * ε / 2 := by linarith
      _ = 2 * Real.pi * ε := by ring
  calc (2 * Real.pi)⁻¹ * _ < (2 * Real.pi)⁻¹ * (2 * Real.pi * ε) :=
        mul_lt_mul_of_pos_left hbound (inv_pos.mpr (by positivity))
    _ = ε := by field_simp [Real.pi_ne_zero]

/-- Helper wrappers around `NormedSpace.exp` over `ℂ` avoiding `NormedAlgebra ℚ A`. -/
lemma banachExp_add_of_commute {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {x y : A} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hxy
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

lemma banachExp_continuous {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] :
    Continuous (NormedSpace.exp : A → A) :=
  continuous_iff_continuousAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

lemma banachExp_isUnit {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (x : A) :
    IsUnit (NormedSpace.exp x) :=
  NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℂ)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

/-- Logarithm power series `log(1 - x) = -∑_{n≥0} x^{n+1} / (n+1)` in a Banach algebra. -/
noncomputable def banachLog {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (x : A) : A :=
  ∑' n : ℕ, -(((n + 1 : ℂ)⁻¹) • x ^ (n + 1))

lemma summable_banachLog {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {x : A} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => -(((n + 1 : ℂ)⁻¹) • x ^ (n + 1))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ‖x‖ ^ n * ‖x‖)
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_right ‖x‖) fun n => ?_
  rw [norm_neg, norm_smul, norm_inv]
  have h1 : (‖((n : ℂ) + 1)‖)⁻¹ ≤ 1 := by
    have hge : (1 : ℝ) ≤ ‖((n : ℂ) + 1)‖ := by
      have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_le_one_of_one_le₀ hge
  calc ‖(n : ℂ) + 1‖⁻¹ * ‖x ^ (n + 1)‖
      ≤ 1 * ‖x ^ (n + 1)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖x ^ (n + 1)‖ := one_mul _
    _ ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)
    _ = ‖x‖ ^ n * ‖x‖ := pow_succ ‖x‖ n

lemma analyticOnNhd_banachLog_comp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {U : Set ℂ} (hU : IsOpen U) {B : ℂ → A} (hB : AnalyticOnNhd ℂ B U)
    (hnorm : ∀ z ∈ U, ‖B z‖ < 1) :
    AnalyticOnNhd ℂ (fun z => banachLog (B z)) U := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => ?_) hU
  have hcont : ContinuousAt (fun z => ‖B z‖) z₀ :=
    (hB.continuousOn.continuousAt (hU.mem_nhds hz₀)).norm
  set r : ℝ := (‖B z₀‖ + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by simp only [r]; linarith [hnorm z₀ hz₀]
  have hlt : ‖B z₀‖ < r := by simp only [r]; linarith [hnorm z₀ hz₀]
  have hnhds : {z ∈ U | ‖B z‖ < r} ∈ 𝓝 z₀ :=
    Filter.inter_mem (hU.mem_nhds hz₀) (hcont.preimage_mem_nhds (Iio_mem_nhds hlt))
  obtain ⟨V, hVsub, hVopen, hz₀V⟩ := _root_.mem_nhds_iff.mp hnhds
  let S : ℕ → ℂ → A := fun N z => ∑ n ∈ Finset.range N, -(((n + 1 : ℂ)⁻¹) • B z ^ (n + 1))
  have hS_diff : ∀ N, DifferentiableOn ℂ (S N) V := fun N => by
    refine DifferentiableOn.fun_sum fun n _ => ?_
    exact (((hB.differentiableOn.mono (fun z hz => (hVsub hz).1)).pow (n + 1)).const_smul ((n + 1 : ℂ)⁻¹)).neg
  have hS_unif : TendstoUniformlyOn S (fun z => banachLog (B z)) atTop V := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ => r ^ N / (1 - r)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).div_const (1 - r)
    obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp htend).2 ε hε).exists_forall_of_atTop
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN z hz
    have hz_lt : ‖B z‖ < 1 := (hVsub hz).2.trans hr1
    have hsum := summable_banachLog hz_lt
    rw [dist_eq_norm]
    have hrem : banachLog (B z) - S N z = ∑' k : ℕ, -((((N + k : ℕ) + 1 : ℂ)⁻¹) • B z ^ (N + k + 1)) := by
      have htsum := hsum.sum_add_tsum_nat_add N
      unfold banachLog S
      rw [← htsum, add_sub_cancel_left]
      congr 1; ext k; rw [add_comm k N]
    rw [hrem]
    have hpt_le : ∀ k : ℕ, ‖-((((N + k : ℕ) + 1 : ℂ)⁻¹) • B z ^ (N + k + 1))‖ ≤ r ^ N * r ^ k := by
      intro k
      rw [norm_neg, norm_smul, norm_inv]
      have h1 : ‖(((N + k : ℕ) : ℂ) + 1)‖⁻¹ ≤ 1 := by
        have : (((N + k : ℕ) : ℂ) + 1) = ((N + k + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k])
      calc ‖((N + k : ℕ) : ℂ) + 1‖⁻¹ * ‖B z ^ (N + k + 1)‖
          ≤ 1 * ‖B z ^ (N + k + 1)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ ‖B z‖ ^ (N + k + 1) := by rw [one_mul]; exact norm_pow_le' _ (Nat.succ_pos _)
        _ ≤ r ^ (N + k + 1) := pow_le_pow_left₀ (norm_nonneg _) (hVsub hz).2.le _
        _ = (r ^ N * r ^ k) * r := by rw [pow_succ, pow_add]
        _ ≤ (r ^ N * r ^ k) * 1 := mul_le_mul_of_nonneg_left hr1.le (by positivity)
        _ = r ^ N * r ^ k := mul_one _
    have hgeom_sum : Summable (fun k : ℕ => r ^ N * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ N)
    have hnorm_sum : Summable (fun k : ℕ => ‖-((((N + k : ℕ) + 1 : ℂ)⁻¹) • B z ^ (N + k + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le hgeom_sum
    have hle_tail : ‖∑' k : ℕ, -((((N + k : ℕ) + 1 : ℂ)⁻¹) • B z ^ (N + k + 1))‖ ≤
        ∑' k : ℕ, r ^ N * r ^ k :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans (Summable.tsum_le_tsum hpt_le hnorm_sum hgeom_sum)
    have htsum_eq : ∑' k : ℕ, r ^ N * r ^ k = r ^ N / (1 - r) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
    exact (hle_tail.trans_eq htsum_eq).trans_lt (hN₀ N hN)
  have hdiffV := hS_unif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall hS_diff) hVopen
  exact (hdiffV.differentiableAt (hVopen.mem_nhds hz₀V)).differentiableWithinAt

/-- `NormedSpace.exp (banachLog x) = 1 - x` for `‖x‖ < 1` in any complex Banach algebra. -/
lemma exp_banachLog {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {x : A} (hx : ‖x‖ < 1) : NormedSpace.exp (banachLog x) = 1 - x := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [banachLog, NormedSpace.exp_zero]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let R : ℝ := (1 + ‖x‖⁻¹) / 2
  have h1R : 1 < R := by
    have : 1 < ‖x‖⁻¹ := one_lt_inv₀ hxpos |>.mpr hx
    simp only [R]; linarith
  have hRx : R * ‖x‖ < 1 := by
    have : (1 + ‖x‖⁻¹) / 2 * ‖x‖ = (‖x‖ + 1) / 2 := by field_simp [hxpos.ne']
    simp only [R]; linarith
  let U : Set ℝ := Ioo (-R) R
  have hU : IsOpen U := isOpen_Ioo
  let g : ℝ → A := fun t => banachLog ((t : ℂ) • x)
  -- Commutativity of `g s` and `g t` (and with `x`)
  have hcomm_x : ∀ t : ℝ, Commute x (g t) := by
    intro t
    unfold g banachLog
    refine Commute.tsum_right x fun n => ?_
    rw [smul_pow]
    exact (((Commute.pow_right (Commute.refl x) (n + 1)).smul_right _).smul_right _).neg_right
  have hcomm_g : ∀ s t : ℝ, Commute (g s) (g t) := by
    intro s t
    unfold g banachLog
    refine Commute.tsum_left (g t) fun n => ?_
    rw [smul_pow]
    exact ((((hcomm_x t).pow_left (n + 1)).smul_left _).smul_left _).neg_left
  -- Derivative of `g` on `U` is `t ↦ - (x * Ring.inverse (1 - (t : ℂ) • x))`
  let S : ℕ → ℝ → A := fun N t => ∑ n ∈ Finset.range N, -(((n + 1 : ℂ)⁻¹) • ((t : ℂ) • x) ^ (n + 1))
  let S' : ℕ → ℝ → A := fun N t => ∑ n ∈ Finset.range N, -(((t : ℂ) ^ n) • x ^ (n + 1))
  have hS_deriv : ∀ N, ∀ t ∈ U, HasDerivAt (S N) (S' N t) t := by
    intro N t _
    have hterm : ∀ n ∈ Finset.range N,
        HasDerivAt (fun s : ℝ => -(((n + 1 : ℂ)⁻¹) • ((s : ℂ) • x) ^ (n + 1)))
          (-(((t : ℂ) ^ n) • x ^ (n + 1))) t := by
      intro n _
      have heq : (fun s : ℝ => -(((n + 1 : ℂ)⁻¹) • ((s : ℂ) • x) ^ (n + 1))) =
          fun s : ℝ => (-(((n + 1 : ℂ)⁻¹) * (s : ℂ) ^ (n + 1))) • x ^ (n + 1) := by
        ext s; rw [smul_pow, smul_smul, neg_smul]
      rw [heq]
      have hd1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n) t := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := t)).fun_pow (n + 1)
        simpa [mul_one] using h
      have hd2 : HasDerivAt (fun s : ℝ => -(((n + 1 : ℂ)⁻¹) * (s : ℂ) ^ (n + 1)))
          (-((t : ℂ) ^ n)) t := by
        have h := (hd1.const_mul ((n + 1 : ℂ)⁻¹)).neg
        have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have heq' : -((n + 1 : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n)) = -((t : ℂ) ^ n) := by
          push_cast
          rw [neg_inj, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        rwa [heq'] at h
      simpa [neg_smul] using hd2.smul_const (x ^ (n + 1))
    simpa [S, S'] using HasDerivAt.fun_sum hterm
  let g' : ℝ → A := fun t => -(x * Ring.inverse (1 - (t : ℂ) • x))
  have hS'_unif : TendstoUniformlyOn S' g' atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set ρ : ℝ := R * ‖x‖
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ < 1 := hRx
    have htend : Tendsto (fun N : ℕ => ‖x‖ * ρ ^ N / (1 - ρ)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul ‖x‖).div_const (1 - ρ)
    obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp htend).2 ε hε).exists_forall_of_atTop
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN t ht
    have htx_lt : ‖(t : ℂ) • x‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have htab : |t| < R := abs_lt.mpr ⟨ht.1, ht.2⟩
      exact (mul_lt_mul_of_pos_right htab hxpos).trans hRx
    have hinv_eq : Ring.inverse (1 - (t : ℂ) • x) = ∑' n : ℕ, ((t : ℂ) • x) ^ n :=
      NormedRing.inverse_one_sub _ htx_lt
    have hgeom_sum : Summable (fun n : ℕ => ((t : ℂ) • x) ^ n) :=
      HasSummableGeomSeries.summable_geometric_of_norm_lt_one _ htx_lt
    have hfun : (fun n : ℕ => -(((t : ℂ) ^ n) • x ^ (n + 1))) =
        fun n : ℕ => -(x * ((t : ℂ) • x) ^ n) := by
      ext n; rw [smul_pow, mul_smul_comm, ← pow_succ']
    have hg'_eq : g' t = ∑' n : ℕ, -(((t : ℂ) ^ n) • x ^ (n + 1)) := by
      rw [hfun, tsum_neg, hgeom_sum.tsum_mul_left, ← hinv_eq]
    have hsum' : Summable (fun n : ℕ => -(((t : ℂ) ^ n) • x ^ (n + 1))) :=
      hfun ▸ (hgeom_sum.mul_left x).neg
    rw [dist_eq_norm, hg'_eq]
    have hrem : (∑' n : ℕ, -(((t : ℂ) ^ n) • x ^ (n + 1))) - S' N t =
        ∑' k : ℕ, -(((t : ℂ) ^ (N + k)) • x ^ (N + k + 1)) := by
      have htsum := hsum'.sum_add_tsum_nat_add N
      unfold S'
      rw [← htsum, add_sub_cancel_left]
      congr 1; ext k; rw [add_comm k N]
    rw [hrem]
    have hpt_le : ∀ k : ℕ, ‖-(((t : ℂ) ^ (N + k)) • x ^ (N + k + 1))‖ ≤ ‖x‖ * ρ ^ N * ρ ^ k := by
      intro k
      rw [norm_neg, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have htab : |t| ≤ R := (abs_lt.mpr ⟨ht.1, ht.2⟩).le
      calc |t| ^ (N + k) * ‖x ^ (N + k + 1)‖
          ≤ |t| ^ (N + k) * ‖x‖ ^ (N + k + 1) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' x (Nat.succ_pos _)) (by positivity)
        _ ≤ R ^ (N + k) * ‖x‖ ^ (N + k + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) htab _) (by positivity)
        _ = ‖x‖ * ρ ^ N * ρ ^ k := by
            simp only [ρ, mul_pow, pow_succ, pow_add]; ring
    have hgeom_sum' : Summable (fun k : ℕ => ‖x‖ * ρ ^ N * ρ ^ k) :=
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left (‖x‖ * ρ ^ N)
    have hnorm_sum' : Summable (fun k : ℕ => ‖-(((t : ℂ) ^ (N + k)) • x ^ (N + k + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le hgeom_sum'
    have hle : ‖∑' k : ℕ, -(((t : ℂ) ^ (N + k)) • x ^ (N + k + 1))‖ ≤
        ∑' k : ℕ, ‖x‖ * ρ ^ N * ρ ^ k :=
      (norm_tsum_le_tsum_norm hnorm_sum').trans (Summable.tsum_le_tsum hpt_le hnorm_sum' hgeom_sum')
    have htsum_eq : ∑' k : ℕ, ‖x‖ * ρ ^ N * ρ ^ k = ‖x‖ * ρ ^ N / (1 - ρ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
    exact (hle.trans_eq htsum_eq).trans_lt (hN₀ N hN)
  have hg_deriv : ∀ t ∈ U, HasDerivAt g (g' t) t := by
    intro t ht
    refine hasDerivAt_of_tendstoLocallyUniformlyOn hU hS'_unif.tendstoLocallyUniformlyOn
      (Eventually.of_forall hS_deriv) (fun s hs => ?_) ht
    have hs_lt : ‖(s : ℂ) • x‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_right (abs_lt.mpr ⟨hs.1, hs.2⟩) hxpos).trans hRx
    exact (summable_banachLog hs_lt).hasSum.tendsto_sum_nat
  -- Differentiate `Φ t = exp (-g t) * (1 - (t : ℂ) • x)` on `U`
  let Φ : ℝ → A := fun t => NormedSpace.exp (-g t) * (1 - (t : ℂ) • x)
  have hΦ_deriv : ∀ t ∈ U, HasDerivAt Φ 0 t := by
    intro t ht
    have ht_lt : ‖(t : ℂ) • x‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_right (abs_lt.mpr ⟨ht.1, ht.2⟩) hxpos).trans hRx
    have hexp_deriv : HasDerivAt (fun s : ℝ => NormedSpace.exp (-g s))
        (NormedSpace.exp (-g t) * (-g' t)) t := by
      have hsub_deriv : HasDerivAt (fun s : ℝ => (-g s) - (-g t)) (-g' t) t := by
        simpa using (hg_deriv t ht).neg.sub_const (-g t)
      have h0 : (-g t) - (-g t) = 0 := sub_self _
      have hcomp : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-g s) - (-g t))) (-g' t) t := by
        have hf0 : HasFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) ((-g t) - (-g t)) := by
          rw [h0]
          exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
        simpa [Function.comp_def] using hf0.comp_hasDerivAt t hsub_deriv
      have hmul := hcomp.const_mul (NormedSpace.exp (-g t))
      refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp only
      have hc : Commute (-g t) ((-g s) - (-g t)) :=
        ((hcomm_g t s).neg_left.neg_right).sub_right (Commute.refl (-g t))
      rw [← banachExp_add_of_commute hc, add_sub_cancel]
    have hlin_deriv : HasDerivAt (fun s : ℝ => (1 : A) - (s : ℂ) • x) (-x) t := by
      have hd : HasDerivAt (fun s : ℝ => (s : ℂ) • x) x t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const x
      simpa using hd.const_sub 1
    have hprod := hexp_deriv.mul hlin_deriv
    have hunit : IsUnit (1 - (t : ℂ) • x) := (Units.oneSub ((t : ℂ) • x) ht_lt).isUnit
    have hinv_mul : Ring.inverse (1 - (t : ℂ) • x) * (1 - (t : ℂ) • x) = 1 :=
      Ring.inverse_mul_cancel _ hunit
    have hzero_d : NormedSpace.exp (-g t) * -g' t * (1 - (t : ℂ) • x) +
        NormedSpace.exp (-g t) * -x = 0 := by
      simp only [g', neg_neg]
      calc NormedSpace.exp (-g t) * (x * Ring.inverse (1 - (t : ℂ) • x)) * (1 - (t : ℂ) • x) +
            NormedSpace.exp (-g t) * (-x)
          = NormedSpace.exp (-g t) * (x * (Ring.inverse (1 - (t : ℂ) • x) * (1 - (t : ℂ) • x))) +
            NormedSpace.exp (-g t) * (-x) := by noncomm_ring
        _ = NormedSpace.exp (-g t) * (x * 1) + NormedSpace.exp (-g t) * (-x) := by rw [hinv_mul]
        _ = 0 := by noncomm_ring
    rwa [hzero_d] at hprod
  have hconst : Φ 1 = Φ 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (f := Φ)
      (f' := fun _ => (0 : A))
      (fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        exact hΦ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    exact sub_eq_zero.mp hint.symm
  have hΦ0 : Φ 0 = 1 := by
    simp [Φ, g, banachLog, NormedSpace.exp_zero]
  have hΦ1 : NormedSpace.exp (-banachLog x) * (1 - x) = 1 := by
    rw [hΦ0] at hconst
    simpa [Φ, g] using hconst
  calc NormedSpace.exp (banachLog x)
      = NormedSpace.exp (banachLog x) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (banachLog x) * (NormedSpace.exp (-banachLog x) * (1 - x)) := by rw [hΦ1]
    _ = (NormedSpace.exp (banachLog x) * NormedSpace.exp (-banachLog x)) * (1 - x) := by rw [mul_assoc]
    _ = NormedSpace.exp (banachLog x + -banachLog x) * (1 - x) := by
        rw [banachExp_add_of_commute (Commute.refl _).neg_right]
    _ = 1 - x := by rw [add_neg_cancel, NormedSpace.exp_zero, one_mul]

/-- Approximate an invertible holomorphic matrix function on a rectangle by an entire invertible one. -/
theorem runge_invertible_rect {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [FiniteDimensional ℂ A]
    {a a' b' b c c' d' d : ℝ}
    (ha : a < a') (hab : a' < b') (hb : b' < b) (hc : c < c') (hcd : c' < d') (hd : d' < d)
    {F : ℂ → A} (hF : AnalyticOnNhd ℂ F (ORect a b c d))
    (hFunit : ∀ z ∈ ORect a b c d, IsUnit (F z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ℂ → A, Differentiable ℂ E ∧ (∀ z, IsUnit (E z)) ∧
      ∀ z ∈ CRect a' b' c' d', ‖Ring.inverse (E z) * F z - 1‖ < ε := by
  let a₂ := (a + a') / 2
  let b₂ := (b' + b) / 2
  let c₂ := (c + c') / 2
  let d₂ := (d' + d) / 2
  have ha₂ : a < a₂ ∧ a₂ < a' := ⟨by simp only [a₂]; linarith, by simp only [a₂]; linarith⟩
  have hb₂ : b' < b₂ ∧ b₂ < b := ⟨by simp only [b₂]; linarith, by simp only [b₂]; linarith⟩
  have hc₂ : c < c₂ ∧ c₂ < c' := ⟨by simp only [c₂]; linarith, by simp only [c₂]; linarith⟩
  have hd₂ : d' < d₂ ∧ d₂ < d := ⟨by simp only [d₂]; linarith, by simp only [d₂]; linarith⟩
  let K₀ := CRect a₂ b₂ c₂ d₂
  let K := CRect a' b' c' d'
  have hK₀_sub : K₀ ⊆ ORect a b c d :=
    CRect_subset_ORect ha₂.1 hb₂.2 hc₂.1 hd₂.2
  let z₀ : ℂ := ((a' + b') / 2 : ℝ) + ((c' + d') / 2 : ℝ) * I
  have hz₀_K₀ : z₀ ∈ K₀ := ⟨by simp [z₀, a₂]; linarith, by simp [z₀, b₂]; linarith,
    by simp [z₀, c₂]; linarith, by simp [z₀, d₂]; linarith⟩
  have hFinv_an : AnalyticOnNhd ℂ (fun z => Ring.inverse (F z)) (ORect a b c d) :=
    analyticOnNhd_inverse.comp hF hFunit
  -- Map `(s, t, z) ↦ F(γ s z)⁻¹ * F(γ t z)` is uniformly continuous on `[0,1] × [0,1] × K₀`
  let γ : ℝ → ℂ → ℂ := fun t z => ((1 - t : ℝ) : ℂ) * z₀ + (t : ℂ) * z
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K₀, γ t z ∈ K₀ := by
    intro t ht z hz
    have hconv := convex_CRect a₂ b₂ c₂ d₂ hz₀_K₀ hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa [γ, Complex.real_smul] using hconv
  let Ψ : (ℝ × ℝ) × ℂ → A := fun p => Ring.inverse (F (γ p.1.1 p.2)) * F (γ p.1.2 p.2)
  have hΨ_cont : ContinuousOn Ψ ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ K₀) := by
    have hγc : Continuous (fun p : ℝ × ℂ => γ p.1 p.2) := by
      refine (Continuous.mul ?_ continuous_const).add (Continuous.mul ?_ continuous_snd)
      · exact Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
      · exact Complex.continuous_ofReal.comp continuous_fst
    have h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℂ => Ring.inverse (F (γ p.1.1 p.2)))
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ K₀) :=
      hFinv_an.continuousOn.comp
        (hγc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn
        fun p hp => hK₀_sub (hγ_mem p.1.1 hp.1.1 p.2 hp.2)
    have h2 : ContinuousOn (fun p : (ℝ × ℝ) × ℂ => F (γ p.1.2 p.2))
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ K₀) :=
      hF.continuousOn.comp
        (hγc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
        fun p hp => hK₀_sub (hγ_mem p.1.2 hp.1.2 p.2 hp.2)
    exact h1.mul h2
  have hΨ_uc := ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_CRect a₂ b₂ c₂ d₂)).uniformContinuousOn_of_continuous hΨ_cont
  rw [Metric.uniformContinuousOn_iff] at hΨ_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hΨ_uc (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := Nat.eq_zero_of_not_pos h0
    subst this; simp at hm; linarith [div_pos one_pos hδ_pos]
  let tk : ℕ → ℝ := fun k => (k : ℝ) / (m : ℝ)
  have htk_mem : ∀ k ≤ m, tk k ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (Nat.cast_le.mpr hk)⟩
  let B : Fin m → ℂ → A := fun k z =>
    Ring.inverse (F (γ (tk k.1) z)) * F (γ (tk (k.1 + 1)) z)
  have hB_an : ∀ k : Fin m, AnalyticOnNhd ℂ (B k) (ORect a₂ b₂ c₂ d₂) := by
    intro k
    have hγ_an : ∀ t : ℝ, AnalyticOnNhd ℂ (fun z => γ t z) (ORect a₂ b₂ c₂ d₂) := fun t =>
      analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
    have h1 := hFinv_an.comp (hγ_an (tk k.1)) fun z hz =>
      hK₀_sub (hγ_mem (tk k.1) (htk_mem k.1 k.2.le) z (ORect_subset_CRect _ _ _ _ hz))
    have h2 := hF.comp (hγ_an (tk (k.1 + 1))) fun z hz =>
      hK₀_sub (hγ_mem (tk (k.1 + 1)) (htk_mem (k.1 + 1) k.2) z (ORect_subset_CRect _ _ _ _ hz))
    exact h1.mul h2
  have hB_close : ∀ k : Fin m, ∀ z ∈ K₀, ‖1 - B k z‖ < 1 / 2 := by
    intro k z hz
    have hdiag : Ψ ((tk k.1, tk k.1), z) = 1 :=
      Ring.inverse_mul_cancel _ (hFunit _ (hK₀_sub (hγ_mem _ (htk_mem k.1 k.2.le) z hz)))
    have hdist : dist ((tk k.1, tk k.1), z) ((tk k.1, tk (k.1 + 1)), z) < δ := by
      simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, max_eq_right dist_nonneg]
      rw [Real.dist_eq]
      have hsub : tk k.1 - tk (k.1 + 1) = -(1 / (m : ℝ)) := by
        simp only [tk, Nat.cast_add, Nat.cast_one]; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
      exact (div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr
        (by have := (div_lt_iff₀ hδ_pos).mp hm; linarith)
    have h := hδ ((tk k.1, tk k.1), z) ⟨⟨htk_mem k.1 k.2.le, htk_mem k.1 k.2.le⟩, hz⟩
      ((tk k.1, tk (k.1 + 1)), z) ⟨⟨htk_mem k.1 k.2.le, htk_mem (k.1 + 1) k.2⟩, hz⟩ hdist
    simpa [dist_eq_norm, hdiag, Ψ, B] using h
  -- Logarithm `L k z = banachLog (1 - B k z)` satisfies `exp (L k z) = B k z`
  let L : Fin m → ℂ → A := fun k z => banachLog (1 - B k z)
  have hL_an : ∀ k : Fin m, AnalyticOnNhd ℂ (L k) (ORect a₂ b₂ c₂ d₂) := fun k =>
    analyticOnNhd_banachLog_comp (isOpen_ORect _ _ _ _) (analyticOnNhd_const.sub (hB_an k))
      fun z hz => (hB_close k z (ORect_subset_CRect _ _ _ _ hz)).trans (by norm_num)
  have hexp_L : ∀ k : Fin m, ∀ z ∈ K₀, NormedSpace.exp (L k z) = B k z := fun k z hz => by
    have h := exp_banachLog ((hB_close k z hz).trans (by norm_num))
    simpa [L] using h
  -- Product identity `F z = F z₀ * (List.ofFn fun k => exp (L k z)).prod` on `K₀`
  have hprod_F : ∀ z ∈ K₀,
      F z = F z₀ * (List.ofFn fun k : Fin m => NormedSpace.exp (L k z)).prod := by
    intro z hz
    have hstep : ∀ j (hj : j ≤ m),
        F (γ (tk j) z) = F z₀ * ((List.range j).map fun k =>
          Ring.inverse (F (γ (tk k) z)) * F (γ (tk (k + 1)) z)).prod := by
      intro j hj
      induction j with
      | zero => simp [tk, γ]
      | succ j ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton, ← mul_assoc, ← ih (Nat.le_of_succ_le hj)]
        have hu := hFunit _ (hK₀_sub (hγ_mem _ (htk_mem j (Nat.le_of_succ_le hj)) z hz))
        rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
    have h1 := hstep m le_rfl
    have hγ1 : γ (tk m) z = z := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      simp [tk, γ, div_self hm_ne]
    rw [hγ1] at h1
    rw [h1]
    congr 1
    have hlist : (List.ofFn fun k : Fin m => NormedSpace.exp (L k z)) =
        (List.range m).map (fun k => Ring.inverse (F (γ (tk k) z)) * F (γ (tk (k + 1)) z)) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      exact hexp_L ⟨i, by simpa using hi1⟩ z hz
    rw [hlist]
  -- Continuity of the inverse-product map `(X₀, ..., X_{m-1}, z) ↦ E(X)⁻¹ * F z`
  let prodInv : (Fin m → A) → A := fun X =>
    ((List.ofFn fun k : Fin m => NormedSpace.exp (-X k)).reverse.prod) * Ring.inverse (F z₀)
  have hprodInv_eq : ∀ (X : Fin m → A),
      prodInv X * (F z₀ * (List.ofFn fun k : Fin m => NormedSpace.exp (X k)).prod) = 1 := by
    intro X
    have hrev : ∀ (l : List A),
        (l.map (fun a => NormedSpace.exp (-a))).reverse.prod * (l.map NormedSpace.exp).prod = 1 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one]
        calc (l.map fun a => NormedSpace.exp (-a)).reverse.prod * NormedSpace.exp (-a) *
              (NormedSpace.exp a * (l.map NormedSpace.exp).prod)
            = (l.map fun a => NormedSpace.exp (-a)).reverse.prod *
              (NormedSpace.exp (-a) * NormedSpace.exp a) * (l.map NormedSpace.exp).prod := by
              simp only [mul_assoc]
          _ = (l.map fun a => NormedSpace.exp (-a)).reverse.prod * 1 *
              (l.map NormedSpace.exp).prod := by
              rw [← banachExp_add_of_commute (Commute.refl a).neg_left, neg_add_cancel,
                  NormedSpace.exp_zero]
          _ = 1 := by rw [mul_one]; exact ih
    have hl1 : (List.ofFn fun k : Fin m => NormedSpace.exp (-X k)) =
        (List.ofFn X).map (fun a => NormedSpace.exp (-a)) := by
      rw [List.map_ofFn]; rfl
    have hl2 : (List.ofFn fun k : Fin m => NormedSpace.exp (X k)) =
        (List.ofFn X).map NormedSpace.exp := by
      rw [List.map_ofFn]; rfl
    have hu0 : IsUnit (F z₀) := hFunit z₀ (hK₀_sub hz₀_K₀)
    simp only [prodInv, hl1, hl2]
    calc ((List.ofFn X).map fun a => NormedSpace.exp (-a)).reverse.prod * Ring.inverse (F z₀) *
          (F z₀ * ((List.ofFn X).map NormedSpace.exp).prod)
        = ((List.ofFn X).map fun a => NormedSpace.exp (-a)).reverse.prod *
          (Ring.inverse (F z₀) * F z₀) * ((List.ofFn X).map NormedSpace.exp).prod := by
          simp only [mul_assoc]
      _ = ((List.ofFn X).map fun a => NormedSpace.exp (-a)).reverse.prod *
          ((List.ofFn X).map NormedSpace.exp).prod := by
          rw [Ring.inverse_mul_cancel _ hu0, mul_one]
      _ = 1 := hrev (List.ofFn X)
  -- `prodInv` is continuous on `Fin m → A`
  have hprodInv_cont : Continuous prodInv := by
    have hlist_cont : ∀ l : List (Fin m),
        Continuous (fun X : Fin m → A => (l.map fun k => NormedSpace.exp (-X k)).prod) := by
      intro l
      induction l with
      | nil => simpa using continuous_const
      | cons k l ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (banachExp_continuous.comp (continuous_apply k).neg).mul ih
    have heq : prodInv = fun X =>
        (((List.finRange m).reverse).map fun k => NormedSpace.exp (-X k)).prod *
          Ring.inverse (F z₀) := by
      ext X
      simp only [prodInv, ← List.map_reverse, List.ofFn_eq_map]
    rw [heq]
    exact (hlist_cont (List.finRange m).reverse).mul continuous_const
  -- Use compactness of `K` to pick `η > 0` such that if `∀ k, ‖L k z - X k‖ < η`, then `‖prodInv X * F z - 1‖ < ε`
  have hL_compact : IsCompact ((fun z => (fun k : Fin m => L k z)) '' K) :=
    (isCompact_CRect _ _ _ _).image_of_continuousOn
      (continuousOn_pi.mpr fun k => (hL_an k).continuousOn.mono
        (CRect_subset_ORect ha₂.2 hb₂.1 hc₂.2 hd₂.1))
  obtain ⟨M_L, hM_L⟩ := hL_compact.isBounded.subset_closedBall 0
  let B_L : Set (Fin m → A) := Metric.closedBall 0 (max M_L 0 + 1)
  have : ProperSpace A := FiniteDimensional.proper ℂ A
  have hG_uc : UniformContinuousOn (fun p : (Fin m → A) × ℂ => prodInv p.1 * F p.2) (B_L ×ˢ K) := by
    have hcont : ContinuousOn (fun p : (Fin m → A) × ℂ => prodInv p.1 * F p.2) (B_L ×ˢ K) :=
      (hprodInv_cont.continuousOn.comp continuousOn_fst fun p hp => hp.1).mul
        (hF.continuousOn.comp continuousOn_snd fun p hp =>
          hK₀_sub (CRect_mono ha₂.2.le hb₂.1.le hc₂.2.le hd₂.1.le hp.2))
    exact ((isCompact_closedBall _ _).prod (isCompact_CRect _ _ _ _)).uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hG_uc
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hG_uc ε hε
  let η : ℝ := min η₀ 1
  have hη_pos : 0 < η := lt_min hη₀_pos one_pos
  -- Approximate each `L k` on `K = CRect a' b' c' d'` by an entire `Ek`
  have happrox : ∀ k : Fin m, ∃ Ek : ℂ → A, Differentiable ℂ Ek ∧
      ∀ z ∈ K, ‖L k z - Ek z‖ < η := fun k =>
    runge_rect (a := a₂) (a' := a') (b' := b') (b := b₂) (c := c₂) (c' := c') (d' := d') (d := d₂)
      ha₂.2 hab hb₂.1 hc₂.2 hcd hd₂.1 (hL_an k) hη_pos
  choose Ek hEk_diff hEk_err using happrox
  let E : ℂ → A := fun z => F z₀ * (List.ofFn fun k : Fin m => NormedSpace.exp (Ek k z)).prod
  have hE_diff : Differentiable ℂ E := by
    have hlist_diff : ∀ l : List (Fin m),
        Differentiable ℂ (fun z => (l.map fun k => NormedSpace.exp (Ek k z)).prod) := by
      intro l
      induction l with
      | nil => simp [differentiable_const]
      | cons k l ih =>
        simp only [List.map_cons, List.prod_cons]
        have hexp_d : Differentiable ℂ (fun z => NormedSpace.exp (Ek k z)) := fun z =>
          (NormedSpace.exp_analytic (Ek k z)).differentiableAt.comp z (hEk_diff k z)
        exact hexp_d.mul ih
    have heq : E = fun z => F z₀ * ((List.finRange m).map fun k => NormedSpace.exp (Ek k z)).prod := by
      ext z; simp [E, List.ofFn_eq_map]
    rw [heq]
    exact (differentiable_const (F z₀)).mul (hlist_diff (List.finRange m))
  have hE_unit : ∀ z, IsUnit (E z) := by
    intro z
    refine (hFunit z₀ (hK₀_sub hz₀_K₀)).mul ?_
    have hlist_unit : ∀ l : List (Fin m),
        IsUnit ((l.map fun k => NormedSpace.exp (Ek k z)).prod) := by
      intro l
      induction l with
      | nil => simp
      | cons k l ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (banachExp_isUnit _).mul ih
    simpa [List.ofFn_eq_map] using hlist_unit (List.finRange m)
  refine ⟨E, hE_diff, hE_unit, fun z hz => ?_⟩
  -- Identify `Ring.inverse (E z)` with `prodInv (fun k => Ek k z)`
  have hE_inv : Ring.inverse (E z) = prodInv (fun k => Ek k z) := by
    have h1 := hprodInv_eq (fun k => Ek k z)
    have hu := hE_unit z
    calc Ring.inverse (E z) = 1 * Ring.inverse (E z) := (one_mul _).symm
      _ = (prodInv (fun k => Ek k z) * E z) * Ring.inverse (E z) := by rw [h1]
      _ = prodInv (fun k => Ek k z) * (E z * Ring.inverse (E z)) := mul_assoc _ _ _
      _ = prodInv (fun k => Ek k z) := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
  rw [hE_inv]
  have hzK₀ : z ∈ K₀ := CRect_mono ha₂.2.le hb₂.1.le hc₂.2.le hd₂.1.le hz
  have h1_eq : prodInv (fun k => L k z) * F z = 1 := by
    rw [hprod_F z hzK₀]
    exact hprodInv_eq (fun k => L k z)
  have hmem_L : (fun k => L k z) ∈ B_L := by
    have h := hM_L (mem_image_of_mem _ hz)
    simp only [B_L, mem_closedBall_zero_iff] at h ⊢
    exact h.trans (by linarith [le_max_left M_L 0])
  have hdist_pi : dist (fun k => Ek k z) (fun k => L k z) < η := by
    rw [dist_pi_lt_iff hη_pos]
    intro k
    rw [dist_eq_norm, norm_sub_rev]
    exact hEk_err k z hz
  have hmem_E : (fun k => Ek k z) ∈ B_L := by
    simp only [B_L, mem_closedBall_zero_iff]
    have h1 : ‖(fun k => L k z)‖ ≤ max M_L 0 := by
      have h := hM_L (mem_image_of_mem _ hz)
      simp only [mem_closedBall_zero_iff] at h
      exact h.trans (le_max_left _ _)
    have h2 : ‖(fun k => Ek k z) - (fun k => L k z)‖ < 1 := by
      simpa [dist_eq_norm] using hdist_pi.trans_le (min_le_right _ _)
    have htri : ‖(fun k => Ek k z)‖ ≤ ‖(fun k => Ek k z) - (fun k => L k z)‖ + ‖(fun k => L k z)‖ := by
      simpa using norm_add_le ((fun k => Ek k z) - (fun k => L k z)) (fun k => L k z)
    linarith
  have hdist_prod : dist ((fun k => Ek k z), z) ((fun k => L k z), z) < η₀ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hdist_pi.trans_le (min_le_left _ _)
  have hres := hη₀ ((fun k => Ek k z), z) ⟨hmem_E, hz⟩ ((fun k => L k z), z) ⟨hmem_L, hz⟩ hdist_prod
  simpa [dist_eq_norm, h1_eq] using hres

/-! ### Section 4: Full Cartan Splitting, Grid Gluing, Exhaustion, and Global Section -/

/-- Full horizontal Cartan splitting of any invertible holomorphic matrix function on an overlap. -/
theorem cartan_split_horiz {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [FiniteDimensional ℂ A] (h1 : ‖(1 : A)‖ ≤ 1)
    {a₁ a₂ a₂' b₁' b₁ b₂ c c' d' d : ℝ}
    (ha₁ : a₁ < a₂) (ha₂ : a₂ < a₂') (hab : a₂' < b₁') (hb₁ : b₁' < b₁) (hb₂ : b₁ < b₂)
    (hc : c < c') (hcd : c' < d') (hd : d' < d)
    {F : ℂ → A} (hF : AnalyticOnNhd ℂ F (ORect a₂ b₁ c d))
    (hFunit : ∀ z ∈ ORect a₂ b₁ c d, IsUnit (F z)) :
    ∃ F₁ F₂ : ℂ → A,
      AnalyticOnNhd ℂ F₁ (ORect a₁ b₁' c' d') ∧
      AnalyticOnNhd ℂ F₂ (ORect a₂' b₂ c' d') ∧
      (∀ z ∈ ORect a₁ b₁' c' d', IsUnit (F₁ z)) ∧
      (∀ z ∈ ORect a₂' b₂ c' d', IsUnit (F₂ z)) ∧
      (∀ z ∈ ORect a₂' b₁' c' d', F z = F₁ z * Ring.inverse (F₂ z)) := by
  let a₂m := (a₂ + a₂') / 2
  let b₁m := (b₁' + b₁) / 2
  let cm := (c + c') / 2
  let dm := (d' + d) / 2
  have ha₂m : a₂ < a₂m ∧ a₂m < a₂' := ⟨by simp only [a₂m]; linarith, by simp only [a₂m]; linarith⟩
  have hb₁m : b₁' < b₁m ∧ b₁m < b₁ := ⟨by simp only [b₁m]; linarith, by simp only [b₁m]; linarith⟩
  have hcm : c < cm ∧ cm < c' := ⟨by simp only [cm]; linarith, by simp only [cm]; linarith⟩
  have hdm : d' < dm ∧ dm < d := ⟨by simp only [dm]; linarith, by simp only [dm]; linarith⟩
  obtain ⟨ε, hε, hsmall⟩ := small_cartan_split h1
    (a₁ := a₁) (a₂ := a₂m) (a₂' := a₂') (b₁' := b₁') (b₁ := b₁m) (b₂ := b₂)
    (c := cm) (c' := c') (d' := d') (d := dm)
    (ha₁.trans ha₂m.1) ha₂m.2 hab hb₁m.1 (hb₁m.2.trans hb₂) hcm.2 hcd hdm.1
  obtain ⟨E, hE_diff, hE_unit, hE_err⟩ := runge_invertible_rect
    (a := a₂) (a' := a₂m) (b' := b₁m) (b := b₁) (c := c) (c' := cm) (d' := dm) (d := d)
    ha₂m.1 (by linarith [ha₂m.2, hb₁m.1]) hb₁m.2 hcm.1 (by linarith [hcm.2, hdm.1]) hdm.2
    hF hFunit hε
  have hE_an : AnalyticOnNhd ℂ E univ :=
    hE_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hEinv_an : AnalyticOnNhd ℂ (fun z => Ring.inverse (E z)) univ :=
    analyticOnNhd_inverse.comp hE_an (fun z _ => hE_unit z)
  let G : ℂ → A := fun z => Ring.inverse (E z) * F z
  have hG_an : AnalyticOnNhd ℂ G (ORect a₂ b₁ c d) :=
    (hEinv_an.mono (subset_univ _)).mul hF
  have hK_sub : CRect a₂m b₁m cm dm ⊆ ORect a₂ b₁ c d :=
    CRect_subset_ORect ha₂m.1 hb₁m.2 hcm.1 hdm.2
  obtain ⟨G₁, G₂, hG₁_an, hG₂_an, hG₁_u, hG₂_u, hG_eq⟩ := hsmall G
    (hG_an.continuousOn.mono hK_sub)
    (hG_an.differentiableOn.mono ((ORect_subset_CRect _ _ _ _).trans hK_sub))
    (fun z hz => (hE_err z hz).le)
  refine ⟨fun z => E z * G₁ z, G₂,
    (hE_an.mono (subset_univ _)).mul hG₁_an, hG₂_an,
    fun z hz => (hE_unit z).mul (hG₁_u z hz), hG₂_u, fun z hz => ?_⟩
  have hEq := hG_eq z hz
  calc F z = (E z * Ring.inverse (E z)) * F z := by rw [Ring.mul_inverse_cancel _ (hE_unit z), one_mul]
    _ = E z * G z := by simp only [G, mul_assoc]
    _ = E z * (G₁ z * Ring.inverse (G₂ z)) := by rw [hEq]
    _ = (E z * G₁ z) * Ring.inverse (G₂ z) := by rw [mul_assoc]

/-- Full vertical Cartan splitting obtained from horizontal splitting by 90-degree rotation. -/
theorem cartan_split_vert {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [FiniteDimensional ℂ A] (h1 : ‖(1 : A)‖ ≤ 1)
    {a a' b' b c₁ c₂ c₂' d₁' d₁ d₂ : ℝ}
    (ha : a < a') (hab : a' < b') (hb : b' < b)
    (hc₁ : c₁ < c₂) (hc₂ : c₂ < c₂') (hcd : c₂' < d₁') (hd₁ : d₁' < d₁) (hd₂ : d₁ < d₂)
    {F : ℂ → A} (hF : AnalyticOnNhd ℂ F (ORect a b c₂ d₁))
    (hFunit : ∀ z ∈ ORect a b c₂ d₁, IsUnit (F z)) :
    ∃ F₁ F₂ : ℂ → A,
      AnalyticOnNhd ℂ F₁ (ORect a' b' c₁ d₁') ∧
      AnalyticOnNhd ℂ F₂ (ORect a' b' c₂' d₂) ∧
      (∀ z ∈ ORect a' b' c₁ d₁', IsUnit (F₁ z)) ∧
      (∀ z ∈ ORect a' b' c₂' d₂, IsUnit (F₂ z)) ∧
      (∀ z ∈ ORect a' b' c₂' d₁', F z = F₁ z * Ring.inverse (F₂ z)) := by
  let rot : ℂ → ℂ := fun w => I * w
  let unrot : ℂ → ℂ := fun z => -I * z
  have hrot_unrot : ∀ z, rot (unrot z) = z := fun z => by
    simp only [rot, unrot]
    calc I * (-I * z) = -(I * I) * z := by ring
      _ = z := by rw [I_mul_I]; ring
  have hrot_an : AnalyticOnNhd ℂ rot univ := analyticOnNhd_const.mul analyticOnNhd_id
  have hunrot_an : AnalyticOnNhd ℂ unrot univ := analyticOnNhd_const.mul analyticOnNhd_id
  have hrot_mem : ∀ w ∈ ORect c₂ d₁ (-b) (-a), rot w ∈ ORect a b c₂ d₁ := by
    rintro w ⟨h1', h2', h3', h4'⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [rot, mul_re, mul_im, I_re, I_im] <;> linarith
  have hunrot_mem : ∀ {p q r s : ℝ} {z : ℂ}, z ∈ ORect p q r s → unrot z ∈ ORect r s (-q) (-p) := by
    rintro p q r s z ⟨h1', h2', h3', h4'⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [unrot, neg_mul, neg_re, neg_im, mul_re, mul_im, I_re, I_im] <;> linarith
  obtain ⟨G₁, G₂, hG₁_an, hG₂_an, hG₁_u, hG₂_u, hG_eq⟩ := cartan_split_horiz h1
    (a₁ := c₁) (a₂ := c₂) (a₂' := c₂') (b₁' := d₁') (b₁ := d₁) (b₂ := d₂)
    (c := -b) (c' := -b') (d' := -a') (d := -a)
    hc₁ hc₂ hcd hd₁ hd₂ (by linarith) (by linarith) (by linarith)
    (hF.comp (hrot_an.mono (subset_univ _)) hrot_mem)
    (fun w hw => hFunit _ (hrot_mem w hw))
  refine ⟨fun z => G₁ (unrot z), fun z => G₂ (unrot z),
    hG₁_an.comp (hunrot_an.mono (subset_univ _)) (fun z hz => hunrot_mem hz),
    hG₂_an.comp (hunrot_an.mono (subset_univ _)) (fun z hz => hunrot_mem hz),
    fun z hz => hG₁_u _ (hunrot_mem hz),
    fun z hz => hG₂_u _ (hunrot_mem hz), fun z hz => ?_⟩
  have h := hG_eq (unrot z) (hunrot_mem hz)
  dsimp only [Function.comp_apply] at h
  rwa [hrot_unrot] at h

abbrev Mat (r : ℕ) := (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)

lemma norm_one_mat_le (r : ℕ) : ‖(1 : Mat r)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp

/-- Holomorphic trivialization of a bundle atlas `B` on an open set `U`. -/
def IsTrivOn {ι : Type*} {r : ℕ} (B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r)
    (U : Set ℂ) (T : ι → ℂ → Mat r) : Prop :=
  (∀ i, AnalyticOnNhd ℂ (T i) (U ∩ B.chart i)) ∧
  (∀ i, ∀ z ∈ U ∩ B.chart i, IsUnit (T i z)) ∧
  (∀ i j, ∀ z ∈ U ∩ B.chart i ∩ B.chart j, T i z = B.transition i j z * T j z)

lemma transition_mul_eq {ι : Type*} {r : ℕ} (B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r)
    {i j k : ι} {z : ℂ} (hi : z ∈ B.chart i) (hj : z ∈ B.chart j) (hk : z ∈ B.chart k) :
    B.transition i j z * B.transition j k z = B.transition i k z :=
  ContinuousLinearMap.ext fun v => B.transition_comp i j k z hi hj hk v

lemma transition_self_eq_one {ι : Type*} {r : ℕ} (B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r)
    {i : ι} {z : ℂ} (hi : z ∈ B.chart i) :
    B.transition i i z = 1 :=
  ContinuousLinearMap.ext fun v => B.transition_self i z hi v

lemma transition_isUnit {ι : Type*} {r : ℕ} (B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r)
    {i j : ι} {z : ℂ} (hi : z ∈ B.chart i) (hj : z ∈ B.chart j) :
    IsUnit (B.transition i j z) := by
  refine ⟨⟨B.transition i j z, B.transition j i z, ?_, ?_⟩, rfl⟩
  · rw [transition_mul_eq B hi hj hi, transition_self_eq_one B hi]
  · rw [transition_mul_eq B hj hi hj, transition_self_eq_one B hj]

lemma IsTrivOn.mono {ι : Type*} {r : ℕ} {B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r}
    {U V : Set ℂ} {T : ι → ℂ → Mat r} (hT : IsTrivOn B U T) (hVU : V ⊆ U) :
    IsTrivOn B V T :=
  ⟨fun i => (hT.1 i).mono (inter_subset_inter_left _ hVU),
   fun i z hz => hT.2.1 i z ⟨hVU hz.1, hz.2⟩,
   fun i j z hz => hT.2.2 i j z ⟨⟨hVU hz.1.1, hz.1.2⟩, hz.2⟩⟩

lemma triv_of_subset_chart {ι : Type*} {r : ℕ} (B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r)
    {U : Set ℂ} {i₀ : ι} (hsub : U ⊆ B.chart i₀) :
    IsTrivOn B U (fun i z => B.transition i i₀ z) := by
  refine ⟨fun i => (B.analytic_transition i i₀).mono (fun z hz => ⟨hz.2, hsub hz.1⟩),
    fun i z hz => transition_isUnit B hz.2 (hsub hz.1),
    fun i j z hz => (transition_mul_eq B hz.1.2 hz.2 (hsub hz.1.1)).symm⟩

/-- Ratio of two trivializations on a common open set `U` is chart-independent, analytic, and invertible. -/
lemma triv_ratio {ι : Type*} {r : ℕ} {B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r}
    {U : Set ℂ} (hU : IsOpen U) {T₁ T₂ : ι → ℂ → Mat r}
    (hT₁ : IsTrivOn B U T₁) (hT₂ : IsTrivOn B U T₂) :
    ∃ G : ℂ → Mat r,
      AnalyticOnNhd ℂ G U ∧
      (∀ z ∈ U, IsUnit (G z)) ∧
      (∀ i, ∀ z ∈ U ∩ B.chart i, G z = Ring.inverse (T₁ i z) * T₂ i z) := by
  choose ch hch using B.covers
  let G : ℂ → Mat r := fun z => Ring.inverse (T₁ (ch z) z) * T₂ (ch z) z
  have hagree : ∀ i, ∀ z ∈ U ∩ B.chart i, G z = Ring.inverse (T₁ i z) * T₂ i z := by
    intro i z ⟨hzU, hzi⟩
    have hzj : z ∈ B.chart (ch z) := hch z
    have h1 : T₁ (ch z) z = B.transition (ch z) i z * T₁ i z := hT₁.2.2 (ch z) i z ⟨⟨hzU, hzj⟩, hzi⟩
    have h2 : T₂ (ch z) z = B.transition (ch z) i z * T₂ i z := hT₂.2.2 (ch z) i z ⟨⟨hzU, hzj⟩, hzi⟩
    have hu_g : IsUnit (B.transition (ch z) i z) := transition_isUnit B hzj hzi
    have hu_t1 : IsUnit (T₁ i z) := hT₁.2.1 i z ⟨hzU, hzi⟩
    have hinv_mul : Ring.inverse (B.transition (ch z) i z * T₁ i z) =
        Ring.inverse (T₁ i z) * Ring.inverse (B.transition (ch z) i z) := by
      rcases hu_g with ⟨ug, hug⟩
      rcases hu_t1 with ⟨ut, hut⟩
      rw [← hug, ← hut]
      change Ring.inverse ((ug * ut : (Mat r)ˣ) : Mat r) = _
      rw [Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
    simp only [G, h1, h2, hinv_mul]
    calc Ring.inverse (T₁ i z) * Ring.inverse (B.transition (ch z) i z) *
          (B.transition (ch z) i z * T₂ i z)
        = Ring.inverse (T₁ i z) *
          (Ring.inverse (B.transition (ch z) i z) * B.transition (ch z) i z) * T₂ i z := by
          simp only [mul_assoc]
      _ = Ring.inverse (T₁ i z) * T₂ i z := by
          rw [Ring.inverse_mul_cancel _ hu_g, mul_one]
  refine ⟨G, fun z hzU => ?_, fun z hzU => ?_, hagree⟩
  · have hopen : IsOpen (U ∩ B.chart (ch z)) := hU.inter (B.isOpen_chart (ch z))
    have hmem : z ∈ U ∩ B.chart (ch z) := ⟨hzU, hch z⟩
    have han_loc : AnalyticOnNhd ℂ (fun w => Ring.inverse (T₁ (ch z) w) * T₂ (ch z) w)
        (U ∩ B.chart (ch z)) :=
      (analyticOnNhd_inverse.comp (hT₁.1 (ch z)) (hT₁.2.1 (ch z))).mul (hT₂.1 (ch z))
    exact (han_loc z hmem).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U ∩ B.chart (ch z), hopen.mem_nhds hmem,
        fun w hw => (hagree (ch z) w hw).symm⟩)
  · exact (hT₁.2.1 (ch z) z ⟨hzU, hch z⟩).ringInverse.mul (hT₂.2.1 (ch z) z ⟨hzU, hch z⟩)

/-- Glue two holomorphic trivializations horizontally across overlapping rectangles. -/
lemma glue_horiz {ι : Type*} {r : ℕ} {B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r}
    {a₁ a₂ a₂' b₁' b₁ b₂ c c' d' d : ℝ}
    (ha₁ : a₁ < a₂) (ha₂ : a₂ < a₂') (hab : a₂' < b₁') (hb₁ : b₁' < b₁) (hb₂ : b₁ < b₂)
    (hc : c < c') (hcd : c' < d') (hd : d' < d)
    {T₁ T₂ : ι → ℂ → Mat r}
    (hT₁ : IsTrivOn B (ORect a₁ b₁ c d) T₁) (hT₂ : IsTrivOn B (ORect a₂ b₂ c d) T₂) :
    ∃ T : ι → ℂ → Mat r, IsTrivOn B (ORect a₁ b₂ c' d') T := by
  have hT₁_ov := hT₁.mono (ORect_mono ha₁.le le_rfl le_rfl le_rfl)
  have hT₂_ov := hT₂.mono (ORect_mono le_rfl hb₂.le le_rfl le_rfl)
  obtain ⟨G, hG_an, hG_u, hG_eq⟩ := triv_ratio (isOpen_ORect a₂ b₁ c d) hT₁_ov hT₂_ov
  obtain ⟨F₁, F₂, hF₁_an, hF₂_an, hF₁_u, hF₂_u, hF_eq⟩ := cartan_split_horiz (norm_one_mat_le r)
    ha₁ ha₂ hab hb₁ hb₂ hc hcd hd hG_an hG_u
  let T : ι → ℂ → Mat r := fun i z => if z.re < b₁' then T₁ i z * F₁ z else T₂ i z * F₂ z
  have hagree_ov : ∀ i, ∀ z ∈ ORect a₂' b₁' c' d' ∩ B.chart i, T₁ i z * F₁ z = T₂ i z * F₂ z := by
    intro i z ⟨hzO, hzi⟩
    have hz_ov : z ∈ ORect a₂ b₁ c d := ORect_mono ha₂.le hb₁.le hc.le hd.le hzO
    have hGz : G z = Ring.inverse (T₁ i z) * T₂ i z := hG_eq i z ⟨hz_ov, hzi⟩
    have hFz : G z = F₁ z * Ring.inverse (F₂ z) := hF_eq z hzO
    have hu1 : IsUnit (T₁ i z) := hT₁_ov.2.1 i z ⟨hz_ov, hzi⟩
    have huF2 : IsUnit (F₂ z) := hF₂_u z (ORect_mono le_rfl (hb₁.trans hb₂).le le_rfl le_rfl hzO)
    calc T₁ i z * F₁ z = T₁ i z * (F₁ z * (Ring.inverse (F₂ z) * F₂ z)) := by
            rw [Ring.inverse_mul_cancel _ huF2, mul_one]
      _ = T₁ i z * ((F₁ z * Ring.inverse (F₂ z)) * F₂ z) := by rw [mul_assoc]
      _ = T₁ i z * (G z * F₂ z) := by rw [hFz]
      _ = (T₁ i z * Ring.inverse (T₁ i z)) * T₂ i z * F₂ z := by simp only [hGz, mul_assoc]
      _ = T₂ i z * F₂ z := by rw [Ring.mul_inverse_cancel _ hu1, one_mul]
  have hT_eq1 : ∀ i, ∀ z ∈ ORect a₁ b₁' c' d' ∩ B.chart i, T i z = T₁ i z * F₁ z := by
    intro i z ⟨hzO, _⟩
    simp only [T, hzO.2.1, ↓reduceIte]
  have hT_eq2 : ∀ i, ∀ z ∈ ORect a₂' b₂ c' d' ∩ B.chart i, T i z = T₂ i z * F₂ z := by
    intro i z ⟨hzO, hzi⟩
    by_cases hlt : z.re < b₁'
    · simp only [T, hlt, ↓reduceIte]
      exact hagree_ov i z ⟨⟨hzO.1, hlt, hzO.2.2.1, hzO.2.2.2⟩, hzi⟩
    · simp only [T, hlt, ↓reduceIte]
  refine ⟨T, fun i z ⟨hzO, hzi⟩ => ?_, fun i z ⟨hzO, hzi⟩ => ?_, fun i j z ⟨⟨hzO, hzi⟩, hzj⟩ => ?_⟩
  · by_cases hlt : z.re < b₁'
    · have hz1 : z ∈ ORect a₁ b₁' c' d' ∩ B.chart i := ⟨⟨hzO.1, hlt, hzO.2.2.1, hzO.2.2.2⟩, hzi⟩
      have hopen : IsOpen (ORect a₁ b₁' c' d' ∩ B.chart i) :=
        (isOpen_ORect _ _ _ _).inter (B.isOpen_chart i)
      have han : AnalyticOnNhd ℂ (fun w => T₁ i w * F₁ w) (ORect a₁ b₁' c' d' ∩ B.chart i) :=
        ((hT₁.1 i).mono (inter_subset_inter_left _ (ORect_mono le_rfl hb₁.le hc.le hd.le))).mul
          (hF₁_an.mono inter_subset_left)
      exact (han z hz1).congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ORect a₁ b₁' c' d' ∩ B.chart i, hopen.mem_nhds hz1, fun w hw => (hT_eq1 i w hw).symm⟩)
    · have hz2 : z ∈ ORect a₂' b₂ c' d' ∩ B.chart i :=
        ⟨⟨by linarith, hzO.2.1, hzO.2.2.1, hzO.2.2.2⟩, hzi⟩
      have hopen : IsOpen (ORect a₂' b₂ c' d' ∩ B.chart i) :=
        (isOpen_ORect _ _ _ _).inter (B.isOpen_chart i)
      have han : AnalyticOnNhd ℂ (fun w => T₂ i w * F₂ w) (ORect a₂' b₂ c' d' ∩ B.chart i) :=
        ((hT₂.1 i).mono (inter_subset_inter_left _ (ORect_mono ha₂.le le_rfl hc.le hd.le))).mul
          (hF₂_an.mono inter_subset_left)
      exact (han z hz2).congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ORect a₂' b₂ c' d' ∩ B.chart i, hopen.mem_nhds hz2, fun w hw => (hT_eq2 i w hw).symm⟩)
  · by_cases hlt : z.re < b₁'
    · have hz1 : z ∈ ORect a₁ b₁' c' d' := ⟨hzO.1, hlt, hzO.2.2.1, hzO.2.2.2⟩
      rw [hT_eq1 i z ⟨hz1, hzi⟩]
      exact (hT₁.2.1 i z ⟨ORect_mono le_rfl hb₁.le hc.le hd.le hz1, hzi⟩).mul (hF₁_u z hz1)
    · have hz2 : z ∈ ORect a₂' b₂ c' d' := ⟨by linarith, hzO.2.1, hzO.2.2.1, hzO.2.2.2⟩
      rw [hT_eq2 i z ⟨hz2, hzi⟩]
      exact (hT₂.2.1 i z ⟨ORect_mono ha₂.le le_rfl hc.le hd.le hz2, hzi⟩).mul (hF₂_u z hz2)
  · by_cases hlt : z.re < b₁'
    · have hz1 : z ∈ ORect a₁ b₁' c' d' := ⟨hzO.1, hlt, hzO.2.2.1, hzO.2.2.2⟩
      rw [hT_eq1 i z ⟨hz1, hzi⟩, hT_eq1 j z ⟨hz1, hzj⟩]
      rw [hT₁.2.2 i j z ⟨⟨ORect_mono le_rfl hb₁.le hc.le hd.le hz1, hzi⟩, hzj⟩, mul_assoc]
    · have hz2 : z ∈ ORect a₂' b₂ c' d' := ⟨by linarith, hzO.2.1, hzO.2.2.1, hzO.2.2.2⟩
      rw [hT_eq2 i z ⟨hz2, hzi⟩, hT_eq2 j z ⟨hz2, hzj⟩]
      rw [hT₂.2.2 i j z ⟨⟨ORect_mono ha₂.le le_rfl hc.le hd.le hz2, hzi⟩, hzj⟩, mul_assoc]

/-- Glue two holomorphic trivializations vertically across overlapping rectangles. -/
lemma glue_vert {ι : Type*} {r : ℕ} {B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r}
    {a a' b' b c₁ c₂ c₂' d₁' d₁ d₂ : ℝ}
    (ha : a < a') (hab : a' < b') (hb : b' < b)
    (hc₁ : c₁ < c₂) (hc₂ : c₂ < c₂') (hcd : c₂' < d₁') (hd₁ : d₁' < d₁) (hd₂ : d₁ < d₂)
    {T₁ T₂ : ι → ℂ → Mat r}
    (hT₁ : IsTrivOn B (ORect a b c₁ d₁) T₁) (hT₂ : IsTrivOn B (ORect a b c₂ d₂) T₂) :
    ∃ T : ι → ℂ → Mat r, IsTrivOn B (ORect a' b' c₁ d₂) T := by
  have hT₁_ov := hT₁.mono (ORect_mono le_rfl le_rfl hc₁.le le_rfl)
  have hT₂_ov := hT₂.mono (ORect_mono le_rfl le_rfl le_rfl hd₂.le)
  obtain ⟨G, hG_an, hG_u, hG_eq⟩ := triv_ratio (isOpen_ORect a b c₂ d₁) hT₁_ov hT₂_ov
  obtain ⟨F₁, F₂, hF₁_an, hF₂_an, hF₁_u, hF₂_u, hF_eq⟩ := cartan_split_vert (norm_one_mat_le r)
    ha hab hb hc₁ hc₂ hcd hd₁ hd₂ hG_an hG_u
  let T : ι → ℂ → Mat r := fun i z => if z.im < d₁' then T₁ i z * F₁ z else T₂ i z * F₂ z
  have hagree_ov : ∀ i, ∀ z ∈ ORect a' b' c₂' d₁' ∩ B.chart i, T₁ i z * F₁ z = T₂ i z * F₂ z := by
    intro i z ⟨hzO, hzi⟩
    have hz_ov : z ∈ ORect a b c₂ d₁ := ORect_mono ha.le hb.le hc₂.le hd₁.le hzO
    have hGz : G z = Ring.inverse (T₁ i z) * T₂ i z := hG_eq i z ⟨hz_ov, hzi⟩
    have hFz : G z = F₁ z * Ring.inverse (F₂ z) := hF_eq z hzO
    have hu1 : IsUnit (T₁ i z) := hT₁_ov.2.1 i z ⟨hz_ov, hzi⟩
    have huF2 : IsUnit (F₂ z) := hF₂_u z (ORect_mono le_rfl le_rfl le_rfl (hd₁.trans hd₂).le hzO)
    calc T₁ i z * F₁ z = T₁ i z * (F₁ z * (Ring.inverse (F₂ z) * F₂ z)) := by
            rw [Ring.inverse_mul_cancel _ huF2, mul_one]
      _ = T₁ i z * ((F₁ z * Ring.inverse (F₂ z)) * F₂ z) := by rw [mul_assoc]
      _ = T₁ i z * (G z * F₂ z) := by rw [hFz]
      _ = (T₁ i z * Ring.inverse (T₁ i z)) * T₂ i z * F₂ z := by simp only [hGz, mul_assoc]
      _ = T₂ i z * F₂ z := by rw [Ring.mul_inverse_cancel _ hu1, one_mul]
  have hT_eq1 : ∀ i, ∀ z ∈ ORect a' b' c₁ d₁' ∩ B.chart i, T i z = T₁ i z * F₁ z := by
    intro i z ⟨hzO, _⟩
    simp only [T, hzO.2.2.2, ↓reduceIte]
  have hT_eq2 : ∀ i, ∀ z ∈ ORect a' b' c₂' d₂ ∩ B.chart i, T i z = T₂ i z * F₂ z := by
    intro i z ⟨hzO, hzi⟩
    by_cases hlt : z.im < d₁'
    · simp only [T, hlt, ↓reduceIte]
      exact hagree_ov i z ⟨⟨hzO.1, hzO.2.1, hzO.2.2.1, hlt⟩, hzi⟩
    · simp only [T, hlt, ↓reduceIte]
  refine ⟨T, fun i z ⟨hzO, hzi⟩ => ?_, fun i z ⟨hzO, hzi⟩ => ?_, fun i j z ⟨⟨hzO, hzi⟩, hzj⟩ => ?_⟩
  · by_cases hlt : z.im < d₁'
    · have hz1 : z ∈ ORect a' b' c₁ d₁' ∩ B.chart i := ⟨⟨hzO.1, hzO.2.1, hzO.2.2.1, hlt⟩, hzi⟩
      have hopen : IsOpen (ORect a' b' c₁ d₁' ∩ B.chart i) :=
        (isOpen_ORect _ _ _ _).inter (B.isOpen_chart i)
      have han : AnalyticOnNhd ℂ (fun w => T₁ i w * F₁ w) (ORect a' b' c₁ d₁' ∩ B.chart i) :=
        ((hT₁.1 i).mono (inter_subset_inter_left _ (ORect_mono ha.le hb.le le_rfl hd₁.le))).mul
          (hF₁_an.mono inter_subset_left)
      exact (han z hz1).congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ORect a' b' c₁ d₁' ∩ B.chart i, hopen.mem_nhds hz1, fun w hw => (hT_eq1 i w hw).symm⟩)
    · have hz2 : z ∈ ORect a' b' c₂' d₂ ∩ B.chart i :=
        ⟨⟨hzO.1, hzO.2.1, by linarith, hzO.2.2.2⟩, hzi⟩
      have hopen : IsOpen (ORect a' b' c₂' d₂ ∩ B.chart i) :=
        (isOpen_ORect _ _ _ _).inter (B.isOpen_chart i)
      have han : AnalyticOnNhd ℂ (fun w => T₂ i w * F₂ w) (ORect a' b' c₂' d₂ ∩ B.chart i) :=
        ((hT₂.1 i).mono (inter_subset_inter_left _ (ORect_mono ha.le hb.le hc₂.le le_rfl))).mul
          (hF₂_an.mono inter_subset_left)
      exact (han z hz2).congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ORect a' b' c₂' d₂ ∩ B.chart i, hopen.mem_nhds hz2, fun w hw => (hT_eq2 i w hw).symm⟩)
  · by_cases hlt : z.im < d₁'
    · have hz1 : z ∈ ORect a' b' c₁ d₁' := ⟨hzO.1, hzO.2.1, hzO.2.2.1, hlt⟩
      rw [hT_eq1 i z ⟨hz1, hzi⟩]
      exact (hT₁.2.1 i z ⟨ORect_mono ha.le hb.le le_rfl hd₁.le hz1, hzi⟩).mul (hF₁_u z hz1)
    · have hz2 : z ∈ ORect a' b' c₂' d₂ := ⟨hzO.1, hzO.2.1, by linarith, hzO.2.2.2⟩
      rw [hT_eq2 i z ⟨hz2, hzi⟩]
      exact (hT₂.2.1 i z ⟨ORect_mono ha.le hb.le hc₂.le le_rfl hz2, hzi⟩).mul (hF₂_u z hz2)
  · by_cases hlt : z.im < d₁'
    · have hz1 : z ∈ ORect a' b' c₁ d₁' := ⟨hzO.1, hzO.2.1, hzO.2.2.1, hlt⟩
      rw [hT_eq1 i z ⟨hz1, hzi⟩, hT_eq1 j z ⟨hz1, hzj⟩]
      rw [hT₁.2.2 i j z ⟨⟨ORect_mono ha.le hb.le le_rfl hd₁.le hz1, hzi⟩, hzj⟩, mul_assoc]
    · have hz2 : z ∈ ORect a' b' c₂' d₂ := ⟨hzO.1, hzO.2.1, by linarith, hzO.2.2.2⟩
      rw [hT_eq2 i z ⟨hz2, hzi⟩, hT_eq2 j z ⟨hz2, hzj⟩]
      rw [hT₂.2.2 i j z ⟨⟨ORect_mono ha.le hb.le hc₂.le le_rfl hz2, hzi⟩, hzj⟩, mul_assoc]

/-- Every holomorphic vector bundle over `ℂ` is holomorphically trivial on `ORect (-R) R (-R) R`. -/
theorem triv_on_square {ι : Type*} {r : ℕ} (B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r)
    {R : ℝ} (hR : 0 < R) :
    ∃ T : ι → ℂ → Mat r, IsTrivOn B (ORect (-R) R (-R) R) T := by
  let K : Set ℂ := CRect (-(R + 1)) (R + 1) (-(R + 1)) (R + 1)
  have hcover : K ⊆ ⋃ i, B.chart i := fun z _ => by
    obtain ⟨i, hi⟩ := B.covers z
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨ρ, hρ_pos, hρ⟩ := lebesgue_number_lemma_of_metric (isCompact_CRect _ _ _ _)
    B.isOpen_chart hcover
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * (R + 1) / ρ)
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := Nat.eq_zero_of_not_pos h0
    subst this; simp at hN; linarith [div_pos (show (0 : ℝ) < 8 * (R + 1) by linarith) hρ_pos]
  let h : ℝ := 2 * (R + 1) / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : 4 * h < ρ := by
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h1 := (div_lt_iff₀ hρ_pos).mp hN
    simp only [h]
    rw [show 4 * (2 * (R + 1) / (N : ℝ)) = 8 * (R + 1) / (N : ℝ) by ring]
    exact (div_lt_iff₀ hN_posR).mpr (by linarith)
  let x : ℕ → ℝ := fun k => -(R + 1) + (k : ℝ) * h
  have hx0 : x 0 = -(R + 1) := by simp [x]
  have hxN : x N = R + 1 := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    simp only [x, h]
    rw [mul_div_cancel₀ _ hN_ne]; ring
  have hx_step : ∀ k, x (k + 1) = x k + h := fun k => by
    simp only [x, Nat.cast_add, Nat.cast_one]; ring
  -- Each grid cell `(j, k)` has a trivialization on its `h/4`-padded open square
  have hcell : ∀ j k, j < N → k < N →
      ∃ T : ι → ℂ → Mat r,
        IsTrivOn B (ORect (x j - h / 4) (x (j + 1) + h / 4) (x k - h / 4) (x (k + 1) + h / 4)) T := by
    intro j k hj hk
    let zc : ℂ := ((x j + x (j + 1)) / 2 : ℝ) + ((x k + x (k + 1)) / 2 : ℝ) * I
    have hxj_ge : -(R + 1) ≤ x j := by simp only [x]; linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le]
    have hxj1_le : x (j + 1) ≤ R + 1 := by
      have : (j + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
      calc x (j + 1) = -(R + 1) + (j + 1 : ℝ) * h := by simp [x]
        _ ≤ -(R + 1) + (N : ℝ) * h := add_le_add le_rfl (mul_le_mul_of_nonneg_right this hh_pos.le)
        _ = x N := rfl
        _ = R + 1 := hxN
    have hxk_ge : -(R + 1) ≤ x k := by simp only [x]; linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]
    have hxk1_le : x (k + 1) ≤ R + 1 := by
      have : (k + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      calc x (k + 1) = -(R + 1) + (k + 1 : ℝ) * h := by simp [x]
        _ ≤ -(R + 1) + (N : ℝ) * h := add_le_add le_rfl (mul_le_mul_of_nonneg_right this hh_pos.le)
        _ = x N := rfl
        _ = R + 1 := hxN
    have hzc_K : zc ∈ K := ⟨by simp [zc]; linarith [hx_step j], by simp [zc]; linarith [hx_step j],
      by simp [zc]; linarith [hx_step k], by simp [zc]; linarith [hx_step k]⟩
    obtain ⟨i₀, hi₀⟩ := hρ zc hzc_K
    refine ⟨fun i z => B.transition i i₀ z, triv_of_subset_chart B (fun z hz => hi₀ ?_)⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hre : |(z - zc).re| < 3 * h / 4 := by
      rw [abs_lt]; simp only [sub_re, zc, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]
      constructor <;> linarith [hz.1, hz.2.1, hx_step j]
    have him : |(z - zc).im| < 3 * h / 4 := by
      rw [abs_lt]; simp only [sub_im, zc, add_im, ofReal_im, mul_im, I_re, ofReal_re, I_im]
      constructor <;> linarith [hz.2.2.1, hz.2.2.2, hx_step k]
    calc ‖z - zc‖ ≤ |(z - zc).re| + |(z - zc).im| := Complex.norm_le_abs_re_add_abs_im _
      _ < 3 * h / 4 + 3 * h / 4 := add_lt_add hre him
      _ < ρ := by linarith
  -- Horizontal gluing: build a trivialization on each row `k < N`
  let εy : ℝ := h / (8 * (N : ℝ))
  have hεy_pos : 0 < εy := by positivity
  have hεy_N : (N : ℝ) * εy = h / 8 := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    simp only [εy]; field_simp [hN_ne]
  have hrow : ∀ k < N, ∃ T : ι → ℂ → Mat r,
      IsTrivOn B (ORect (-(R + 1)) (R + 1) (x k - h / 8) (x (k + 1) + h / 8)) T := by
    intro k hk
    have hind : ∀ m, 1 ≤ m → m ≤ N → ∃ T : ι → ℂ → Mat r,
        IsTrivOn B (ORect (x 0 - h / 4) (x m + h / 4)
          (x k - h / 4 + ((m - 1 : ℕ) : ℝ) * εy)
          (x (k + 1) + h / 4 - ((m - 1 : ℕ) : ℝ) * εy)) T := by
      intro m hm1 hmN
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          simpa using hcell 0 k hN_pos hk
        · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hm_lt : m < N := Nat.lt_of_succ_le hmN
          obtain ⟨T₁, hT₁⟩ := ih hm_pos hm_lt.le
          obtain ⟨T₂, hT₂⟩ := hcell m k hm_lt hk
          have hT₂' : IsTrivOn B (ORect (x m - h / 4) (x (m + 1) + h / 4)
              (x k - h / 4 + ((m - 1 : ℕ) : ℝ) * εy)
              (x (k + 1) + h / 4 - ((m - 1 : ℕ) : ℝ) * εy)) T₂ :=
            hT₂.mono (ORect_mono le_rfl le_rfl
              (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m - 1)) hεy_pos.le])
              (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m - 1)) hεy_pos.le]))
          have hxm_gt : x 0 < x m := by
            simp only [x, Nat.cast_zero, zero_mul, add_zero]
            linarith [mul_pos (Nat.cast_pos.mpr hm_pos) hh_pos]
          have hm_le_R : ((m : ℕ) : ℝ) * εy ≤ h / 8 := by
            have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm_lt.le
            calc (m : ℝ) * εy ≤ (N : ℝ) * εy := mul_le_mul_of_nonneg_right this hεy_pos.le
              _ = h / 8 := hεy_N
          have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
            rw [Nat.cast_sub hm_pos]; simp
          have hnext_c : x k - h / 4 + ((m - 1 : ℕ) : ℝ) * εy < x k - h / 4 + (m : ℝ) * εy := by
            nlinarith
          have hnext_d : x (k + 1) + h / 4 - (m : ℝ) * εy <
              x (k + 1) + h / 4 - ((m - 1 : ℕ) : ℝ) * εy := by
            nlinarith
          obtain ⟨T, hT⟩ := glue_horiz
            (a₁ := x 0 - h / 4) (a₂ := x m - h / 4) (a₂' := x m - h / 8)
            (b₁' := x m + h / 8) (b₁ := x m + h / 4) (b₂ := x (m + 1) + h / 4)
            (c := x k - h / 4 + ((m - 1 : ℕ) : ℝ) * εy)
            (c' := x k - h / 4 + (m : ℝ) * εy)
            (d' := x (k + 1) + h / 4 - (m : ℝ) * εy)
            (d := x (k + 1) + h / 4 - ((m - 1 : ℕ) : ℝ) * εy)
            (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hx_step m])
            hnext_c (by linarith [hx_step k]) hnext_d hT₁ hT₂'
          exact ⟨T, by simpa using hT⟩
    obtain ⟨T, hT⟩ := hind N hN_pos le_rfl
    refine ⟨T, hT.mono (ORect_mono ?_ ?_ ?_ ?_)⟩
    · linarith [hx0]
    · linarith [hxN]
    · have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
      have : ((N - 1 : ℕ) : ℝ) * εy ≤ h / 8 := by
        calc ((N - 1 : ℕ) : ℝ) * εy ≤ (N : ℝ) * εy := mul_le_mul_of_nonneg_right this hεy_pos.le
          _ = h / 8 := hεy_N
      linarith
    · have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
      have : ((N - 1 : ℕ) : ℝ) * εy ≤ h / 8 := by
        calc ((N - 1 : ℕ) : ℝ) * εy ≤ (N : ℝ) * εy := mul_le_mul_of_nonneg_right this hεy_pos.le
          _ = h / 8 := hεy_N
      linarith
  -- Vertical gluing across the `N` rows
  let εx : ℝ := 1 / (2 * (N : ℝ))
  have hεx_pos : 0 < εx := by positivity
  have hεx_N : (N : ℝ) * εx = 1 / 2 := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    simp only [εx]; field_simp [hN_ne]
  have hcol : ∀ m, 1 ≤ m → m ≤ N → ∃ T : ι → ℂ → Mat r,
      IsTrivOn B (ORect (-(R + 1) + ((m - 1 : ℕ) : ℝ) * εx)
        ((R + 1) - ((m - 1 : ℕ) : ℝ) * εx) (x 0 - h / 8) (x m + h / 8)) T := by
    intro m hm1 hmN
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simpa [hx0] using hrow 0 hN_pos
      · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hm_lt : m < N := Nat.lt_of_succ_le hmN
        obtain ⟨T₁, hT₁⟩ := ih hm_pos hm_lt.le
        obtain ⟨T₂, hT₂⟩ := hrow m hm_lt
        have hT₂' : IsTrivOn B (ORect (-(R + 1) + ((m - 1 : ℕ) : ℝ) * εx)
            ((R + 1) - ((m - 1 : ℕ) : ℝ) * εx) (x m - h / 8) (x (m + 1) + h / 8)) T₂ :=
          hT₂.mono (ORect_mono
            (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m - 1)) hεx_pos.le])
            (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m - 1)) hεx_pos.le])
            le_rfl le_rfl)
        have hxm_gt : x 0 < x m := by
          simp only [x, Nat.cast_zero, zero_mul, add_zero]
          linarith [mul_pos (Nat.cast_pos.mpr hm_pos) hh_pos]
        have hm_le_R : ((m : ℕ) : ℝ) * εx ≤ 1 / 2 := by
          have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm_lt.le
          calc (m : ℝ) * εx ≤ (N : ℝ) * εx := mul_le_mul_of_nonneg_right this hεx_pos.le
            _ = 1 / 2 := hεx_N
        have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          rw [Nat.cast_sub hm_pos]; simp
        have hnext_a : -(R + 1) + ((m - 1 : ℕ) : ℝ) * εx < -(R + 1) + (m : ℝ) * εx := by nlinarith
        have hnext_b : (R + 1) - (m : ℝ) * εx < (R + 1) - ((m - 1 : ℕ) : ℝ) * εx := by nlinarith
        obtain ⟨T, hT⟩ := glue_vert
          (a := -(R + 1) + ((m - 1 : ℕ) : ℝ) * εx) (a' := -(R + 1) + (m : ℝ) * εx)
          (b' := (R + 1) - (m : ℝ) * εx) (b := (R + 1) - ((m - 1 : ℕ) : ℝ) * εx)
          (c₁ := x 0 - h / 8) (c₂ := x m - h / 8) (c₂' := x m - h / 16)
          (d₁' := x m + h / 16) (d₁ := x m + h / 8) (d₂ := x (m + 1) + h / 8)
          hnext_a (by linarith) hnext_b
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hx_step m])
          hT₁ hT₂'
        exact ⟨T, by simpa using hT⟩
  obtain ⟨T, hT⟩ := hcol N hN_pos le_rfl
  refine ⟨T, hT.mono (ORect_mono ?_ ?_ ?_ ?_)⟩
  · have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    have : ((N - 1 : ℕ) : ℝ) * εx ≤ 1 / 2 := by
      calc ((N - 1 : ℕ) : ℝ) * εx ≤ (N : ℝ) * εx := mul_le_mul_of_nonneg_right this hεx_pos.le
        _ = 1 / 2 := hεx_N
    linarith
  · have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    have : ((N - 1 : ℕ) : ℝ) * εx ≤ 1 / 2 := by
      calc ((N - 1 : ℕ) : ℝ) * εx ≤ (N : ℝ) * εx := mul_le_mul_of_nonneg_right this hεx_pos.le
        _ = 1 / 2 := hεx_N
    linarith
  · linarith [hx0]
  · linarith [hxN]

/-- Exhaustion from squares `ORect (-(n+2)) (n+2)` to a global holomorphic trivialization on `ℂ`. -/
theorem global_triv {ι : Type*} {r : ℕ} (B : OMA.S_mo_374847.HolomorphicBundleAtlas ι r) :
    ∃ F : ι → ℂ → Mat r, IsTrivOn B univ F := by
  let sqO : ℕ → Set ℂ := fun n => ORect (-((n : ℝ) + 2)) ((n : ℝ) + 2) (-((n : ℝ) + 2)) ((n : ℝ) + 2)
  let sqO1 : ℕ → Set ℂ := fun n => ORect (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  let sqC1 : ℕ → Set ℂ := fun n => CRect (-((n : ℝ) + 1)) ((n : ℝ) + 1) (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  choose T0 hT0 using fun n : ℕ => triv_on_square B (R := (n : ℝ) + 2) (by positivity)
  -- Step function: given a trivialization `U` on `sqO n`, adjust `T0 (n+1)` so `D = U_{n+1}⁻¹ U_n` is close to 1
  have hstep : ∀ (n : ℕ) (U : ι → ℂ → Mat r), IsTrivOn B (sqO n) U →
      ∃ (U' : ι → ℂ → Mat r) (D : ℂ → Mat r),
        IsTrivOn B (sqO (n + 1)) U' ∧
        AnalyticOnNhd ℂ D (sqO n) ∧
        (∀ z ∈ sqO n, IsUnit (D z)) ∧
        (∀ i, ∀ z ∈ sqO n ∩ B.chart i, U i z = U' i z * D z) ∧
        (∀ z ∈ sqC1 n, ‖D z - 1‖ ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ n) := by
    intro n U hU
    have hsub : sqO n ⊆ sqO (n + 1) :=
      ORect_mono (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨G, hG_an, hG_u, hG_eq⟩ := triv_ratio (isOpen_ORect _ _ _ _)
      ((hT0 (n + 1)).mono hsub) hU
    obtain ⟨E, hE_diff, hE_u, hE_err⟩ := runge_invertible_rect
      (a := -((n : ℝ) + 2)) (a' := -((n : ℝ) + 1)) (b' := (n : ℝ) + 1) (b := (n : ℝ) + 2)
      (c := -((n : ℝ) + 2)) (c' := -((n : ℝ) + 1)) (d' := (n : ℝ) + 1) (d := (n : ℝ) + 2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hG_an hG_u (ε := (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ n) (by positivity)
    have hE_an : AnalyticOnNhd ℂ E univ := hE_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hEinv_an : AnalyticOnNhd ℂ (fun z => Ring.inverse (E z)) univ :=
      analyticOnNhd_inverse.comp hE_an (fun z _ => hE_u z)
    let U' : ι → ℂ → Mat r := fun i z => T0 (n + 1) i z * E z
    let D : ℂ → Mat r := fun z => Ring.inverse (E z) * G z
    refine ⟨U', D, ?_, (hEinv_an.mono (subset_univ _)).mul hG_an,
      fun z hz => (hE_u z).ringInverse.mul (hG_u z hz), fun i z ⟨hz, hzi⟩ => ?_,
      fun z hz => (hE_err z hz).le⟩
    · refine ⟨fun i => ((hT0 (n + 1)).1 i).mul (hE_an.mono (subset_univ _)),
        fun i z hz => ((hT0 (n + 1)).2.1 i z hz).mul (hE_u z),
        fun i j z hz => by simp only [U']; rw [(hT0 (n + 1)).2.2 i j z hz, mul_assoc]⟩
    · have hGz := hG_eq i z ⟨hz, hzi⟩
      have huT : IsUnit (T0 (n + 1) i z) := (hT0 (n + 1)).2.1 i z ⟨hsub hz, hzi⟩
      calc U i z = (T0 (n + 1) i z * Ring.inverse (T0 (n + 1) i z)) * U i z := by
              rw [Ring.mul_inverse_cancel _ huT, one_mul]
        _ = T0 (n + 1) i z * G z := by simp only [hGz, mul_assoc]
        _ = T0 (n + 1) i z * ((E z * Ring.inverse (E z)) * G z) := by
              rw [Ring.mul_inverse_cancel _ (hE_u z), one_mul]
        _ = U' i z * D z := by simp only [U', D, mul_assoc]
  -- Build the sequence `U n` together with `IsTrivOn B (sqO n) (U n)` by recursion
  let seq : (n : ℕ) → { U : ι → ℂ → Mat r // IsTrivOn B (sqO n) U } :=
    Nat.rec ⟨T0 0, hT0 0⟩ fun n p =>
      ⟨(hstep n p.1 p.2).choose, (hstep n p.1 p.2).choose_spec.choose_spec.1⟩
  let U : ℕ → ι → ℂ → Mat r := fun n => (seq n).1
  have hU_triv : ∀ n, IsTrivOn B (sqO n) (U n) := fun n => (seq n).2
  let D : ℕ → ℂ → Mat r := fun n => (hstep n (seq n).1 (seq n).2).choose_spec.choose
  have hD_spec : ∀ n,
      AnalyticOnNhd ℂ (D n) (sqO n) ∧
      (∀ z ∈ sqO n, IsUnit (D n z)) ∧
      (∀ i, ∀ z ∈ sqO n ∩ B.chart i, U n i z = U (n + 1) i z * D n z) ∧
      (∀ z ∈ sqC1 n, ‖D n z - 1‖ ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ n) := fun n => by
    have h := (hstep n (seq n).1 (seq n).2).choose_spec.choose_spec
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  -- For each `N`, form the convergent infinite product `L N = lim_{k→∞} D (N+k-1) * ... * D N`
  let H : ℕ → ℕ → ℂ → Mat r := fun N =>
    Nat.rec (fun _ => 1) (fun k Hk z => D (N + k) z * Hk z)
  have hH0 : ∀ N z, H N 0 z = 1 := fun _ _ => rfl
  have hH_succ : ∀ N k z, H N (k + 1) z = D (N + k) z * H N k z := fun _ _ _ => rfl
  have hsq_sub : ∀ {m n : ℕ}, m ≤ n → sqO1 m ⊆ sqC1 n := by
    intro m n hmn
    have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact (ORect_subset_CRect _ _ _ _).trans
      (CRect_mono (by linarith) (by linarith) (by linarith) (by linarith))
  have hsq_subO : ∀ {m n : ℕ}, m ≤ n → sqO1 m ⊆ sqO n := by
    intro m n hmn
    have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ORect_mono (by linarith) (by linarith) (by linarith) (by linarith)
  have hD_bound : ∀ N k, ∀ z ∈ sqO1 N, ‖D (N + k) z - 1‖ ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro N k z hz
    have h1 := (hD_spec (N + k)).2.2.2 z (hsq_sub (Nat.le_add_right N k) hz)
    have hpow : (1 / 4 : ℝ) ^ (N + k) ≤ (1 / 4 : ℝ) ^ k := by
      rw [pow_add]
      calc (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ k ≤ 1 * (1 / 4 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
        _ = (1 / 4 : ℝ) ^ k := one_mul _
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hH_diff : ∀ N k, DifferentiableOn ℂ (H N k) (sqO1 N) := by
    intro N k
    induction k with
    | zero => exact differentiableOn_const 1
    | succ k ih =>
      exact (((hD_spec (N + k)).1.mono (hsq_subO (Nat.le_add_right N k))).differentiableOn).mul ih
  have hH_bound : ∀ N k, ∀ z ∈ sqO1 N,
      ‖H N k z - 1‖ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) ∧ ‖H N k z‖ ≤ 2 := by
    intro N k z hz
    induction k with
    | zero =>
      rw [hH0]
      simp only [sub_self, norm_zero, pow_zero, mul_zero, le_refl, true_and]
      linarith [norm_one_mat_le r]
    | succ k ih =>
      rcases ih with ⟨ih1, ih2⟩
      have hsub : H N (k + 1) z - 1 = (H N k z - 1) + (D (N + k) z - 1) * H N k z := by
        rw [hH_succ, sub_mul, one_mul]; abel
      have h1' : ‖H N (k + 1) z - 1‖ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
        rw [hsub]
        have hm : ‖(D (N + k) z - 1) * H N k z‖ ≤ (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by
          calc ‖(D (N + k) z - 1) * H N k z‖ ≤ ‖D (N + k) z - 1‖ * ‖H N k z‖ := norm_mul_le _ _
            _ ≤ ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k) * 2 :=
                mul_le_mul (hD_bound N k z hz) ih2 (norm_nonneg _) (by positivity)
            _ = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
        calc ‖(H N k z - 1) + (D (N + k) z - 1) * H N k z‖
            ≤ ‖H N k z - 1‖ + ‖(D (N + k) z - 1) * H N k z‖ := norm_add_le _ _
          _ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) + (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k :=
              add_le_add ih1 hm
          _ = (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      refine ⟨h1', ?_⟩
      have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
      calc ‖H N (k + 1) z‖ = ‖(H N (k + 1) z - 1) + 1‖ := by abel_nf
        _ ≤ ‖H N (k + 1) z - 1‖ + ‖(1 : Mat r)‖ := norm_add_le _ _
        _ ≤ (1 / 24 : ℝ) * (1 - (1 / 4 : ℝ) ^ (k + 1)) + 1 := add_le_add h1' (norm_one_mat_le r)
        _ ≤ 2 := by nlinarith
  have hL_ex : ∀ N, ∃ L : ℂ → Mat r, TendstoUniformlyOn (H N) L atTop (sqO1 N) := fun N =>
    tendstoUniformlyOn_of_geom_diff (C := 1 / 32) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
      fun k z hz => by
        have hsub : H N (k + 1) z - H N k z = (D (N + k) z - 1) * H N k z := by
          rw [hH_succ, sub_mul, one_mul]
        rw [hsub]
        calc ‖(D (N + k) z - 1) * H N k z‖ ≤ ‖D (N + k) z - 1‖ * ‖H N k z‖ := norm_mul_le _ _
          _ ≤ ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ k) * 2 :=
              mul_le_mul (hD_bound N k z hz) (hH_bound N k z hz).2 (norm_nonneg _) (by positivity)
          _ = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
  choose L hL using hL_ex
  have hL_an : ∀ N, AnalyticOnNhd ℂ (L N) (sqO1 N) := fun N =>
    ((hL N).tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall (hH_diff N))
      (isOpen_ORect _ _ _ _)).analyticOnNhd (isOpen_ORect _ _ _ _)
  have hL_u : ∀ N, ∀ z ∈ sqO1 N, IsUnit (L N z) := by
    intro N z hz
    apply isUnit_of_norm_sub_one_lt_one
    have hlim : Tendsto (fun k => ‖H N k z - 1‖) atTop (𝓝 ‖L N z - 1‖) :=
      (((hL N).tendsto_at hz).sub tendsto_const_nhds).norm
    have hle : ‖L N z - 1‖ ≤ 1 / 24 := by
      refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      linarith [(hH_bound N k z hz).1]
    linarith
  have hH_shift : ∀ N k z, H N (k + 1) z = H (N + 1) k z * D N z := by
    intro N k z
    induction k with
    | zero => simp [hH_succ, hH0]
    | succ k ih =>
      rw [hH_succ, ih, hH_succ, mul_assoc]
      congr 2; omega
  have hL_shift : ∀ N, ∀ z ∈ sqO1 N, L N z = L (N + 1) z * D N z := by
    intro N z hz
    have hz1 : z ∈ sqO1 (N + 1) :=
      ORect_mono (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) hz
    have hlim1 : Tendsto (fun k => H N (k + 1) z) atTop (𝓝 (L N z)) :=
      ((hL N).tendsto_at hz).comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun k => H (N + 1) k z * D N z) atTop (𝓝 (L (N + 1) z * D N z)) :=
      ((hL (N + 1)).tendsto_at hz1).mul tendsto_const_nhds
    have hfun : (fun k => H N (k + 1) z) = (fun k => H (N + 1) k z * D N z) :=
      funext fun k => hH_shift N k z
    rw [hfun] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  -- Compatibility: `U N i z * Ring.inverse (L N z)` is independent of `N`
  have hcompat_step : ∀ N i, ∀ z ∈ sqO1 N ∩ B.chart i,
      U N i z * Ring.inverse (L N z) = U (N + 1) i z * Ring.inverse (L (N + 1) z) := by
    intro N i z ⟨hz, hzi⟩
    have hz1 : z ∈ sqO1 (N + 1) :=
      ORect_mono (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) hz
    have hzO : z ∈ sqO N := hsq_subO le_rfl hz
    have hUeq := (hD_spec N).2.2.1 i z ⟨hzO, hzi⟩
    have hLeq := hL_shift N z hz
    have huL1 : IsUnit (L (N + 1) z) := hL_u (N + 1) z hz1
    have huD : IsUnit (D N z) := (hD_spec N).2.1 z hzO
    have hinv_prod : Ring.inverse (L (N + 1) z * D N z) =
        Ring.inverse (D N z) * Ring.inverse (L (N + 1) z) := by
      rcases huL1 with ⟨u1, hu1⟩
      rcases huD with ⟨u2, hu2⟩
      rw [← hu1, ← hu2]
      change Ring.inverse ((u1 * u2 : (Mat r)ˣ) : Mat r) = _
      rw [Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
    rw [hUeq, hLeq, hinv_prod]
    calc U (N + 1) i z * D N z * (Ring.inverse (D N z) * Ring.inverse (L (N + 1) z))
        = U (N + 1) i z * (D N z * Ring.inverse (D N z)) * Ring.inverse (L (N + 1) z) := by
          simp only [mul_assoc]
      _ = U (N + 1) i z * Ring.inverse (L (N + 1) z) := by
          rw [Ring.mul_inverse_cancel _ huD, mul_one]
  have hcompat : ∀ M N i, M ≤ N → ∀ z ∈ sqO1 M ∩ B.chart i,
      U M i z * Ring.inverse (L M z) = U N i z * Ring.inverse (L N z) := by
    intro M N i hMN z ⟨hz, hzi⟩
    induction N, hMN using Nat.le_induction with
    | base => rfl
    | succ N hMN ih =>
      have hzN : z ∈ sqO1 N :=
        ORect_mono (by have : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN; linarith)
          (by have : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN; linarith)
          (by have : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN; linarith)
          (by have : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN; linarith) hz
      exact ih.trans (hcompat_step N i z ⟨hzN, hzi⟩)
  let idx : ℂ → ℕ := fun z => Nat.ceil (max |z.re| |z.im|)
  have hmem_idx : ∀ z : ℂ, z ∈ sqO1 (idx z) := fun z => by
    have hle : max |z.re| |z.im| ≤ (idx z : ℝ) := Nat.le_ceil _
    have hre : |z.re| ≤ (idx z : ℝ) := (le_max_left _ _).trans hle
    have him : |z.im| ≤ (idx z : ℝ) := (le_max_right _ _).trans hle
    rw [abs_le] at hre him
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let F : ι → ℂ → Mat r := fun i z => U (idx z) i z * Ring.inverse (L (idx z) z)
  have hF_eq : ∀ N i, ∀ z ∈ sqO1 N ∩ B.chart i, F i z = U N i z * Ring.inverse (L N z) := by
    intro N i z ⟨hz, hzi⟩
    rcases le_total (idx z) N with hle | hle
    · exact hcompat (idx z) N i hle z ⟨hmem_idx z, hzi⟩
    · exact (hcompat N (idx z) i hle z ⟨hz, hzi⟩).symm
  refine ⟨F, fun i z ⟨_, hzi⟩ => ?_, fun i z ⟨_, hzi⟩ => ?_, fun i j z ⟨⟨_, hzi⟩, hzj⟩ => ?_⟩
  · let N := idx z
    have hopen : IsOpen (sqO1 N ∩ B.chart i) := (isOpen_ORect _ _ _ _).inter (B.isOpen_chart i)
    have hzN : z ∈ sqO1 N ∩ B.chart i := ⟨hmem_idx z, hzi⟩
    have han : AnalyticOnNhd ℂ (fun w => U N i w * Ring.inverse (L N w)) (sqO1 N ∩ B.chart i) :=
      (((hU_triv N).1 i).mono (inter_subset_inter_left _ (hsq_subO le_rfl))).mul
        ((analyticOnNhd_inverse.comp (hL_an N) (hL_u N)).mono inter_subset_left)
    exact (han z hzN).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨sqO1 N ∩ B.chart i, hopen.mem_nhds hzN, fun w hw => (hF_eq N i w hw).symm⟩)
  · exact ((hU_triv (idx z)).2.1 i z ⟨hsq_subO le_rfl (hmem_idx z), hzi⟩).mul
      (hL_u (idx z) z (hmem_idx z)).ringInverse
  · simp only [F]
    rw [(hU_triv (idx z)).2.2 i j z ⟨⟨hsq_subO le_rfl (hmem_idx z), hzi⟩, hzj⟩, mul_assoc]

end OMA.P_mo_374847

theorem OMA.solution : type_of% @OMA.S_mo_374847.main := by
  intro ι r hr B
  obtain ⟨F, hF_an, hF_u, hF_coc⟩ := OMA.P_mo_374847.global_triv B
  let v₀ : Fin r → ℂ := fun _ => 1
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hr⟩
    simp [v₀] at this
  let s : ι → ℂ → (Fin r → ℂ) := fun i z => F i z v₀
  refine ⟨s, fun i => ?_, fun i j z hi hj => ?_, ?_⟩
  · have han_i : AnalyticOnNhd ℂ (F i) (B.chart i) := by
      simpa [Set.univ_inter] using hF_an i
    have heval : AnalyticOnNhd ℂ (fun A : OMA.P_mo_374847.Mat r => A v₀) Set.univ :=
      (ContinuousLinearMap.apply ℂ (Fin r → ℂ) v₀).analyticOnNhd Set.univ
    have hs_an : AnalyticOnNhd ℂ (s i) (B.chart i) :=
      heval.comp han_i (fun _ _ => Set.mem_univ _)
    exact hs_an.meromorphicOn
  · have hcoc := hF_coc i j z ⟨⟨Set.mem_univ z, hi⟩, hj⟩
    simp only [s, hcoc, ContinuousLinearMap.mul_apply]
  · obtain ⟨i₀, hi₀⟩ := B.covers 0
    refine ⟨i₀, 0, hi₀, fun hev => ?_⟩
    have han_i : AnalyticOnNhd ℂ (F i₀) (B.chart i₀) := by
      simpa [Set.univ_inter] using hF_an i₀
    have heval : AnalyticOnNhd ℂ (fun A : OMA.P_mo_374847.Mat r => A v₀) Set.univ :=
      (ContinuousLinearMap.apply ℂ (Fin r → ℂ) v₀).analyticOnNhd Set.univ
    have hs_cont : ContinuousAt (s i₀) 0 :=
      (heval.comp han_i (fun _ _ => Set.mem_univ _) 0 hi₀).continuousAt
    have hs0_ne : s i₀ 0 ≠ 0 := by
      intro h0
      have hu := hF_u i₀ 0 ⟨Set.mem_univ 0, hi₀⟩
      have h1 : Ring.inverse (F i₀ 0) (F i₀ 0 v₀) = v₀ := by
        have hm := Ring.inverse_mul_cancel _ hu
        simpa [ContinuousLinearMap.mul_apply] using congrArg (fun A => A v₀) hm
      rw [show F i₀ 0 v₀ = 0 from h0, map_zero] at h1
      exact hv₀_ne h1.symm
    have hne_ev : ∀ᶠ w in 𝓝 (0 : ℂ), s i₀ w ≠ 0 :=
      hs_cont.eventually_ne hs0_ne
    have hboth : ∀ᶠ w in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [hev, nhdsWithin_le_nhds hne_ev] with w h1 h2
      exact h2 h1
    exact (Filter.eventually_false_iff_eq_bot.mp hboth |> (𝓝[≠] (0 : ℂ)).neBot_iff.mp inferInstance)

