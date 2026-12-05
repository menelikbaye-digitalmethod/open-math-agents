import OMAStatements.S_mo_187168
import Mathlib

open MeasureTheory

noncomputable section

namespace OMA

abbrev μ : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

def Bset : Set (ℝ → ℂ) :=
  {f | AEStronglyMeasurable f μ ∧ ∀ n : ℕ, Integrable (fun ω => ‖f ω‖ ^ n) μ}

lemma pow_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have hm : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (by positivity) hm n
    _ = 2 ^ n * (max a b) ^ n := by rw [mul_pow]
    _ ≤ 2 ^ n * (a ^ n + b ^ n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total a b with h | h
      · rw [max_eq_right h]; have := pow_nonneg ha n; linarith
      · rw [max_eq_left h]; have := pow_nonneg hb n; linarith

lemma Bset_mul {f g : ℝ → ℂ} (hf : f ∈ Bset) (hg : g ∈ Bset) : f * g ∈ Bset := by
  refine ⟨hf.1.mul hg.1, fun n => ?_⟩
  refine Integrable.mono' ((hf.2 (2 * n)).add (hg.2 (2 * n))) ((hf.1.mul hg.1).norm.pow n) ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  have ha := norm_nonneg (f ω)
  have hb := norm_nonneg (g ω)
  have h1 := pow_nonneg ha n
  have h2 := pow_nonneg hb n
  show ‖‖(f * g) ω‖ ^ n‖ ≤ ‖f ω‖ ^ (2 * n) + ‖g ω‖ ^ (2 * n)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.mul_apply, norm_mul, mul_pow,
    pow_mul', pow_mul']
  nlinarith [sq_nonneg (‖f ω‖ ^ n - ‖g ω‖ ^ n)]

lemma Bset_add {f g : ℝ → ℂ} (hf : f ∈ Bset) (hg : g ∈ Bset) : f + g ∈ Bset := by
  refine ⟨hf.1.add hg.1, fun n => ?_⟩
  refine Integrable.mono' (((hf.2 n).add (hg.2 n)).const_mul (2 ^ n))
    ((hf.1.add hg.1).norm.pow n) ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  simp only [Pi.add_apply, norm_pow, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  calc ‖f ω + g ω‖ ^ n ≤ (‖f ω‖ + ‖g ω‖) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) n
    _ ≤ 2 ^ n * (‖f ω‖ ^ n + ‖g ω‖ ^ n) := pow_add_le _ _ (norm_nonneg _) (norm_nonneg _) n

lemma Bset_const (c : ℂ) : (fun _ : ℝ => c) ∈ Bset :=
  ⟨aestronglyMeasurable_const, fun n => integrable_const _⟩

lemma Bset_star {f : ℝ → ℂ} (hf : f ∈ Bset) : star f ∈ Bset := by
  refine ⟨hf.1.star, fun n => ?_⟩
  refine (hf.2 n).congr (Filter.Eventually.of_forall (fun ω => ?_))
  simp [Pi.star_apply]

def B : StarSubalgebra ℂ (ℝ → ℂ) where
  carrier := Bset
  mul_mem' := Bset_mul
  one_mem' := Bset_const 1
  add_mem' := Bset_add
  zero_mem' := Bset_const 0
  algebraMap_mem' c := Bset_const c
  star_mem' := Bset_star

def I : Ideal B where
  carrier := {f | (f : ℝ → ℂ) =ᵐ[μ] 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    filter_upwards [ha, hb] with ω h1 h2
    simp [h1, h2]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Filter.Eventually.of_forall (fun ω => by simp)
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    filter_upwards [hx] with ω h1
    simp [h1]

abbrev A := B ⧸ I

lemma hIstar : I ≤ I.comap (starRingEnd B) := by
  intro x hx
  simp only [Ideal.mem_comap]
  change ((starRingEnd B x : B) : ℝ → ℂ) =ᵐ[μ] 0
  have hx' : (x : ℝ → ℂ) =ᵐ[μ] 0 := hx
  filter_upwards [hx'] with ω h1
  simp [starRingEnd_apply, h1]

instance : Star A := ⟨Ideal.quotientMap I (starRingEnd B) hIstar⟩

lemma star_mk (b : B) : star (Ideal.Quotient.mk I b) = Ideal.Quotient.mk I (star b) := by
  change Ideal.quotientMap I (starRingEnd B) hIstar (Ideal.Quotient.mk I b) = _
  rw [Ideal.quotientMap_mk]; rfl

instance : StarRing A where
  star_involutive a := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [star_mk, star_mk, star_star]
  star_mul a c := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, star_mk, star_mk, star_mk, star_mul, map_mul]
  star_add a c := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_add, star_mk, star_mk, star_mk, star_add, map_add]

instance : StarModule ℂ A where
  star_smul r a := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, star_mk, star_mk,
      star_smul, ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_smul]


lemma intB (b : B) : Integrable (b : ℝ → ℂ) μ := by
  have h := b.2
  have h1 := h.2 1
  simp only [pow_one] at h1
  exact (integrable_norm_iff h.1).mp h1

def τ (a : A) : ℂ :=
  Quotient.liftOn' a (fun b : B => ∫ ω, (b : ℝ → ℂ) ω ∂μ) (by
    intro x y hxy
    have h : x - y ∈ I := (Submodule.quotientRel_def I).mp hxy
    have h' : ((x - y : B) : ℝ → ℂ) =ᵐ[μ] 0 := h
    apply integral_congr_ae
    filter_upwards [h'] with ω h1
    have h2 : (x : ℝ → ℂ) ω - (y : ℝ → ℂ) ω = 0 := h1
    exact sub_eq_zero.mp h2)

lemma τ_mk (b : B) : τ (Ideal.Quotient.mk I b) = ∫ ω, (b : ℝ → ℂ) ω ∂μ := rfl

lemma τ_add (a c : A) : τ (a + c) = τ a + τ c := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_add, τ_mk, τ_mk, τ_mk]
  exact integral_add (intB b) (intB d)

lemma τ_smul (r : ℂ) (a : A) : τ (r • a) = r * τ a := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, τ_mk, τ_mk]
  exact integral_const_mul r _

lemma inner_mk (b c : B) : τ (star (Ideal.Quotient.mk I b) * Ideal.Quotient.mk I c)
    = ∫ ω, (starRingEnd ℂ) ((b : ℝ → ℂ) ω) * (c : ℝ → ℂ) ω ∂μ := by
  rw [star_mk, ← map_mul, τ_mk]; rfl

def coreA : InnerProductSpace.Core ℂ A where
  inner x y := τ (star x * y)
  conj_inner_symm x y := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [inner_mk, inner_mk, ← integral_conj]
    congr 1; funext ω
    simp [mul_comm]
  re_inner_nonneg x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [inner_mk]
    have hint : Integrable (fun ω => (starRingEnd ℂ) ((b : ℝ → ℂ) ω) * (b : ℝ → ℂ) ω) μ :=
      intB (star b * b)
    rw [← integral_re hint]
    apply integral_nonneg
    intro ω
    simp only [RCLike.conj_mul]
    norm_cast
    positivity
  add_left x y z := by
    change τ (star (x + y) * z) = τ (star x * z) + τ (star y * z)
    rw [star_add, add_mul, τ_add]
  smul_left x y r := by
    change τ (star (r • x) * y) = (starRingEnd ℂ) r * τ (star x * y)
    rw [star_smul, smul_mul_assoc, τ_smul]; rfl
  definite x hx := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change τ (star (Ideal.Quotient.mk I b) * Ideal.Quotient.mk I b) = 0 at hx
    rw [inner_mk] at hx
    simp only [RCLike.conj_mul, ← RCLike.ofReal_pow] at hx
    rw [integral_ofReal, RCLike.ofReal_eq_zero] at hx
    have hint : Integrable (fun ω => ‖(b : ℝ → ℂ) ω‖ ^ 2) μ := b.2.2 2
    rw [integral_eq_zero_iff_of_nonneg (fun ω => by positivity) hint] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change (b : ℝ → ℂ) =ᵐ[μ] 0
    filter_upwards [hx] with ω h1
    simpa using h1

lemma one_ne_zero_A : (1 : A) ≠ 0 := by
  intro h
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem] at h
  have h' : ((1 : B) : ℝ → ℂ) =ᵐ[μ] 0 := h
  have h2 : ∀ᵐ ω ∂μ, False := by
    filter_upwards [h'] with ω h1
    simpa using h1
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h2
  have h3 : μ (Set.Icc 0 1) = 1 := by simp [μ, Measure.restrict_apply_self, Real.volume_Icc]
  rw [h2] at h3; simp at h3

lemma rpow_int (t r : ℝ) (hr : -1 < r) : Integrable (fun ω : ℝ => |ω - t| ^ r) μ := by
  have h1 : IntervalIntegrable (fun ω : ℝ => (ω - t) ^ r) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0 - t) (b := 1 - t) hr).comp_sub_right t
    simpa using this
  have h2 : IntervalIntegrable (fun ω : ℝ => (t - ω) ^ r) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := t - 0) (b := t - 1) hr).comp_sub_left t
    simpa using this
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h1 h2
  refine Integrable.mono' (h1.norm.add h2.norm) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  show ‖|ω - t| ^ r‖ ≤ ‖(ω - t) ^ r‖ + ‖(t - ω) ^ r‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases le_total t ω with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have := norm_nonneg ((t - ω) ^ r)
    have := Real.le_norm_self ((ω - t) ^ r)
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    have := norm_nonneg ((ω - t) ^ r)
    have := Real.le_norm_self ((t - ω) ^ r)
    linarith

lemma log_bound (y : ℝ) (hy : 0 ≤ y) (n : ℕ) :
    |Real.log y| ^ n ≤ 2 ^ n * n.factorial * (y ^ (1/2:ℝ) + y ^ (-1/2:ℝ)) + 1 := by
  rcases hy.eq_or_lt with h | h
  · subst h
    rw [Real.log_zero, abs_zero, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    simp only [add_zero, mul_zero, zero_add]
    exact pow_le_one₀ le_rfl zero_le_one
  · have hu : 0 ≤ |Real.log y| / 2 := by positivity
    have h1 := Real.pow_div_factorial_le_exp _ hu n
    have h2 : Real.exp (|Real.log y| / 2) ≤ y ^ (1/2:ℝ) + y ^ (-1/2:ℝ) := by
      rw [Real.rpow_def_of_pos h, Real.rpow_def_of_pos h]
      rcases abs_cases (Real.log y) with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [ha, show Real.log y / 2 = Real.log y * (1/2) by ring]
        linarith [Real.exp_pos (Real.log y * (-1/2))]
      · rw [ha, show -Real.log y / 2 = Real.log y * (-1/2) by ring]
        linarith [Real.exp_pos (Real.log y * (1/2))]
    have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h3 : (|Real.log y| / 2) ^ n ≤ n.factorial * (y ^ (1/2:ℝ) + y ^ (-1/2:ℝ)) := by
      rw [div_le_iff₀ hf] at h1; nlinarith
    have h4 : |Real.log y| ^ n = 2 ^ n * (|Real.log y| / 2) ^ n := by
      rw [div_pow]; field_simp
    rw [h4]
    have h5 : (0:ℝ) ≤ 2 ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h5]

lemma log_mem (t : ℝ) : (fun ω : ℝ => ((-Real.log |ω - t| : ℝ) : ℂ)) ∈ Bset := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), fun n => ?_⟩
  have hint : Integrable (fun ω : ℝ =>
      2 ^ n * n.factorial * (|ω - t| ^ (1/2:ℝ) + |ω - t| ^ (-1/2:ℝ)) + 1) μ :=
    (((rpow_int t _ (by norm_num)).add (rpow_int t _ (by norm_num))).const_mul _).add
      (integrable_const 1)
  refine Integrable.mono' hint (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  show ‖‖((-Real.log |ω - t| : ℝ) : ℂ)‖ ^ n‖ ≤
    2 ^ n * n.factorial * (|ω - t| ^ (1/2:ℝ) + |ω - t| ^ (-1/2:ℝ)) + 1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs,
    abs_neg]
  exact log_bound _ (abs_nonneg _) n

lemma x_mem : (fun ω : ℝ => (ω : ℂ)) ∈ Bset :=
  ⟨(by fun_prop : Continuous fun ω : ℝ => (ω : ℂ)).aestronglyMeasurable, fun n =>
    (by fun_prop : Continuous fun ω : ℝ => ‖(ω : ℂ)‖ ^ n).integrableOn_Icc⟩

lemma key_ineq (t y : ℝ) (k : ℕ) (hy : y ≠ t) :
    0 ≤ -Real.log |y - t| - k + ((k + 1) * Real.exp k ^ 2 + Real.exp k) * (y - t) ^ 2 := by
  have hpos : 0 < |y - t| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hsq : (y - t) ^ 2 = |y - t| ^ 2 := (sq_abs _).symm
  rw [hsq]
  set z := |y - t| with hz
  have hE : 0 < Real.exp k := Real.exp_pos _
  rcases le_or_gt z (Real.exp (-k)) with h | h
  · have hl : Real.log z ≤ -k := by
      rw [Real.log_le_iff_le_exp hpos]; exact h
    have : 0 ≤ ((k + 1) * Real.exp k ^ 2 + Real.exp k) * z ^ 2 := by positivity
    linarith
  · have hl : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hpos
    have hEz : 1 < Real.exp k * z := by
      have : Real.exp k * Real.exp (-k) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_pos hE hpos, sq_nonneg (Real.exp k * z - 1)]

lemma sqrt_le (x : ℝ) : Real.sqrt x ≤ 1 + |x| := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [abs_nonneg x, le_abs_self x]

theorem noChar (φ : A →⋆ₙₐ[ℂ] ℂ) (hφ : φ ≠ 0) : False := by
  have h1 : φ 1 = 1 := by
    have hidem : φ 1 * φ 1 = φ 1 := by rw [← map_mul, one_mul]
    have h0 : φ 1 * (φ 1 - 1) = 0 := by rw [mul_sub, hidem, mul_one, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exfalso; apply hφ
      ext a
      rw [← mul_one a, map_mul, h, mul_zero]; rfl
    · exact sub_eq_zero.mp h
  let xB : B := ⟨fun ω : ℝ => (ω : ℂ), x_mem⟩
  have hxstar : star xB = xB := by
    apply Subtype.ext; funext ω
    show (starRingEnd ℂ) (ω : ℂ) = (ω : ℂ)
    simp
  have hxr : (starRingEnd ℂ) (φ (Ideal.Quotient.mk I xB)) = φ (Ideal.Quotient.mk I xB) := by
    show star (φ (Ideal.Quotient.mk I xB)) = _
    rw [← map_star φ, star_mk, hxstar]
  set t := (φ (Ideal.Quotient.mk I xB)).re with ht
  have hxt : φ (Ideal.Quotient.mk I xB) = (t : ℂ) := by
    rw [ht]; exact (Complex.conj_eq_iff_re.mp hxr).symm
  let gB : B := ⟨fun ω : ℝ => ((-Real.log |ω - t| : ℝ) : ℂ), log_mem t⟩
  have main : ∀ k : ℕ, (k : ℝ) ≤ (φ (Ideal.Quotient.mk I gB)).re := by
    intro k
    set Cc : ℝ := (k + 1) * Real.exp k ^ 2 + Real.exp k with hCc
    let FB : B := gB - (k : ℂ) • 1 + (Cc : ℂ) • ((xB - (t : ℂ) • 1) * (xB - (t : ℂ) • 1))
    have hFB : ∀ ω, (FB : ℝ → ℂ) ω
        = ((-Real.log |ω - t| - k + Cc * (ω - t) ^ 2 : ℝ) : ℂ) := by
      intro ω
      show ((-Real.log |ω - t| : ℝ) : ℂ) - (k : ℂ) * 1 + (Cc : ℂ) * (((ω : ℂ) - (t : ℂ) * 1) * ((ω : ℂ) - (t : ℂ) * 1)) = _
      push_cast; ring
    have hcmem : (fun ω : ℝ => ((Real.sqrt (-Real.log |ω - t| - k + Cc * (ω - t) ^ 2) : ℝ) : ℂ)) ∈ Bset := by
      refine ⟨by fun_prop, fun n => ?_⟩
      refine Integrable.mono' (((integrable_const (1:ℝ)).add (FB.2.2 n)).const_mul (2 ^ n))
        (by fun_prop) ?_
      refine Filter.Eventually.of_forall (fun ω => ?_)
      simp only [norm_pow, Real.norm_eq_abs, Complex.norm_real]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hb : Real.sqrt (-Real.log |ω - t| - k + Cc * (ω - t) ^ 2) ≤ 1 + ‖(FB : ℝ → ℂ) ω‖ := by
        rw [hFB, Complex.norm_real, Real.norm_eq_abs]; exact sqrt_le _
      calc Real.sqrt (-Real.log |ω - t| - k + Cc * (ω - t) ^ 2) ^ n ≤ (1 + ‖(FB : ℝ → ℂ) ω‖) ^ n :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hb n
        _ ≤ 2 ^ n * (1 ^ n + ‖(FB : ℝ → ℂ) ω‖ ^ n) := pow_add_le _ _ zero_le_one (norm_nonneg _) n
        _ = 2 ^ n * (1 + ‖(FB : ℝ → ℂ) ω‖ ^ n) := by rw [one_pow]
    let cB : B := ⟨_, hcmem⟩
    have hid : star (Ideal.Quotient.mk I cB) * Ideal.Quotient.mk I cB = Ideal.Quotient.mk I FB := by
      rw [star_mk, ← map_mul, Ideal.Quotient.eq]
      change ((star cB * cB - FB : B) : ℝ → ℂ) =ᵐ[μ] 0
      have hae : ∀ᵐ ω ∂μ, ω ≠ t := by
        apply ae_restrict_of_ae
        have := (Set.countable_singleton t).ae_notMem (μ := volume)
        filter_upwards [this] with ω hω
        simpa using hω
      filter_upwards [hae] with ω hω
      show (starRingEnd ℂ) (((Real.sqrt (-Real.log |ω - t| - k + Cc * (ω - t) ^ 2) : ℝ) : ℂ))
          * (((Real.sqrt (-Real.log |ω - t| - k + Cc * (ω - t) ^ 2) : ℝ) : ℂ)) - (FB : ℝ → ℂ) ω = 0
      rw [hFB, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (key_ineq t ω k hω), sub_self]
    have hphi : φ (Ideal.Quotient.mk I FB) = φ (Ideal.Quotient.mk I gB) - k := by
      simp only [FB, map_add, map_sub, map_mul]
      rw [← Ideal.Quotient.mkₐ_eq_mk ℂ]
      simp only [map_smul, map_sub, map_one, map_mul, map_add]
      rw [Ideal.Quotient.mkₐ_eq_mk]
      simp only [map_smul, map_sub, map_mul, h1, hxt]
      simp
    have hnn := congrArg φ hid
    rw [map_mul, map_star, hphi] at hnn
    have hre := congrArg Complex.re hnn
    have hre2 : ((starRingEnd ℂ) (φ (Ideal.Quotient.mk I cB)) * φ (Ideal.Quotient.mk I cB)).re
        = (φ (Ideal.Quotient.mk I gB) - (k : ℂ)).re := hre
    have hsq : 0 ≤ ((starRingEnd ℂ) (φ (Ideal.Quotient.mk I cB)) * φ (Ideal.Quotient.mk I cB)).re := by
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (φ (Ideal.Quotient.mk I cB)).re, sq_nonneg (φ (Ideal.Quotient.mk I cB)).im]
    rw [hre2, Complex.sub_re, Complex.natCast_re] at hsq
    linarith
  have := main (⌈(φ (Ideal.Quotient.mk I gB)).re⌉₊ + 1)
  push_cast at this
  linarith [Nat.le_ceil ((φ (Ideal.Quotient.mk I gB)).re)]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187168.main) := by
  intro h
  letI i1 : NormedAddCommGroup OMA.A := @InnerProductSpace.Core.toNormedAddCommGroup ℂ OMA.A _ _ _ OMA.coreA
  letI i2 : InnerProductSpace ℂ OMA.A := InnerProductSpace.ofCore OMA.coreA.toCore
  have hπ : ((Algebra.lmul ℂ OMA.A).toNonUnitalAlgHom : OMA.A →ₙₐ[ℂ] Module.End ℂ OMA.A) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p 1 1) h0
    change (1 : OMA.A) * 1 = 0 at this
    rw [one_mul] at this
    exact OMA.one_ne_zero_A this
  obtain ⟨φ, hφ⟩ := h OMA.A OMA.A (Algebra.lmul ℂ OMA.A).toNonUnitalAlgHom hπ (by
    intro a v w
    change OMA.τ (star (a * v) * w) = OMA.τ (star v * (star a * w))
    rw [star_mul, mul_assoc])
  exact OMA.noChar φ hφ
