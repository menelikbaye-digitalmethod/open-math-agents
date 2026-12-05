import OMAReductions.R_mo_249969_R1
import Mathlib

/-!
# Upper bound for the Gaussian matrix product orthant probability

Restrict the first matrix to at most half as many rows as the middle dimension.
Its Gram–Schmidt diagonal is small at any given row with exponentially small
conditional probability. For fixed rows, Gram–Schmidt coordinates give an
independent Gaussian innovation at each row constraint. A Laplace weight on the
sum of the positive entries bounds the contribution from a small total even
with arbitrary shifts from the preceding coordinates. A large total is
controlled by Gaussian norm tails, since it is the inner product of the sums
of the row and column vectors.
-/

open Filter MeasureTheory ProbabilityTheory Set Function InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace OrthantUpper

noncomputable section

private abbrev G : Measure ℝ := gaussianReal 0 1
private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev iid (ι : Type*) [Fintype ι] {E : Type*} [MeasurableSpace E]
    (μ : Measure E) : Measure (ι → E) := Measure.pi (fun _ => μ)
private abbrev ennExp (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

private theorem ennExp_zero : ennExp 0 = 1 := by unfold ennExp; simp

private theorem ennExp_mono : Monotone ennExp := fun _ _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

private theorem ennExp_add (x y : ℝ) : ennExp (x + y) = ennExp x * ennExp y := by
  unfold ennExp
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem ennExp_pow (x : ℝ) (m : ℕ) : ennExp x ^ m = ennExp ((m : ℝ) * x) := by
  unfold ennExp
  rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]

private theorem ennExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ennExp (∑ i ∈ s, f i) = ∏ i ∈ s, ennExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ennExp_add, ih]

/-- Integrating from the last coordinate to the first bounds a product of adapted factors. -/
private theorem triangular_integral {ι E : Type*} [Fintype ι] [LinearOrder ι]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (s : Finset ι) (f : ι → (ι → E) → ℝ≥0∞) (b : ι → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hdep : ∀ i j x z, i < j → f i (update x j z) = f i x)
    (hb : ∀ i ∈ s, ∀ x, (∫⁻ z, f i (update x i z) ∂μ) ≤ b i) :
    (∫⁻ x, ∏ i ∈ s, f i x ∂iid ι μ) ≤ ∏ i ∈ s, b i := by
  classical
  let x₀ : ι → E := fun _ => Classical.choice (nonempty_of_isProbabilityMeasure μ)
  let ν : ι → Measure E := fun _ => μ
  rw [lintegral_eq_lmarginal_univ x₀]
  suffices h : ∀ t : Finset ι, t ⊆ s → ∀ u : Finset ι, t ⊆ u → ∀ x,
      lmarginal ν u (fun y => ∏ i ∈ t, f i y) x ≤ ∏ i ∈ t, b i from
    h s Subset.rfl Finset.univ (Finset.subset_univ _) x₀
  intro t
  induction t using Finset.induction_on_max with
  | empty =>
    simp [lmarginal, ν]
  | insert i t hlt ih =>
    intro hts u htu x
    have hit : i ∉ t := fun hi => (hlt i hi).false
    have hiu : i ∈ u := htu (Finset.mem_insert_self _ _)
    have ht' : t ⊆ u.erase i := fun j hj => Finset.mem_erase.mpr
      ⟨(hlt j hj).ne, htu (Finset.mem_insert_of_mem hj)⟩
    rw [lmarginal_erase' _ (Finset.measurable_prod _ fun j _ => hf j) hiu,
      Finset.prod_insert hit]
    calc
      _ ≤ lmarginal ν (u.erase i) (fun y => b i * ∏ j ∈ t, f j y) x := by
        apply lmarginal_mono
        intro y
        simp only [Finset.prod_insert hit]
        have he (z : E) : (∏ j ∈ t, f j (update y i z)) = ∏ j ∈ t, f j y :=
          Finset.prod_congr rfl fun j hj => hdep j i y z (hlt j hj)
        simp_rw [he]
        have hm : Measurable (fun z => f i (update y i z)) := (hf i).comp (measurable_update y)
        rw [lintegral_mul_const _ hm]
        gcongr
        exact hb i (hts (Finset.mem_insert_self _ _)) y
      _ ≤ _ := by
        have hm : Measurable (fun (y : ↥(u.erase i) → E) =>
            ∏ j ∈ t, f j (updateFinset x (u.erase i) y)) :=
          (Finset.measurable_prod _ fun j _ => hf j).comp measurable_updateFinset
        rw [lmarginal, lintegral_const_mul _ hm]
        gcongr
        exact ih (fun j hj => hts (Finset.mem_insert_of_mem hj)) _ ht' x

private theorem product_integral_le {ι E : Type*} [Fintype ι] [LinearOrder ι]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (s : Finset ι) (f : ι → E → ℝ≥0∞) (b : ι → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i ∈ s, (∫⁻ z, f i z ∂μ) ≤ b i) :
    (∫⁻ x, ∏ i ∈ s, f i (x i) ∂iid ι μ) ≤ ∏ i ∈ s, b i := by
  refine triangular_integral μ s (fun i x => f i (x i)) b
    (fun i => (hf i).comp (measurable_pi_apply i)) ?_ ?_
  · intro i j x z hij
    rw [update_of_ne hij.ne]
  · intro i hi x
    simpa only [update_self] using hb i hi

private theorem measure_le_weight {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {s : Set E} (hs : MeasurableSet s) (f : E → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ x ∈ s, 1 ≤ c * f x) (hf : Measurable f) :
    μ s ≤ c * ∫⁻ x, f x ∂μ := by
  rw [← lintegral_const_mul _ hf]
  calc
    _ = ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by rw [lintegral_indicator hs]; simp
    _ ≤ _ := lintegral_mono fun x => by
      by_cases hx : x ∈ s
      · simpa only [indicator_of_mem hx] using h x hx
      · simp [hx]

private theorem gaussian_square (a : ℝ) (ha : a < 1 / 2) :
    (∫⁻ x, ennExp (a * x ^ 2) ∂G) = ENNReal.ofReal (Real.sqrt (1 / (1 - 2 * a))) := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by positivity
  have hpi := Real.pi_pos
  have hden : 0 < 1 / 2 - a := by linarith
  have h : (fun x : ℝ => gaussianPDF 0 1 x * ennExp (a * x ^ 2)) =
      fun x => ENNReal.ofReal c * ennExp (-(1 / 2 - a) * x ^ 2) := by
    funext x
    unfold gaussianPDF gaussianPDFReal ennExp
    simp only [NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv, one_mul]
    rw [ENNReal.ofReal_mul hc, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3
    ring
  unfold G
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by unfold ennExp; fun_prop)]
  change (∫⁻ x, gaussianPDF 0 1 x * ennExp (a * x ^ 2)) = _
  rw [h, lintegral_const_mul _ (by unfold ennExp; fun_prop)]
  unfold ennExp
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hden)
    (ae_of_all _ fun _ => Real.exp_nonneg _), integral_gaussian, ← ENNReal.ofReal_mul hc]
  congr 1
  dsimp [c]
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

private theorem gaussian_square_neg :
    (∫⁻ x, ennExp (-(x ^ 2) / 2) ∂G) ≤ ennExp (-1 / 4) := by
  have h := gaussian_square (-1 / 2) (by norm_num)
  have he (x : ℝ) : -x ^ 2 / 2 = (-1 / 2) * x ^ 2 := by ring
  simp only [he]
  rw [h]
  apply ENNReal.ofReal_le_ofReal
  have hs : Real.sqrt (1 / (1 - 2 * (-1 / 2 : ℝ))) ≤ 3 / 4 := by
    norm_num
    rw [← one_div, div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact hs.trans (by linarith [Real.add_one_le_exp (-1 / 4)])

private theorem gaussian_square_pos :
    (∫⁻ x, ennExp (x ^ 2 / 4) ∂G) ≤ 2 := by
  have h := gaussian_square (1 / 4) (by norm_num)
  simp only [show ∀ x : ℝ, x ^ 2 / 4 = (1 / 4) * x ^ 2 by intro x; ring, h]
  rw [← ENNReal.ofReal_ofNat]
  apply ENNReal.ofReal_le_ofReal
  norm_num

private abbrev tailConstant : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1)

private theorem tailConstant_pos : 0 < tailConstant := by unfold tailConstant; positivity

/-- Integrating the standard Gaussian density over a unit interval gives a tail lower bound. -/
private theorem gaussian_interval (u : ℝ) (hu : 0 ≤ u) :
    tailConstant * Real.exp (-u ^ 2) ≤ G.real (Icc (-u - 1) (-u)) := by
  let c := tailConstant * Real.exp (-u ^ 2)
  have hc : 0 ≤ c := by unfold c; positivity [tailConstant_pos]
  have hpos : 0 ≤ ∫ z in Icc (-u - 1) (-u), gaussianPDFReal 0 1 z :=
    integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal hpos]
  calc
    _ = ∫ _ in Icc (-u - 1) (-u), c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
      simp [c, show -u - (-u - 1) = 1 by ring]
    _ ≤ _ := by
      apply setIntegral_mono_on (by simp) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc
      intro x hx
      dsimp [c, tailConstant, gaussianPDFReal]
      simp only [sub_zero, mul_one, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hsq := sq_le_sq' (show -(u + 1) ≤ x by linarith [hx.1]) (show x ≤ u + 1 by linarith [hx.2])
      nlinarith [sq_nonneg (u - 1)]

private theorem gaussian_left (u : ℝ) (hu : 0 ≤ u) :
    tailConstant * Real.exp (-u ^ 2) ≤ G.real (Iic (-u)) :=
  (gaussian_interval u hu).trans (measureReal_mono Icc_subset_Iic_self)

private theorem gaussian_right : tailConstant ≤ G.real (Ici (0 : ℝ)) := by
  have h := gaussian_left 0 le_rfl
  have hneg : G.map (fun x : ℝ => -x) = G := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  have he : (fun x : ℝ => -x) ⁻¹' Ici 0 = Iic 0 := by ext x; simp
  rw [← hneg, map_measureReal_apply (by fun_prop) measurableSet_Ici, he]
  simpa using h

private theorem tailConstant_le_one : tailConstant ≤ 1 :=
  gaussian_right.trans measureReal_le_one

private def weight (t z : ℝ) : ℝ≥0∞ :=
  if 0 < z then ennExp (-(t * z)) else 0

private theorem measurable_weight (t : ℝ) : Measurable (weight t) := by
  unfold weight ennExp
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private theorem weight_le_one {t : ℝ} (ht : 0 ≤ t) (z : ℝ) : weight t z ≤ 1 := by
  unfold weight
  split
  · rename_i hz
    exact (ennExp_mono (neg_nonpos.mpr (mul_nonneg ht hz.le))).trans_eq (by simp)
  · exact zero_le

private theorem integral_weight_drop {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {f : E → ℝ≥0∞}
    (hf : Measurable f) (hb : ∀ x, f x ≤ 1) {S : Set E} (hS : MeasurableSet S)
    {δ : ℝ} (hdrop : ∀ x ∈ S, (f x).toReal ≤ 1 - δ) :
    (∫⁻ x, f x ∂μ) ≤ ennExp (-δ * μ.real S) := by
  have ht (x : E) : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hb x)
  have hbound : ∀ x, (f x).toReal ≤ 1 := fun x => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hb x)
  have hI : Integrable (fun x => (f x).toReal) μ := by
    apply Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1) hf.ennreal_toReal.aestronglyMeasurable
    exact ae_of_all _ fun x => by simpa [Real.norm_of_nonneg ENNReal.toReal_nonneg] using hbound x
  let g : E → ℝ := S.indicator (fun _ => δ)
  have hIg : Integrable g μ := (integrable_const δ).indicator hS
  have hfg : ∀ x, (f x).toReal ≤ 1 - g x := by
    intro x
    by_cases hx : x ∈ S
    · simpa [g, hx] using hdrop x hx
    · simpa [g, hx] using hbound x
  have h := integral_mono hI ((integrable_const 1).sub hIg) hfg
  change (∫ x, (f x).toReal ∂μ) ≤ ∫ x, 1 - g x ∂μ at h
  rw [integral_sub (integrable_const 1) hIg] at h
  have hg : (∫ x, g x ∂μ) = δ * μ.real S := by
    simp [g, integral_indicator hS, mul_comm]
  rw [hg] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have hid (x : E) : ENNReal.ofReal ((f x).toReal) = f x := ENNReal.ofReal_toReal (ht x)
  rw [← (show (fun x => ENNReal.ofReal ((f x).toReal)) = f from funext hid),
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans (by linarith [Real.add_one_le_exp (-δ * μ.real S)])

private theorem innovation_weight {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (w σ : ℝ) (hσ : s ≤ σ) :
    let p := tailConstant * Real.exp (-u ^ 2)
    let t := p / (s * u)
    (∫⁻ z, weight t (w + σ * z) ∂G) ≤ ennExp (-(tailConstant * p / 2)) := by
  dsimp only
  let p := tailConstant * Real.exp (-u ^ 2)
  let t := p / (s * u)
  change _ ≤ ennExp (-(tailConstant * p / 2))
  have hp0 : 0 < p := mul_pos tailConstant_pos (Real.exp_pos _)
  have hp1 : p ≤ 1 := (gaussian_left u hu.le).trans measureReal_le_one
  have ht : 0 < t := div_pos hp0 (mul_pos hs hu)
  have hσ0 := hs.trans_le hσ
  have hf : Measurable (fun z => weight t (w + σ * z)) :=
    (measurable_weight t).comp (by fun_prop)
  have hb (z : ℝ) : weight t (w + σ * z) ≤ 1 := weight_le_one ht.le _
  by_cases hw : w ≤ s * u
  · have hm := integral_weight_drop G hf hb (S := Iic (-u)) measurableSet_Iic
      (δ := 1) (by
        intro z hz
        have hle : w + σ * z ≤ 0 := by
          have hz' : z ≤ -u := hz
          calc
            _ ≤ s * u + σ * (-u) := add_le_add hw (mul_le_mul_of_nonneg_left hz' hσ0.le)
            _ ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hσ) hu.le]
        simp [weight, not_lt.mpr hle])
    apply hm.trans (ennExp_mono _)
    have htail : p ≤ G.real (Iic (-u)) := gaussian_left u hu.le
    nlinarith [mul_le_mul_of_nonneg_right tailConstant_le_one hp0.le]
  · have htk : t * (s * u) = p := div_mul_cancel₀ _ (mul_pos hs hu).ne'
    have hδ : 0 ≤ p / 2 := by positivity
    have hexp : Real.exp (-p) ≤ 1 - p / 2 := by
      have h₁ : 1 + p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      have h₂ : 0 ≤ 1 - p / 2 := by linarith
      have h₃ := mul_le_mul_of_nonneg_left h₁ h₂
      nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1)]
    have hm := integral_weight_drop G hf hb (S := Ici 0) measurableSet_Ici (δ := p / 2) (by
      intro z hz
      have hz0 : 0 ≤ z := hz
      have hle : s * u ≤ w + σ * z := le_trans (le_of_not_ge hw) (le_add_of_nonneg_right (by positivity))
      have hpos : 0 < w + σ * z := (mul_pos hs hu).trans_le hle
      simp only [weight, if_pos hpos, ennExp, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      apply le_trans _ hexp
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hle ht.le])
    apply hm.trans (ennExp_mono _)
    nlinarith [mul_le_mul_of_nonneg_left gaussian_right hδ]

private def padded {m n : ℕ} (X : Fin m → Vec n) (i : Fin n) : Vec n :=
  if hi : (i : ℕ) < m then X ⟨i, hi⟩ else 0

private theorem padded_cast {m n : ℕ} (h : m ≤ n) (X : Fin m → Vec n) (i : Fin m) :
    padded X (i.castLE h) = X i := dif_pos i.isLt

private theorem measurable_padded {m n : ℕ} (i : Fin n) :
    Measurable (fun X : Fin m → Vec n => padded X i) := by
  by_cases hi : (i : ℕ) < m
  · simpa only [padded, dif_pos hi] using (measurable_pi_apply (⟨i, hi⟩ : Fin m))
  · simp only [padded, dif_neg hi]
    exact measurable_const

private theorem padded_update {m n : ℕ} (h : m ≤ n) (X : Fin m → Vec n)
    (j : Fin m) (z : Vec n) {i : Fin n} (hi : i ≠ j.castLE h) :
    padded (update X j z) i = padded X i := by
  unfold padded
  split
  · exact update_of_ne (a := (⟨↑i, _⟩ : Fin m)) (a' := j)
      (by intro h'; apply hi; exact Fin.ext (congrArg (fun x : Fin m => x.val) h')) z X
  · rfl

private theorem gram_step {n : ℕ} (f : Fin n → Vec n) (i : Fin n) :
    gramSchmidt ℝ f i = f i - ∑ j ∈ Finset.Iio i,
      (⟪gramSchmidt ℝ f j, f i⟫_ℝ / ‖gramSchmidt ℝ f j‖ ^ 2) • gramSchmidt ℝ f j := by
  rw [eq_sub_iff_add_eq]
  exact (gramSchmidt_def'' ℝ f i).symm

private theorem gram_congr {n : ℕ} {f g : Fin n → Vec n} (i : Fin n)
    (h : ∀ j ≤ i, f j = g j) : gramSchmidt ℝ f i = gramSchmidt ℝ g i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gram_step, gram_step, h i le_rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Iio.mp hj
    rw [ih j hj' (fun k hk => h k (hk.trans hj'.le))]

private theorem measurable_gram {m n : ℕ} (i : Fin n) :
    Measurable (fun X : Fin m → Vec n => gramSchmidt ℝ (padded X) i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp_rw [gram_step (i := i)]
    apply (measurable_padded i).sub
    apply Finset.measurable_fun_sum
    intro j hj
    have hm := ih j (Finset.mem_Iio.mp hj)
    exact ((hm.inner (measurable_padded i)).div (hm.norm.pow_const 2)).smul hm

private def rowBasis {n : ℕ} (f : Fin n → Vec n) : OrthonormalBasis (Fin n) ℝ (Vec n) :=
  gramSchmidtOrthonormalBasis (by simp) f

private theorem gram_basis {n : ℕ} (f : Fin n → Vec n) (i : Fin n) :
    gramSchmidt ℝ f i = ‖gramSchmidt ℝ f i‖ • rowBasis f i := by
  by_cases h : gramSchmidt ℝ f i = 0
  · simp [h]
  · have hn := norm_ne_zero_iff.mpr h
    have h' : gramSchmidtNormed ℝ f i ≠ 0 := by
      exact smul_ne_zero (inv_ne_zero hn) h
    unfold rowBasis
    rw [gramSchmidtOrthonormalBasis_apply _ h', gramSchmidtNormed]
    change gramSchmidt ℝ f i = ‖gramSchmidt ℝ f i‖ • ‖gramSchmidt ℝ f i‖⁻¹ • _
    rw [smul_inv_smul₀ hn]

private theorem rowBasis_triangular {n : ℕ} (f : Fin n → Vec n) {i j : Fin n}
    (hij : i < j) : ⟪f i, rowBasis f j⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact gramSchmidtOrthonormalBasis_inv_triangular _ _ hij

private theorem rowBasis_diag {n : ℕ} (f : Fin n → Vec n) (i : Fin n) :
    ⟪f i, rowBasis f i⟫_ℝ = ‖gramSchmidt ℝ f i‖ := by
  have he : ⟪rowBasis f i, gramSchmidt ℝ f i⟫_ℝ = ⟪rowBasis f i, f i⟫_ℝ := by
    rw [gram_step, inner_sub_right, inner_sum]
    have hz : (∑ j ∈ Finset.Iio i,
        ⟪rowBasis f i, (⟪gramSchmidt ℝ f j, f i⟫_ℝ / ‖gramSchmidt ℝ f j‖ ^ 2) •
          gramSchmidt ℝ f j⟫_ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hh : ⟪rowBasis f i, rowBasis f j⟫_ℝ = 0 :=
        (rowBasis f).orthonormal.2 (Finset.mem_Iio.mp hj).ne'
      have hg : ⟪rowBasis f i, gramSchmidt ℝ f j⟫_ℝ = 0 := by
        conv_lhs => arg 3; rw [gram_basis f j]
        rw [inner_smul_right, hh, mul_zero]
      rw [inner_smul_right, hg, mul_zero]
    rw [hz, sub_zero]
  rw [real_inner_comm, ← he]
  conv_lhs => arg 3; rw [gram_basis f i]
  rw [inner_smul_right, real_inner_self_eq_norm_sq, (rowBasis f).orthonormal.1 i]
  ring

private theorem basis_coordinates {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (y : Fin n → ℝ) (i : Fin n) : ⟪b i, ∑ j, y j • b j⟫_ℝ = y i := by
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    ring
  · intro j _ hj
    rw [inner_smul_right, b.orthonormal.2 hj.symm, mul_zero]
  · simp

private theorem gram_projection_le {m n : ℕ} (h : m ≤ n) (X : Fin m → Vec n)
    (i : Fin m) (z : Vec n) :
    ∑ j ∈ Finset.Ici (i.castLE h), ⟪rowBasis (padded X) j, z⟫_ℝ ^ 2 ≤
      ‖gramSchmidt ℝ (padded (update X i z)) (i.castLE h)‖ ^ 2 := by
  let f := padded (update X i z)
  let b := rowBasis (padded X)
  let i' := i.castLE h
  have hf : f i' = z := by simp [f, i', padded_cast]
  have hinner (j : Fin n) (hj : i' ≤ j) :
      ⟪b j, gramSchmidt ℝ f i'⟫_ℝ = ⟪b j, z⟫_ℝ := by
    rw [gram_step, hf, inner_sub_right, inner_sum]
    have hz : (∑ k ∈ Finset.Iio i',
        ⟪b j, (⟪gramSchmidt ℝ f k, z⟫_ℝ / ‖gramSchmidt ℝ f k‖ ^ 2) •
          gramSchmidt ℝ f k⟫_ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_Iio.mp hk
      have hgram : gramSchmidt ℝ f k = gramSchmidt ℝ (padded X) k :=
        gram_congr k (fun l hl => padded_update h X i z (hl.trans_lt hk').ne)
      rw [inner_smul_right, hgram]
      have horth : ⟪b j, gramSchmidt ℝ (padded X) k⟫_ℝ = 0 := by
        rw [gram_basis, inner_smul_right]
        exact mul_eq_zero_of_right _ (b.orthonormal.2 (hk'.trans_le hj).ne')
      rw [horth, mul_zero]
    rw [hz, sub_zero]
  change ∑ j ∈ Finset.Ici i', ⟪b j, z⟫_ℝ ^ 2 ≤ _
  rw [← b.sum_sq_inner_right (gramSchmidt ℝ f i')]
  calc
    _ = ∑ j ∈ Finset.Ici i', ⟪b j, gramSchmidt ℝ f i'⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl (fun j hj => by rw [hinner j (Finset.mem_Ici.mp hj)])
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- A Gaussian row is exponentially unlikely to have a small innovation after at most n/2 rows. -/
private theorem bad_diagonal {m n : ℕ} (hmn : 2 * m ≤ n)
    (X : Fin m → Vec n) (i : Fin m) :
    let h : m ≤ n := by omega
    (stdGaussian (Vec n)) {z |
      ‖gramSchmidt ℝ (padded (update X i z)) (i.castLE h)‖ < Real.sqrt ((n : ℝ) / 8)} ≤
      ennExp (-(n : ℝ) / 16) := by
  dsimp only
  let h : m ≤ n := by omega
  let i' := i.castLE h
  let b := rowBasis (padded X)
  let S := Finset.Ici i'
  let F : (Fin n → ℝ) → Vec n := fun y => ∑ j, y j • b j
  let A : Set (Fin n → ℝ) := {y | ∑ j ∈ S, (y j) ^ 2 ≤ (n : ℝ) / 8}
  let B : Set (Vec n) := {z | ‖gramSchmidt ℝ (padded (update X i z)) i'‖ < Real.sqrt ((n : ℝ) / 8)}
  change stdGaussian (Vec n) B ≤ _
  have hB : MeasurableSet B := by
    exact measurableSet_lt ((measurable_gram i').comp (measurable_update X)).norm measurable_const
  have hF : Measurable F := by unfold F; fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, show (fun y => ∑ j, y j • b j) = F from rfl,
    Measure.map_apply hF hB]
  have hsub : F ⁻¹' B ⊆ A := by
    intro y hy
    have hh : ‖gramSchmidt ℝ (padded (update X i (F y))) i'‖ <
        Real.sqrt ((n : ℝ) / 8) := hy
    have hs := gram_projection_le h X i (F y)
    change (∑ j ∈ S, ⟪b j, F y⟫_ℝ ^ 2) ≤ _ at hs
    simp only [show ∀ j, ⟪b j, F y⟫_ℝ = y j from basis_coordinates b y] at hs
    change ∑ j ∈ S, y j ^ 2 ≤ (n : ℝ) / 8
    apply hs.trans
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) / 8 by positivity)
    nlinarith [norm_nonneg (gramSchmidt ℝ (padded (update X i (F y))) i')]
  let q : (Fin n → ℝ) → ℝ≥0∞ := fun y => ∏ j ∈ S, ennExp (-(y j ^ 2) / 2)
  have hA : MeasurableSet A := measurableSet_le
    (Finset.measurable_fun_sum _ (fun j _ => (measurable_pi_apply j).pow_const 2)) measurable_const
  have hq : Measurable q := by unfold q ennExp; fun_prop
  have hle := measure_le_weight (iid (Fin n) G) hA q (ennExp ((n : ℝ) / 16)) (by
    intro y hy
    have hh : ∑ j ∈ S, (y j) ^ 2 ≤ (n : ℝ) / 8 := hy
    unfold q
    rw [← ennExp_sum, ← ennExp_add]
    apply ennExp_zero.symm.le.trans (ennExp_mono _)
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    linarith) hq
  have hprod := product_integral_le G S (fun _ z => ennExp (-(z ^ 2) / 2))
    (fun _ => ennExp (-1 / 4)) (fun _ => by unfold ennExp; fun_prop) (fun _ _ => gaussian_square_neg)
  have hc : (n : ℝ) / 2 ≤ (S.card : ℝ) := by
    have hcard : S.card = n - (i : ℕ) := Fin.card_Ici i'
    have hcn : n ≤ 2 * S.card := by have hi := i.isLt; omega
    exact (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast (show n ≤ S.card * 2 by omega))
  apply (measure_mono hsub).trans (hle.trans ?_)
  calc
    _ ≤ ennExp ((n : ℝ) / 16) * ∏ _j ∈ S, ennExp (-1 / 4) := by gcongr
    _ = ennExp ((n : ℝ) / 16 + (S.card : ℝ) * (-1 / 4)) := by
      rw [Finset.prod_const, ennExp_pow, ← ennExp_add]
    _ ≤ _ := ennExp_mono (by linarith)

private theorem inner_update_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (x : Vec n) (y : Fin n → ℝ) (i : Fin n) (z : ℝ) :
    ⟪x, ∑ j, update y i z j • b j⟫_ℝ =
      (∑ j ∈ Finset.univ.erase i, y j * ⟪x, b j⟫_ℝ) + ⟪x, b i⟫_ℝ * z := by
  rw [inner_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [inner_smul_right, update_self]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  · ring

private def diagFactor {m n : ℕ} (h : m ≤ n) (X : Fin m → Vec n)
    (s D : ℝ) (i : Fin m) : ℝ≥0∞ :=
  if s ≤ ‖gramSchmidt ℝ (padded X) (i.castLE h)‖ then ennExp (-D) else 1

private theorem column_bound {m n : ℕ} (h : m ≤ n) (X : Fin m → Vec n)
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    let p := tailConstant * Real.exp (-u ^ 2)
    let t := p / (s * u)
    let D := tailConstant * p / 2
    (∫⁻ y, ∏ i, weight t ⟪X i, y⟫_ℝ ∂stdGaussian (Vec n)) ≤
      ∏ i, diagFactor h X s D i := by
  dsimp only
  let p := tailConstant * Real.exp (-u ^ 2)
  let t := p / (s * u)
  let D := tailConstant * p / 2
  have ht : 0 ≤ t := div_nonneg (mul_nonneg tailConstant_pos.le (Real.exp_nonneg _)) (mul_nonneg hs.le hu.le)
  let b := rowBasis (padded X)
  let F : (Fin n → ℝ) → Vec n := fun y => ∑ j, y j • b j
  let I := Finset.univ.map (Fin.castLEEmb h)
  let f (i : Fin n) (y : Fin n → ℝ) := weight t ⟪padded X i, F y⟫_ℝ
  let q (i : Fin n) := if s ≤ ‖gramSchmidt ℝ (padded X) i‖ then ennExp (-D) else 1
  have hF : Measurable F := by unfold F; fun_prop
  have hf (i : Fin n) : Measurable (f i) := (measurable_weight t).comp (measurable_const.inner hF)
  have hc : (∫⁻ y, ∏ i ∈ I, f i y ∂iid (Fin n) G) ≤ ∏ i ∈ I, q i := by
    refine triangular_integral G I f q hf ?_ ?_
    · intro i j y z hij
      have hzero : ⟪padded X i, b j⟫_ℝ = 0 := rowBasis_triangular _ hij
      have he := inner_update_basis b (padded X i) y j (y j)
      simp only [update_eq_self, hzero, zero_mul, add_zero] at he
      simp only [f, F, inner_update_basis, hzero, zero_mul, add_zero]
      rw [he]
    · intro i _ y
      let w := ∑ j ∈ Finset.univ.erase i, y j * ⟪padded X i, b j⟫_ℝ
      let σ := ‖gramSchmidt ℝ (padded X) i‖
      have he (z : ℝ) : f i (update y i z) = weight t (w + σ * z) := by
        dsimp only [f, F, w, σ]
        rw [inner_update_basis, rowBasis_diag]
      simp_rw [he]
      change _ ≤ if s ≤ σ then ennExp (-D) else 1
      split
      · rename_i hσ
        exact innovation_weight hs hu w σ hσ
      · exact (lintegral_mono fun z => weight_le_one ht (w + σ * z)).trans_eq (by simp)
  have hm : Measurable (fun y : Vec n => ∏ i, weight t ⟪X i, y⟫_ℝ) :=
    Finset.measurable_prod _ fun i _ => (measurable_weight t).comp (measurable_const.inner measurable_id)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, show (fun y => ∑ j, y j • b j) = F from rfl,
    lintegral_map hm hF]
  simp only [I, Finset.prod_map, f, q, Fin.coe_castLEEmb, padded_cast] at hc
  exact hc

private theorem ennExp_two : (2 : ℝ≥0∞) ≤ ennExp 1 := by
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp 1])

private theorem row_factor_bound {m n k : ℕ} (hmn : 2 * m ≤ n) {D : ℝ}
    (hDk : 2 ≤ (k : ℝ) * D) (hDn : (k : ℝ) * D ≤ (n : ℝ) / 16) :
    let h : m ≤ n := by omega
    (∫⁻ X, ∏ i, diagFactor h X (Real.sqrt ((n : ℝ) / 8)) D i ^ k
      ∂iid (Fin m) (stdGaussian (Vec n))) ≤ ennExp (-(m : ℝ) * k * D / 2) := by
  dsimp only
  let h : m ≤ n := by omega
  let s := Real.sqrt ((n : ℝ) / 8)
  let g (i : Fin m) (X : Fin m → Vec n) := diagFactor h X s D i ^ k
  let d := (k : ℝ) * D
  let q := ennExp (-d / 2)
  have hg (i : Fin m) : Measurable (g i) := by
    apply Measurable.pow_const
    exact Measurable.ite (measurableSet_le measurable_const (measurable_gram _).norm)
      measurable_const measurable_const
  have hb (i : Fin m) (X : Fin m → Vec n) : (∫⁻ z, g i (update X i z) ∂stdGaussian (Vec n)) ≤ q := by
    let B : Set (Vec n) := {z | ‖gramSchmidt ℝ (padded (update X i z)) (i.castLE h)‖ < s}
    have hB : MeasurableSet B :=
      measurableSet_lt ((measurable_gram _).comp (measurable_update X)).norm measurable_const
    have hex : ennExp (-D) ^ k = ennExp (-d) := by rw [ennExp_pow]; congr 1; unfold d; ring
    have hz (z : Vec n) : g i (update X i z) ≤ ennExp (-d) + B.indicator (fun _ => 1) z := by
      by_cases hz : z ∈ B
      · have hz' : ¬ s ≤ ‖gramSchmidt ℝ (padded (update X i z)) (i.castLE h)‖ := not_le.mpr hz
        simp [g, diagFactor, hz', indicator_of_mem hz]
      · have hz' : s ≤ ‖gramSchmidt ℝ (padded (update X i z)) (i.castLE h)‖ := le_of_not_gt hz
        simp [g, diagFactor, hz', hex, indicator_of_notMem hz]
    calc
      _ ≤ ∫⁻ z, ennExp (-d) + B.indicator (fun _ => 1) z ∂stdGaussian (Vec n) := lintegral_mono hz
      _ = ennExp (-d) + stdGaussian (Vec n) B := by
        rw [lintegral_add_left measurable_const, lintegral_indicator hB]
        simp
      _ ≤ ennExp (-d) + ennExp (-(n : ℝ) / 16) := add_le_add le_rfl (bad_diagonal hmn X i)
      _ ≤ ennExp (-d) + ennExp (-d) := add_le_add le_rfl
        (ennExp_mono (show -(n : ℝ) / 16 ≤ -d from by linarith [show d ≤ (n : ℝ) / 16 from hDn]))
      _ = 2 * ennExp (-d) := (two_mul _).symm
      _ ≤ ennExp (d / 2) * ennExp (-d) := by
        gcongr
        exact ennExp_two.trans (ennExp_mono (by dsimp [d]; linarith))
      _ = q := by rw [← ennExp_add]; congr 1; ring
  have htri := triangular_integral (stdGaussian (Vec n)) Finset.univ g (fun _ => q) hg
    (by
      intro i j X z hij
      have hh := gram_congr (i.castLE h)
        (fun l hl => padded_update h X j z
          (hl.trans_lt (show i.castLE h < j.castLE h from hij)).ne)
      simp only [g, diagFactor, hh])
    (fun i _ X => hb i X)
  apply htri.trans_eq
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ennExp_pow]
  congr 1
  unfold d
  ring

private def pairLaw (m n k : ℕ) : Measure ((Fin m → Vec n) × (Fin k → Vec n)) :=
  (iid (Fin m) (stdGaussian (Vec n))).prod (iid (Fin k) (stdGaussian (Vec n)))

private instance pairLaw_probability (m n k : ℕ) : IsProbabilityMeasure (pairLaw m n k) := by
  unfold pairLaw
  infer_instance

private def positiveSet (m n k : ℕ) : Set ((Fin m → Vec n) × (Fin k → Vec n)) :=
  {Z | ∀ (i : Fin m) (j : Fin k), 0 < ⟪Z.1 i, Z.2 j⟫_ℝ}

private theorem measurable_positiveSet (m n k : ℕ) : MeasurableSet (positiveSet m n k) := by
  simp only [positiveSet, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_lt measurable_const (by fun_prop)

private def total {m n k : ℕ} (Z : (Fin m → Vec n) × (Fin k → Vec n)) : ℝ :=
  ⟪∑ i, Z.1 i, ∑ j, Z.2 j⟫_ℝ

private theorem total_eq {m n k : ℕ} (Z : (Fin m → Vec n) × (Fin k → Vec n)) :
    total Z = ∑ j, ∑ i, ⟪Z.1 i, Z.2 j⟫_ℝ := by
  unfold total
  simp only [inner_sum, sum_inner]

private theorem measurable_total {m n k : ℕ} :
    Measurable (total : (Fin m → Vec n) × (Fin k → Vec n) → ℝ) := by unfold total; fun_prop

private theorem small_sum {m n k : ℕ} (hmn : 2 * m ≤ n) (hn : 0 < n) {u : ℝ}
    (hu : 0 < u) :
    let s := Real.sqrt ((n : ℝ) / 8)
    let p := tailConstant * Real.exp (-u ^ 2)
    let D := tailConstant * p / 2
    let B := tailConstant * (s * u) * (m : ℝ) * k / 8
    2 ≤ (k : ℝ) * D → (k : ℝ) * D ≤ (n : ℝ) / 16 →
    pairLaw m n k (positiveSet m n k ∩ {Z | total Z ≤ B}) ≤ ennExp (-(m : ℝ) * k * D / 4) := by
  dsimp only
  let h : m ≤ n := by omega
  let s := Real.sqrt ((n : ℝ) / 8)
  let p := tailConstant * Real.exp (-u ^ 2)
  let D := tailConstant * p / 2
  let t := p / (s * u)
  let B := tailConstant * (s * u) * (m : ℝ) * k / 8
  intro hDk hDn
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg tailConstant_pos.le (Real.exp_nonneg _)) (mul_nonneg hs.le hu.le)
  let W (Z : (Fin m → Vec n) × (Fin k → Vec n)) :=
    ∏ j, ∏ i, weight t ⟪Z.1 i, Z.2 j⟫_ℝ
  have hW : Measurable W := by
    apply Finset.measurable_prod
    intro j _
    apply Finset.measurable_prod
    intro i _
    exact (measurable_weight t).comp (by fun_prop)
  have hgood : MeasurableSet (positiveSet m n k ∩ {Z | total Z ≤ B}) :=
    (measurable_positiveSet m n k).inter (measurableSet_le measurable_total measurable_const)
  have hmeasure := measure_le_weight (pairLaw m n k) hgood W (ennExp (t * B)) (by
    intro Z hZ
    have hp : ∀ i j, 0 < ⟪Z.1 i, Z.2 j⟫_ℝ := hZ.1
    have hT : total Z ≤ B := hZ.2
    simp only [W, weight, if_pos (hp _ _), ← ennExp_sum, ← ennExp_add]
    apply ennExp_zero.symm.le.trans (ennExp_mono _)
    have hsum : (∑ j, ∑ i, -(t * ⟪Z.1 i, Z.2 j⟫_ℝ)) = - (t * total Z) := by
      rw [total_eq]
      simp_rw [Finset.sum_neg_distrib, Finset.mul_sum]
    rw [hsum]
    linarith [mul_le_mul_of_nonneg_left hT ht]) hW
  have hI : (∫⁻ Z, W Z ∂pairLaw m n k) ≤ ennExp (-(m : ℝ) * k * D / 2) := by
    unfold pairLaw
    rw [lintegral_prod _ hW.aemeasurable]
    apply le_trans _ (row_factor_bound hmn hDk hDn)
    apply lintegral_mono
    intro X
    let f (y : Vec n) := ∏ i, weight t ⟪X i, y⟫_ℝ
    have hm : Measurable f := Finset.measurable_prod _ fun i _ =>
      (measurable_weight t).comp (measurable_const.inner measurable_id)
    have hb := column_bound h X hs hu
    change (∫⁻ Y, ∏ j, f (Y j) ∂iid (Fin k) (stdGaussian (Vec n))) ≤ _
    have hf := product_integral_le (stdGaussian (Vec n)) (Finset.univ : Finset (Fin k))
      (fun _ => f) (fun _ => ∏ i, diagFactor h X s D i) (fun _ => hm) (fun _ _ => hb)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow] using hf
  apply hmeasure.trans
  calc
    _ ≤ ennExp (t * B) * ennExp (-(m : ℝ) * k * D / 2) := by gcongr
    _ = _ := by
      rw [← ennExp_add]
      congr 1
      change t * B + (-(m : ℝ) * k * D / 2) = -(m : ℝ) * k * D / 4
      have htB : t * B = (m : ℝ) * k * D / 4 := by
        have hK : s * u ≠ 0 := (mul_pos hs hu).ne'
        dsimp only [t, B, D]
        field_simp [hK]
        ring
      rw [htB]
      ring

private theorem std_norm_tail (n : ℕ) (B : ℝ) :
    stdGaussian (Vec n) {x | B < ‖x‖ ^ 2} ≤ ennExp ((n : ℝ) - B / 4) := by
  let A : Set (Fin n → ℝ) := {y | B < ∑ i, (y i) ^ 2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)
  have he : (WithLp.toLp 2 : (Fin n → ℝ) → Vec n) ⁻¹' {x | B < ‖x‖ ^ 2} = A := by
    ext y
    simp [A, EuclideanSpace.real_norm_sq_eq]
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop)
    (measurableSet_lt measurable_const (by fun_prop)), he]
  let q : (Fin n → ℝ) → ℝ≥0∞ := fun y => ∏ i, ennExp ((y i) ^ 2 / 4)
  have hq : Measurable q := by unfold q ennExp; fun_prop
  have hm := measure_le_weight (iid (Fin n) G) hA q (ennExp (-B / 4)) (by
    intro y hy
    have hh : B < ∑ i, (y i) ^ 2 := hy
    unfold q
    rw [← ennExp_sum, ← ennExp_add]
    apply ennExp_zero.symm.le.trans (ennExp_mono _)
    rw [← Finset.sum_div]
    linarith) hq
  have hp := product_integral_le G (Finset.univ : Finset (Fin n))
    (fun _ z => ennExp (z ^ 2 / 4)) (fun _ => 2)
    (fun _ => by unfold ennExp; fun_prop) (fun _ _ => gaussian_square_pos)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  have hpow : (2 : ℝ≥0∞) ^ n ≤ ennExp n := by
    have h' : (2 : ℝ≥0∞) ^ n ≤ ennExp 1 ^ n := by gcongr; exact ennExp_two
    simpa only [ennExp_pow, mul_one] using h'
  apply hm.trans
  calc
    _ ≤ ennExp (-B / 4) * ennExp n := by gcongr; exact hp.trans hpow
    _ = _ := by rw [← ennExp_add]; congr 1; ring

private theorem sum_law (m n : ℕ) :
    (iid (Fin m) (stdGaussian (Vec n))).map (fun X => ∑ i, X i) =
      (stdGaussian (Vec n)).map (fun y => Real.sqrt (m : ℝ) • y) := by
  apply Measure.ext_of_charFun
  funext x
  have h := congrFun (charFun_map_sum_pi_eq_prod (fun _ : Fin m => stdGaussian (Vec n))) x
  rw [h, charFun_map_smul]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change charFun (stdGaussian (Vec n)) x ^ m = _
  rw [charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_nat_mul]
  congr 1
  have hr : ‖Real.sqrt (m : ℝ) • x‖ ^ 2 = (m : ℝ) * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  have hc : (↑‖Real.sqrt (m : ℝ) • x‖ : ℂ) ^ 2 = (m : ℂ) * (↑‖x‖ : ℂ) ^ 2 := by exact_mod_cast hr
  rw [hc]
  ring

private theorem sum_norm_tail {m n : ℕ} (hm : 0 < m) (B : ℝ) :
    (iid (Fin m) (stdGaussian (Vec n))) {X | B < ‖∑ i, X i‖ ^ 2} ≤
      ennExp ((n : ℝ) - B / (4 * m)) := by
  let A : Set (Vec n) := {x | B < ‖x‖ ^ 2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have h₁ : Measurable (fun X : Fin m → Vec n => ∑ i, X i) := by fun_prop
  have h₂ : Measurable (fun y : Vec n => Real.sqrt (m : ℝ) • y) := by fun_prop
  change (iid (Fin m) (stdGaussian (Vec n))) ((fun X => ∑ i, X i) ⁻¹' A) ≤ _
  rw [← Measure.map_apply h₁ hA, sum_law, Measure.map_apply h₂ hA]
  have hpre : (fun y : Vec n => Real.sqrt (m : ℝ) • y) ⁻¹' A = {y | B / m < ‖y‖ ^ 2} := by
    ext y
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    simp only [A, mem_preimage, mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hm'.le]
    exact ((div_lt_iff₀ hm').trans (by rw [mul_comm])).symm
  rw [hpre]
  convert std_norm_tail n (B / m) using 2
  ring

private theorem large_sum {m n k : ℕ} (hm : 0 < m) (hk : 0 < k) (B : ℝ) :
    pairLaw m n k {Z | B < total Z} ≤
      ennExp ((n : ℝ) - B / (4 * m)) + ennExp ((n : ℝ) - B / (4 * k)) := by
  let A : Set (Fin m → Vec n) := {X | B < ‖∑ i, X i‖ ^ 2}
  let C : Set (Fin k → Vec n) := {Y | B < ‖∑ j, Y j‖ ^ 2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hC : MeasurableSet C := measurableSet_lt measurable_const (by fun_prop)
  have hsub : {Z : (Fin m → Vec n) × (Fin k → Vec n) | B < total Z} ⊆
      Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' C := by
    intro Z hZ
    by_contra hn
    simp only [mem_union, mem_preimage, A, C, mem_ofPred_eq, not_or, not_lt] at hn
    have h := real_inner_le_norm (∑ i, Z.1 i) (∑ j, Z.2 j)
    have hZ' : B < ⟪∑ i, Z.1 i, ∑ j, Z.2 j⟫_ℝ := hZ
    nlinarith [sq_nonneg (‖∑ i, Z.1 i‖ - ‖∑ j, Z.2 j‖)]
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  unfold pairLaw
  rw [← Measure.map_apply measurable_fst hA, ← Measure.map_apply measurable_snd hC,
    measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
  exact add_le_add (sum_norm_tail hm B) (sum_norm_tail hk B)

/-- A finite bound obtained by splitting according to the sum of the product entries. -/
private theorem finite_upper {m n k : ℕ} (hm : 0 < m) (hk : 0 < k) (hmn : 2 * m ≤ n)
    {u : ℝ} (hu : 0 < u) :
    let s := Real.sqrt ((n : ℝ) / 8)
    let p := tailConstant * Real.exp (-u ^ 2)
    let D := tailConstant * p / 2
    let B := tailConstant * (s * u) * (m : ℝ) * k / 8
    2 ≤ (k : ℝ) * D → (k : ℝ) * D ≤ (n : ℝ) / 16 →
    pairLaw m n k (positiveSet m n k) ≤ ennExp (-(m : ℝ) * k * D / 4) +
      (ennExp ((n : ℝ) - B / (4 * m)) + ennExp ((n : ℝ) - B / (4 * k))) := by
  dsimp only
  intro hDk hDn
  let s := Real.sqrt ((n : ℝ) / 8)
  let B := tailConstant * (s * u) * (m : ℝ) * k / 8
  have hsub : positiveSet m n k ⊆
      (positiveSet m n k ∩ {Z | total Z ≤ B}) ∪ {Z | B < total Z} := by
    intro Z hZ
    rcases le_or_gt (total Z) B with h | h
    · exact Or.inl ⟨hZ, h⟩
    · exact Or.inr h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (small_sum hmn (by omega) hu hDk hDn) (large_sum hm hk B)))

open OMA.S_mo_249969

private instance matrixLaw_probability (m n : ℕ) : IsProbabilityMeasure (matrixLaw m n) := by
  unfold matrixLaw
  infer_instance

/-- The entrywise product law can be grouped into rows or columns, as in the
measure-preserving maps in proofs/mo-249969.R1.H2.lean. -/
private theorem rows_law (m n : ℕ) :
    MeasurePreserving (fun X : (Fin m × Fin n → ℝ) => fun i =>
      WithLp.toLp 2 (fun t => X (i, t))) (matrixLaw m n) (iid (Fin m) (stdGaussian (Vec n))) := by
  let f (X : Fin m × Fin n → ℝ) := fun (i : Fin m) (t : Fin n) => X (i, t)
  let g (X : Fin m → Fin n → ℝ) := fun i => WithLp.toLp 2 (X i)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  refine ⟨hg.comp hf, ?_⟩
  have hc := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin n) => G)
  simp only [Measure.infinitePi_eq_pi] at hc
  change Measure.map (g ∘ f) (matrixLaw m n) = _
  rw [← Measure.map_map hg hf]
  have hf' : Measure.map f (matrixLaw m n) = iid (Fin m) (iid (Fin n) G) := hc
  rw [hf']
  unfold g iid
  rw [Measure.pi_map_pi (fun (_ : Fin m) =>
    (show Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Vec n) by fun_prop).aemeasurable)]
  simp only [map_pi_eq_stdGaussian]

private theorem cols_law (n k : ℕ) :
    MeasurePreserving (fun Y : (Fin n × Fin k → ℝ) => fun j =>
      WithLp.toLp 2 (fun t => Y (t, j))) (matrixLaw n k) (iid (Fin k) (stdGaussian (Vec n))) := by
  let e := Equiv.prodComm (Fin n) (Fin k)
  exact (rows_law k n).comp (measurePreserving_piCongrLeft
    (α := fun _ : Fin k × Fin n => ℝ) (fun _ => G) e)

private theorem orthant_eq (m n k : ℕ) :
    orthantProbability m n k = (pairLaw m n k).real (positiveSet m n k) := by
  let F (Z : (Fin m × Fin n → ℝ) × (Fin n × Fin k → ℝ)) :
      (Fin m → Vec n) × (Fin k → Vec n) :=
    (fun i => WithLp.toLp 2 (fun t => Z.1 (i, t)), fun j => WithLp.toLp 2 (fun t => Z.2 (t, j)))
  have h : MeasurePreserving F ((matrixLaw m n).prod (matrixLaw n k)) (pairLaw m n k) :=
    (rows_law m n).prod (cols_law n k)
  have he := map_measureReal_apply (μ := (matrixLaw m n).prod (matrixLaw n k))
    h.measurable (measurable_positiveSet m n k)
  rw [h.map_eq] at he
  rw [he, orthantProbability]
  congr 1
  ext Z
  simp [F, positiveSet, PiLp.inner_apply, mul_comm]

private theorem restrict_law {r m : ℕ} (h : r ≤ m) {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun X : Fin m → E => fun i : Fin r => X (i.castLE h))
      (iid (Fin m) μ) (iid (Fin r) μ) := by
  let F (X : Fin m → E) (i : Fin r) := X (i.castLE h)
  have hF : Measurable F := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  refine ⟨hF, (Measure.pi_eq (μ := fun _ : Fin r => μ) fun s hs => ?_).symm⟩
  let T (j : Fin m) : Set E := if hj : (j : ℕ) < r then s ⟨j, hj⟩ else univ
  have he : F ⁻¹' (univ.pi s) = univ.pi T := by
    ext X
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hx j
      by_cases hj : (j : ℕ) < r
      · have hc : (⟨(j : ℕ), hj⟩ : Fin r).castLE h = j := Fin.ext rfl
        simpa only [T, dif_pos hj, F, hc] using hx ⟨j, hj⟩
      · simp [T, hj]
    · intro hx i
      have hi' : ((i.castLE h : Fin m) : ℕ) < r := i.isLt
      have hc : (⟨(i.castLE h : Fin m).val, hi'⟩ : Fin r) = i := Fin.ext rfl
      simpa only [T, dif_pos hi', F, hc] using hx (i.castLE h)
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hs), he, Measure.pi_pi]
  let R := Finset.univ.map (Fin.castLEEmb h)
  calc
    _ = ∏ j ∈ R, μ (T j) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      have h' : ¬ (j : ℕ) < r := by
        intro hj'
        exact hj (Finset.mem_map.mpr ⟨⟨j, hj'⟩, Finset.mem_univ _, rfl⟩)
      simp [T, h']
    _ = _ := by
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ => by simp [T, i.isLt]

private theorem restrict_upper {r m n k : ℕ} (h : r ≤ m) :
    pairLaw m n k (positiveSet m n k) ≤ pairLaw r n k (positiveSet r n k) := by
  have hh := (restrict_law h (stdGaussian (Vec n))).prod
    (MeasurePreserving.id (iid (Fin k) (stdGaussian (Vec n))))
  have he := hh.measure_preimage (measurable_positiveSet r n k).nullMeasurableSet
  apply le_trans (measure_mono ?_) he.le
  intro Z hZ
  change ∀ (i : Fin r) (j : Fin k), 0 < ⟪Z.1 (i.castLE h), Z.2 j⟫_ℝ
  exact fun i j => hZ (i.castLE h) j

private theorem orthant_pos (m n k : ℕ) (hn : 0 < n) :
    0 < orthantProbability m n k := by
  let A := Icc (-2 : ℝ) (-1)
  have hA : 0 < G.real A := by
    have hh := gaussian_interval 1 (by norm_num)
    have hpos : 0 < tailConstant * Real.exp (-(1 : ℝ) ^ 2) :=
      mul_pos tailConstant_pos (Real.exp_pos _)
    have he : Icc (-(1 : ℝ) - 1) (-1) = A := by norm_num [A]
    rw [← he]
    exact hpos.trans_le hh
  have hG : G A ≠ 0 := by
    intro hz
    exact hA.ne' (by simp [measureReal_def, hz])
  let X := Set.univ.pi (fun _ : Fin m × Fin n => A)
  let Y := Set.univ.pi (fun _ : Fin n × Fin k => A)
  have hX : 0 < (matrixLaw m n).real X := by
    apply ENNReal.toReal_pos _ (measure_ne_top (matrixLaw m n) X)
    unfold X matrixLaw
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hG)
  have hY : 0 < (matrixLaw n k).real Y := by
    apply ENNReal.toReal_pos _ (measure_ne_top (matrixLaw n k) Y)
    unfold Y matrixLaw
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hG)
  apply (mul_pos hX hY).trans_le
  rw [← measureReal_prod_prod, orthantProbability]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro Z hZ i j
  have ha (t : Fin n) : Z.1 (i, t) ∈ A := hZ.1 (i, t) (mem_univ _)
  have hb (t : Fin n) : Z.2 (t, j) ∈ A := hZ.2 (t, j) (mem_univ _)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply Finset.sum_pos
  · intro t _
    exact mul_pos_of_neg_of_neg ((ha t).2.trans_lt (by norm_num))
      ((hb t).2.trans_lt (by norm_num))
  · exact Finset.univ_nonempty

private def scale (x : ℝ) : ℝ := x ^ (3 / 2 : ℝ) * Real.sqrt (Real.log x)

private theorem scale_eq {x : ℝ} (hx : 0 < x) :
    scale x = x * (Real.sqrt x * Real.sqrt (Real.log x)) := by
  unfold scale
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow, mul_assoc]

private theorem eventual_bound (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ d in dimensionFilter α β,
      pairLaw d.1 d.2.1 d.2.2 (positiveSet d.1 d.2.1 d.2.2) ≤ ennExp (-γ * scale (d.2.1 : ℝ)) := by
  let ρ := min α⁻¹ (1 / 4)
  let κ := β⁻¹
  let ℓ := Real.sqrt (1 / 8) / 2
  let δ := tailConstant ^ 2 / 2
  have hρ : 0 < ρ := lt_min (inv_pos.mpr hα) (by norm_num)
  have hκ : 0 < κ := inv_pos.mpr hβ
  have hℓ : 0 < ℓ := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hδ : 0 < δ := by dsimp [δ]; positivity [tailConstant_pos]
  let γ := min ρ κ * (tailConstant * ℓ / 128)
  have hγ : 0 < γ := mul_pos (lt_min hρ hκ) (by positivity [tailConstant_pos])
  refine ⟨γ, hγ, ?_⟩
  let l := dimensionFilter α β
  let x (d : ℕ × ℕ × ℕ) := (d.2.1 : ℝ)
  have hn : Tendsto (fun d : ℕ × ℕ × ℕ => d.2.1) l atTop := tendsto_comap.mono_left inf_le_left
  have hx : Tendsto x l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hprop : ∀ᶠ d in l, α * (d.1 : ℝ) = x d ∧ β * (d.2.2 : ℝ) = x d := by
    refine Filter.Eventually.filter_mono (show l ≤ _ from inf_le_right) ?_
    exact eventually_principal.mpr fun _ hd => ⟨hd.2.2.2.1, hd.2.2.2.2⟩
  have hsqrt := (Real.tendsto_sqrt_atTop.comp hx).eventually_ge_atTop γ⁻¹
  have hlog := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hx)).eventually_ge_atTop 1
  have hmin : ∀ᶠ d in l, 2 ≤ κ * δ * x d ^ (3 / 4 : ℝ) := by
    have ht := (tendsto_const_mul_atTop_of_pos (mul_pos hκ hδ)).2
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hx)
    exact ht.eventually_ge_atTop 2
  have hmax : ∀ᶠ d in l, κ * δ * x d ^ (-1 / 4 : ℝ) ≤ 1 / 16 := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hx).const_mul (κ * δ)
    simpa only [Function.comp_def, neg_div] using ht.eventually (by simpa only [mul_zero] using
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  have hratio : ∀ᶠ d in l, Real.sqrt (Real.log (x d)) / x d ^ (1 / 4 : ℝ) ≤
      ρ * κ * δ / (8 * γ) := by
    have ht := (isLittleO_log_rpow_rpow_atTop (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp hx
    have he := ht.eventually (eventually_le_nhds (show (0 : ℝ) < ρ * κ * δ / (8 * γ) by positivity))
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using he
  filter_upwards [hn.eventually_ge_atTop 2, hprop, hsqrt, hlog, hmin, hmax, hratio]
    with d hd hprop hsn hsl hDmin hDmax hratio
  let n := d.2.1
  let m := d.1
  let k := d.2.2
  let r := min m (n / 2)
  have hn2 : 2 ≤ n := hd
  have hx2 : (2 : ℝ) ≤ x d := by
    change (2 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn2
  have hx0 : 0 < x d := by linarith
  have hlog0 : 0 < Real.log (x d) := Real.log_pos (by linarith)
  have hm : (m : ℝ) = α⁻¹ * x d := by
    rw [← hprop.1, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  have hk : (k : ℝ) = κ * x d := by
    change (k : ℝ) = β⁻¹ * x d
    rw [← hprop.2, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  have hnrm : 2 * r ≤ n := by
    have hh : r ≤ n / 2 := min_le_right _ _
    omega
  have hfloor : x d / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    change (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * 4
    exact_mod_cast (show n ≤ (n / 2) * 4 by omega)
  have hr : ρ * x d ≤ (r : ℝ) := by
    change _ ≤ ((min m (n / 2) : ℕ) : ℝ)
    rw [Nat.cast_min, le_min_iff, hm]
    exact ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le).trans (by
        linarith [hfloor])⟩
  have hrpos : (0 : ℝ) < r := (mul_pos hρ hx0).trans_le hr
  have hkpos : (0 : ℝ) < k := hk ▸ mul_pos hκ hx0
  let s := Real.sqrt ((n : ℝ) / 8)
  let u := Real.sqrt (Real.log (x d)) / 2
  let p := tailConstant * Real.exp (-u ^ 2)
  let D := tailConstant * p / 2
  let B := tailConstant * (s * u) * (r : ℝ) * k / 8
  let W := Real.sqrt (x d) * Real.sqrt (Real.log (x d))
  let T := scale (x d)
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hT : T = x d * W := scale_eq hx0
  have hK : s * u = ℓ * W := by
    change Real.sqrt (x d / 8) * (Real.sqrt (Real.log (x d)) / 2) = ℓ * W
    rw [show x d / 8 = (1 / 8) * x d by ring, Real.sqrt_mul (by norm_num)]
    unfold ℓ W
    ring
  have hD : D = δ * x d ^ (-1 / 4 : ℝ) := by
    have hu2 : u ^ 2 = Real.log (x d) / 4 := by
      unfold u
      rw [div_pow, Real.sq_sqrt hlog0.le]
      norm_num
    have he : Real.exp (-u ^ 2) = x d ^ (-1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hx0, hu2]
      congr 1
      ring
    unfold D p δ
    rw [he]
    ring
  have hnD : x d * D = δ * x d ^ (3 / 4 : ℝ) := by
    calc
      _ = δ * (x d ^ (1 : ℝ) * x d ^ (-1 / 4 : ℝ)) := by rw [hD, Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  have hkD₁ : 2 ≤ (k : ℝ) * D := by
    rw [hk, mul_assoc, hnD, ← mul_assoc]
    exact hDmin
  have hkD₂ : (k : ℝ) * D ≤ (n : ℝ) / 16 := by
    have he : (k : ℝ) * D = x d * (κ * δ * x d ^ (-1 / 4 : ℝ)) := by rw [hk, hD]; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hDmax hx0.le).trans_eq (by change x d * (1 / 16) = x d / 16; ring)
  have hxT : x d ≤ γ * T := by
    have hw : 1 ≤ γ * W := by
      have hh : γ⁻¹ * 1 ≤ W := by
        dsimp only [W]
        exact mul_le_mul hsn hsl zero_le_one (Real.sqrt_nonneg _)
      calc
        _ = γ * (γ⁻¹ * 1) := by rw [mul_one, mul_inv_cancel₀ hγ.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hh hγ.le
    rw [hT]
    nlinarith [mul_le_mul_of_nonneg_left hw hx0.le]
  have hT₂ : 2 ≤ γ * T := hx2.trans hxT
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hsmall : 8 * γ * T ≤ (r : ℝ) * k * D := by
    have hq := (div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp hratio
    have hh : 8 * γ * Real.sqrt (Real.log (x d)) ≤ ρ * κ * δ * x d ^ (1 / 4 : ℝ) := by
      calc
        _ ≤ (8 * γ) * (ρ * κ * δ / (8 * γ) * x d ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
        _ = _ := by field_simp [hγ.ne']
    have hW : 8 * γ * W ≤ ρ * κ * (x d * D) := by
      calc
        _ = Real.sqrt (x d) * (8 * γ * Real.sqrt (Real.log (x d))) := by unfold W; ring
        _ ≤ Real.sqrt (x d) * (ρ * κ * δ * x d ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
        _ = _ := by
          rw [hnD, Real.sqrt_eq_rpow]
          have he : x d ^ (1 / 2 : ℝ) * x d ^ (1 / 4 : ℝ) = x d ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hx0]; norm_num
          rw [← he]
          ring
    calc
      _ = x d * (8 * γ * W) := by rw [hT]; ring
      _ ≤ x d * (ρ * κ * (x d * D)) := mul_le_mul_of_nonneg_left hW hx0.le
      _ = (ρ * x d) * ((k : ℝ) * D) := by rw [hk]; ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hr
          (mul_nonneg (Nat.cast_nonneg k) hD0)
  have hlarge (z : ℝ) (hz : min ρ κ * x d ≤ z) :
      4 * γ * T ≤ tailConstant * (s * u) * z / 32 := by
    calc
      _ = tailConstant * (s * u) * (min ρ κ * x d) / 32 := by
        rw [hK, hT]
        dsimp only [γ]
        ring
      _ ≤ _ := by
        have hsu : 0 ≤ s * u := hK ▸ mul_nonneg hℓ.le hW0
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hz (mul_nonneg tailConstant_pos.le hsu)) (by norm_num)
  have hℓr : 4 * γ * T ≤ B / (4 * r) := by
    have he : B / (4 * r) = tailConstant * (s * u) * k / 32 := by
      unfold B
      field_simp [hrpos.ne']
      ring
    rw [he]
    apply hlarge
    rw [hk]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le
  have hℓk : 4 * γ * T ≤ B / (4 * k) := by
    have he : B / (4 * k) = tailConstant * (s * u) * r / 32 := by
      unfold B
      field_simp [hkpos.ne']
      ring
    rw [he]
    exact hlarge _ ((mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le).trans hr)
  have hu : 0 < u := div_pos (Real.sqrt_pos.mpr hlog0) (by norm_num)
  have hfinite := finite_upper (show 0 < r by exact_mod_cast hrpos)
    (show 0 < k by exact_mod_cast hkpos) hnrm hu hkD₁ hkD₂
  have h3 : (3 : ℝ≥0∞) ≤ ennExp (γ * T) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (γ * T)])
  calc
    _ ≤ pairLaw r n k (positiveSet r n k) := restrict_upper (min_le_left _ _)
    _ ≤ ennExp (-(r : ℝ) * k * D / 4) + (ennExp ((n : ℝ) - B / (4 * r)) + ennExp ((n : ℝ) - B / (4 * k))) := hfinite
    _ ≤ 3 * ennExp (-(2 * γ * T)) := by
      rw [show (3 : ℝ≥0∞) * ennExp (-(2 * γ * T)) =
          ennExp (-(2 * γ * T)) + (ennExp (-(2 * γ * T)) + ennExp (-(2 * γ * T))) by ring]
      exact add_le_add (ennExp_mono (by linarith)) (add_le_add
        (ennExp_mono (by change x d - B / (4 * r) ≤ _; linarith))
        (ennExp_mono (by change x d - B / (4 * k) ≤ _; linarith)))
    _ ≤ ennExp (γ * T) * ennExp (-(2 * γ * T)) := by gcongr
    _ = _ := by rw [← ennExp_add]; congr 1; change γ * T - 2 * γ * T = -γ * T; ring

end

end OrthantUpper

open OMA.S_mo_249969 OrthantUpper in
theorem OMA.solution : OMA.R_mo_249969_R1.H1 := by
  intro α β hα hβ _
  obtain ⟨γ, hγ, hupper⟩ := eventual_bound α β hα hβ
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨γ / Real.log 2, div_pos hγ hlog, ?_⟩
  have hn : Tendsto (fun d : ℕ × ℕ × ℕ => d.2.1) (dimensionFilter α β) atTop :=
    tendsto_comap.mono_left inf_le_left
  filter_upwards [hupper, hn.eventually_gt_atTop 0] with d hd hn0
  have hp := orthant_pos d.1 d.2.1 d.2.2 hn0
  have hd' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hd'
  change (pairLaw d.1 d.2.1 d.2.2).real (positiveSet d.1 d.2.1 d.2.2) ≤ _ at hd'
  rw [← orthant_eq] at hd'
  have hlog' := Real.log_le_log hp hd'
  rw [Real.log_exp] at hlog'
  rw [Real.logb, ← neg_div]
  apply (le_div_iff₀ hlog).mpr
  rw [mul_assoc (γ / Real.log 2)]
  change γ / Real.log 2 * scale (d.2.1 : ℝ) * Real.log 2 ≤ -Real.log (orthantProbability d.1 d.2.1 d.2.2)
  have ht : γ / Real.log 2 * scale (d.2.1 : ℝ) * Real.log 2 = γ * scale (d.2.1 : ℝ) := by
    field_simp [hlog.ne']
  rw [ht]
  linarith

