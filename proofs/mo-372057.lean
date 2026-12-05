import OMAStatements.S_mo_372057
import Mathlib

namespace MO372057

open MeasureTheory

variable {n : ℕ}

theorem sum_coord (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, x i * L (EuclideanSpace.single i 1) = L x := by
  have hx := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hx
  conv_rhs => rw [← hx]
  simp [map_sum, map_smul]

theorem ibp (G : EuclideanSpace ℝ (Fin n) → ℝ) (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    (n : ℝ) * ∫ x, G x * G x = -(2 * ∫ x, G x * fderiv ℝ G x x) := by
  have hGd : ∀ x, HasFDerivAt G (fderiv ℝ G x) x := fun x =>
    (hG.differentiable (by norm_num) x).hasFDerivAt
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => G x * G x with hgdef
  have hgd : ∀ x, HasFDerivAt g (G x • fderiv ℝ G x + G x • fderiv ℝ G x) x := fun x =>
    (hGd x).mul (hGd x)
  have hfg : ∀ x v, fderiv ℝ g x v = 2 * G x * fderiv ℝ G x v := by
    intro x v
    rw [(hgd x).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hci : ∀ (i : Fin n) x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := fun i x =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have hcic : ∀ i : Fin n, Continuous (fun y : EuclideanSpace ℝ (Fin n) => y i) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  have hsupp : ∀ (h : EuclideanSpace ℝ (Fin n) → ℝ), (∀ x, G x = 0 → h x = 0) → Continuous h →
      Integrable h := by
    intro h hz hcont
    exact hcont.integrable_of_hasCompactSupport
      (hc.mono (fun x hx h0 => hx (hz x h0)))
  have hi : ∀ i : Fin n, ∫ x, x i * fderiv ℝ g x (EuclideanSpace.single i 1) = -∫ x, g x := by
    intro i
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y : EuclideanSpace ℝ (Fin n) => y i) (g := g) (v := EuclideanSpace.single i 1)
      ?_ ?_ ?_ (fun x _ => (hci i x).differentiableAt) (fun x _ => (hgd x).differentiableAt)
    · rw [this]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [(hci i x).fderiv]
      simp
    · refine hsupp _ (fun x h0 => by simp [hgdef, h0]) ?_
      simp only [fun x => (hci i x).fderiv]
      exact continuous_const.mul (hGc.mul hGc)
    · refine hsupp _ (fun x h0 => by simp [hfg, h0]) ?_
      simp only [hfg]
      exact (hcic i).mul ((continuous_const.mul hGc).mul (hG'c.clm_apply continuous_const))
    · refine hsupp _ (fun x h0 => by simp [hgdef, h0]) ?_
      exact (hcic i).mul (hGc.mul hGc)
  have hint : ∀ i ∈ Finset.univ, Integrable
      (fun x : EuclideanSpace ℝ (Fin n) => x i * fderiv ℝ g x (EuclideanSpace.single i 1)) := by
    intro i _
    refine hsupp _ (fun x h0 => by simp [hfg, h0]) ?_
    simp only [hfg]
    exact (hcic i).mul ((continuous_const.mul hGc).mul (hG'c.clm_apply continuous_const))
  have hsum := integral_finset_sum Finset.univ hint
  simp_rw [sum_coord] at hsum
  rw [Finset.sum_congr rfl (fun i _ => hi i)] at hsum
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  simp only [hfg] at hsum
  have h2 : ∫ x, 2 * G x * fderiv ℝ G x x = 2 * ∫ x, G x * fderiv ℝ G x x := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [h2] at hsum
  linarith

theorem coord_le (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ‖w j‖ ≤ ‖w‖ := by
  have h1 := EuclideanSpace.norm_sq_eq w
  have h2 : ‖w j‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [norm_nonneg w, norm_nonneg (w j)]

theorem bound (G : EuclideanSpace ℝ (Fin n) → ℝ) (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G)
    (t : ℝ) (ht : 0 < t) :
    (n : ℝ) * ∫ x, G x * G x ≤
      t * (∫ x, G x ^ 2 * ‖x‖ ^ 2) + t⁻¹ * ∫ x, ‖fderiv ℝ G x‖ ^ 2 := by
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hsupp : ∀ (h : EuclideanSpace ℝ (Fin n) → ℝ), (∀ x, G x = 0 → h x = 0) → Continuous h →
      Integrable h := by
    intro h hz hcont
    exact hcont.integrable_of_hasCompactSupport (hc.mono (fun x hx h0 => hx (hz x h0)))
  rw [ibp G hG hc, ← integral_const_mul, ← integral_neg]
  have i1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => G x ^ 2 * ‖x‖ ^ 2) :=
    hsupp _ (fun x h0 => by simp [h0]) ((hGc.pow 2).mul (continuous_norm.pow 2))
  have i2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ G x‖ ^ 2) :=
    (hG'c.norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv (𝕜 := ℝ)).mono (fun x hx h0 => hx (by simp [h0])))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul t) (i2.const_mul t⁻¹)]
  refine integral_mono ?_ ((i1.const_mul t).add (i2.const_mul t⁻¹)) (fun x => ?_)
  · refine hsupp _ (fun x h0 => by simp [h0]) ?_
    exact (continuous_const.mul (hGc.mul (hG'c.clm_apply continuous_id))).neg
  · have hle : |fderiv ℝ G x x| ≤ ‖fderiv ℝ G x‖ * ‖x‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ G x).le_opNorm x
    have hsq : 0 ≤ t⁻¹ * (t * (|G x| * ‖x‖) - ‖fderiv ℝ G x‖) ^ 2 := by positivity
    have hexp : t⁻¹ * (t * (|G x| * ‖x‖) - ‖fderiv ℝ G x‖) ^ 2 =
        t * (G x ^ 2 * ‖x‖ ^ 2) + t⁻¹ * ‖fderiv ℝ G x‖ ^ 2 - 2 * (|G x| * ‖x‖ * ‖fderiv ℝ G x‖) := by
      field_simp
      rw [← sq_abs (G x)]
      ring
    have h3 : -(2 * (G x * fderiv ℝ G x x)) ≤ 2 * (|G x| * ‖x‖ * ‖fderiv ℝ G x‖) := by
      have : -(G x * fderiv ℝ G x x) ≤ |G x| * |fderiv ℝ G x x| := by
        rw [← abs_mul]; exact neg_le_abs _
      have h4 : |G x| * |fderiv ℝ G x x| ≤ |G x| * (‖fderiv ℝ G x‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      nlinarith
    show -(2 * (G x * fderiv ℝ G x x)) ≤ t * (G x ^ 2 * ‖x‖ ^ 2) + t⁻¹ * ‖fderiv ℝ G x‖ ^ 2
    linarith

theorem solve : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
    (∀ x, ∑ i, fderiv ℝ u x (EuclideanSpace.single i 1) i = 0) →
    (∫ x, ‖u x‖ ^ 2) ^ 2 ≤ C * (∫ x, ‖u x‖ ^ 2 * ‖x‖ ^ 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  intro n hn
  refine ⟨4 / n, fun u hu hc _ => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have hud : ∀ x, HasFDerivAt u (fderiv ℝ u x) x := fun x =>
    (hu1.differentiable (by norm_num) x).hasFDerivAt
  let G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun j x => u x j
  have hGs : ∀ j, ContDiff ℝ 1 (G j) := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hu1
  have hGc : ∀ j, HasCompactSupport (G j) := fun j =>
    hc.comp_left (g := fun w : EuclideanSpace ℝ (Fin n) => w j) (by simp)
  have hGd : ∀ j x, ‖fderiv ℝ (G j) x‖ ≤ ‖fderiv ℝ u x‖ := by
    intro j x
    have h := ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt).comp x (hud x)
    rw [show G j = (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ u from rfl, h.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
    calc ‖((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ u x)) v‖
        = ‖(fderiv ℝ u x v) j‖ := rfl
      _ ≤ ‖fderiv ℝ u x v‖ := coord_le _ j
      _ ≤ ‖fderiv ℝ u x‖ * ‖v‖ := (fderiv ℝ u x).le_opNorm v
  have huc : Continuous u := hu1.continuous
  have hu'c : Continuous (fderiv ℝ u) := hu1.continuous_fderiv (by norm_num)
  set S := ∫ x, ‖u x‖ ^ 2 with hS
  set A := ∫ x, ‖u x‖ ^ 2 * ‖x‖ ^ 2 with hA
  set B := ∫ x, ‖fderiv ℝ u x‖ ^ 2 with hB
  have hnorm : ∀ x, ‖u x‖ ^ 2 = ∑ j, G j x * G j x := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [G, Real.norm_eq_abs, sq_abs, sq]
  have hintG : ∀ j ∈ Finset.univ, Integrable (fun x => G j x * G j x) := fun j _ =>
    ((hGs j).continuous.mul (hGs j).continuous).integrable_of_hasCompactSupport
      ((hGc j).mul_right)
  have hintGx : ∀ j ∈ Finset.univ, Integrable (fun x : EuclideanSpace ℝ (Fin n) => G j x ^ 2 * ‖x‖ ^ 2) :=
    fun j _ => (((hGs j).continuous.pow 2).mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport
      (((hGc j).mono (fun x hx h0 => hx (by simp [h0]))))
  have hSsum : S = ∑ j, ∫ x, G j x * G j x := by
    rw [hS, ← integral_finset_sum _ hintG]
    congr 1; ext x; exact hnorm x
  have hAsum : A = ∑ j, ∫ x, G j x ^ 2 * ‖x‖ ^ 2 := by
    rw [hA, ← integral_finset_sum _ hintGx]
    congr 1; ext x
    rw [hnorm x, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hBint : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    (hu'c.norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv (𝕜 := ℝ)).mono (fun x hx h0 => hx (by simp [h0])))
  have hBj : ∀ j, ∫ x, ‖fderiv ℝ (G j) x‖ ^ 2 ≤ B := by
    intro j
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity) hBint
      (Filter.Eventually.of_forall fun x => ?_)
    have := hGd j x
    simp only
    gcongr
  have key : ∀ t : ℝ, 0 < t → n * S ≤ t * A + t⁻¹ * (n * B) := by
    intro t ht
    have h1 : ∀ j, (n : ℝ) * ∫ x, G j x * G j x ≤
        t * (∫ x, G j x ^ 2 * ‖x‖ ^ 2) + t⁻¹ * B := by
      intro j
      have := bound (G j) (hGs j) (hGc j) t ht
      have := hBj j
      have : t⁻¹ * ∫ x, ‖fderiv ℝ (G j) x‖ ^ 2 ≤ t⁻¹ * B := by gcongr
      linarith
    calc (n : ℝ) * S = ∑ j, (n : ℝ) * ∫ x, G j x * G j x := by rw [hSsum, Finset.mul_sum]
      _ ≤ ∑ j : Fin n, (t * (∫ x, G j x ^ 2 * ‖x‖ ^ 2) + t⁻¹ * B) := Finset.sum_le_sum (fun j _ => h1 j)
      _ = t * A + t⁻¹ * (n * B) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hAsum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hS0 : 0 ≤ S := integral_nonneg (fun x => by positivity)
  have hA0 : 0 ≤ A := integral_nonneg (fun x => by positivity)
  have hB0 : 0 ≤ B := integral_nonneg (fun x => by positivity)
  rcases hS0.lt_or_eq with hSp | hSz
  · rcases hA0.lt_or_eq with hAp | hAz
    · have h := key (n * S / (2 * A)) (by positivity)
      have e1 : n * S / (2 * A) * A = n * S / 2 := by field_simp
      have e2 : (n * S / (2 * A))⁻¹ * (n * B) = 2 * A * B / S := by
        field_simp
      rw [e1, e2] at h
      have h3 : n * S * S ≤ 4 * A * B := by
        have := mul_le_mul_of_nonneg_right h hSp.le
        rw [add_mul, div_mul_cancel₀ _ hSp.ne'] at this
        nlinarith
      rw [show 4 / (n : ℝ) * A * B = 4 * A * B / n by ring, le_div_iff₀ hn0]
      nlinarith
    · exfalso
      have h := key (2 * B / S + 1) (by positivity)
      rw [← hAz, mul_zero, zero_add] at h
      have ht : B < (2 * B / S + 1) * S := by
        rw [add_mul, div_mul_cancel₀ _ hSp.ne']; linarith
      have : (2 * B / S + 1)⁻¹ * (n * B) < n * S := by
        rw [inv_mul_lt_iff₀ (by positivity)]
        nlinarith
      linarith
  · rw [← hSz]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

end MO372057

theorem OMA.solution : type_of% @OMA.S_mo_372057.main := MO372057.solve
