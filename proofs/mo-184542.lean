import OMAStatements.S_mo_184542
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators ENNReal
open MeasureTheory

namespace OMA.S_mo_184542

private lemma entropy_bounds {n : ℕ} (p : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hSum : (∑ i, p i) = 1) :
    0 ≤ entropyDeficit p ∧ entropyDeficit p ≤ purityDeficit p := by
  let d : ℝ := n + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hlog (i : Fin (n + 1)) :
      p i * Real.log (d * p i) = p i * Real.log d + p i * Real.log (p i) := by
    by_cases h : p i = 0
    · simp [h]
    · rw [Real.log_mul hd.ne' h, mul_add]
  have hEntropy : (∑ i, p i * Real.log (d * p i)) = entropyDeficit p := by
    simp only [hlog, Finset.sum_add_distrib, ← Finset.sum_mul, hSum, one_mul, entropyDeficit, d]
  have hlow (i : Fin (n + 1)) : p i - 1 / d ≤ p i * Real.log (d * p i) := by
    by_cases h : p i = 0
    · simp [h, hd.le]
    have h' : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm h)
    have hpos : 0 < d * p i := mul_pos hd h'
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hh
    have hmul := mul_le_mul_of_nonneg_left hh (hp i)
    rw [mul_sub, mul_neg, mul_one] at hmul
    have hcancel : p i * (d * p i)⁻¹ = 1 / d := by
      field_simp
    rw [hcancel] at hmul
    linarith
  have hhigh (i : Fin (n + 1)) : p i * Real.log (d * p i) ≤ d * (p i)^2 - p i := by
    by_cases h : p i = 0
    · simp [h]
    have h' : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm h)
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (mul_pos hd h')) (hp i)
    calc
      _ ≤ p i * (d * p i - 1) := hmul
      _ = _ := by ring
  have hL : (∑ i : Fin (n + 1), (p i - 1 / d)) = 0 := by
    rw [Finset.sum_sub_distrib, hSum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change 1 - d * (1 / d) = 0
    field_simp
    ring
  have hU : (∑ i : Fin (n + 1), (d * (p i)^2 - p i)) = purityDeficit p := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hSum]
    rfl
  rw [← hEntropy]
  constructor
  · rw [← hL]
    exact Finset.sum_le_sum (fun i _ => hlow i)
  · rw [← hU]
    exact Finset.sum_le_sum (fun i _ => hhigh i)

private lemma tilt_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Ω → ℝ) (β : ℝ)
    (hE : Measurable E) (h0 : ∀ x, 0 ≤ E x) (h1 : ∀ x, E x ≤ 1) (hβ : 0 ≤ β) :
    let w := gibbsWeight E β
    let Z := ∫⁻ x, w x ∂μ
    gibbsTilt μ E β Set.univ = 1 ∧
      (∀ x, Z⁻¹ * w x ≤ ENNReal.ofReal (Real.exp β)) := by
  dsimp only
  let w := gibbsWeight E β
  let Z := ∫⁻ x, w x ∂μ
  have hw : Measurable w := by
    unfold w gibbsWeight
    fun_prop
  have lower (x : Ω) : ENNReal.ofReal (Real.exp (-β)) ≤ w x := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr (h1 x))]
  have upper (x : Ω) : w x ≤ 1 := by
    unfold w gibbsWeight
    rw [← ENNReal.ofReal_one, ← Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (h0 x)))
  have hlo : ENNReal.ofReal (Real.exp (-β)) ≤ Z := by
    have hh := lintegral_mono (μ := μ) lower
    simpa [Z] using hh
  have hhi : Z ≤ 1 := by
    have hh := lintegral_mono (μ := μ) upper
    simpa [Z] using hh
  have hZ₀ : Z ≠ 0 := ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hlo).ne'
  have hZtop : Z ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hhi
  change gibbsTilt μ E β Set.univ = 1 ∧ (∀ x, Z⁻¹ * w x ≤ ENNReal.ofReal (Real.exp β))
  constructor
  · rw [gibbsTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, Z⁻¹ * w x ∂μ) = 1
    rw [lintegral_const_mul _ hw, ENNReal.inv_mul_cancel hZ₀ hZtop]
  · intro x
    calc
      Z⁻¹ * w x ≤ Z⁻¹ * 1 := by gcongr; exact upper x
      _ ≤ (ENNReal.ofReal (Real.exp (-β)))⁻¹ := by simpa using ENNReal.inv_le_inv.mpr hlo
      _ = ENNReal.ofReal (Real.exp β) := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]

private lemma tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (p : Ω → Fin (n + 1) → ℝ) (E : Ω → ℝ) (β : ℝ)
    (hMp : ∀ i, Measurable (fun x => p x i))
    (hp : ∀ x i, 0 ≤ p x i) (hSum : ∀ x, (∑ i, p x i) = 1)
    (hE : Measurable E) (h₀ : ∀ x, 0 ≤ E x) (h₁ : ∀ x, E x ≤ 1) (hβ : 0 ≤ β) :
    gibbsTilt μ E β Set.univ = 1 ∧
    ∀ t : ℝ≥0∞,
      t * gibbsTilt μ E β {x | t ≤ ENNReal.ofReal (entropyDeficit (p x))} ≤
        ENNReal.ofReal (Real.exp β) *
          ∫⁻ x, ENNReal.ofReal (purityDeficit (p x)) ∂μ := by
  obtain ⟨hone, hweight⟩ := tilt_bounds μ E β hE h₀ h₁ hβ
  let F := fun x => ENNReal.ofReal (entropyDeficit (p x))
  let G := fun x => ENNReal.ofReal (purityDeficit (p x))
  let w := fun x => (∫⁻ y, gibbsWeight E β y ∂μ)⁻¹ * gibbsWeight E β x
  have hF : Measurable F := by
    unfold F entropyDeficit
    exact (measurable_const.add (Finset.measurable_sum _ fun i _ =>
      (hMp i).mul (Real.measurable_log.comp (hMp i)))).ennreal_ofReal
  have hG : Measurable G := by
    unfold G purityDeficit
    fun_prop
  have hw : Measurable w := by
    unfold w gibbsWeight
    fun_prop
  refine ⟨hone, fun t => ?_⟩
  calc
    t * (μ.withDensity w) {x | t ≤ F x} ≤ ∫⁻ x, F x ∂(μ.withDensity w) :=
      mul_meas_ge_le_lintegral hF t
    _ ≤ ∫⁻ x, G x ∂(μ.withDensity w) := lintegral_mono (fun x =>
      ENNReal.ofReal_le_ofReal (entropy_bounds (p x) (hp x) (hSum x)).2)
    _ = ∫⁻ x, w x * G x ∂μ := lintegral_withDensity_eq_lintegral_mul μ hw hG
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp β) * G x ∂μ :=
      lintegral_mono (fun x => by gcongr; exact hweight x)
    _ = _ := lintegral_const_mul _ hG

private lemma canonical_gap (β : ℝ) (hβ : 0 < β) :
    Real.binEntropy (1 / (1 + Real.exp β)) < Real.log 2 := by
  apply Real.binEntropy_lt_log_two.mpr
  have h : 1 < Real.exp β := by simpa using Real.exp_lt_exp.mpr hβ
  have h' : (1 : ℝ) / (1 + Real.exp β) < 2⁻¹ := by
    rw [← one_div (2 : ℝ)]
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith
  exact h'.ne

end OMA.S_mo_184542

theorem OMA.solution : type_of% @OMA.S_mo_184542.main := by
  refine ⟨?_, ?_, OMA.S_mo_184542.canonical_gap⟩
  · intro n p
    exact OMA.S_mo_184542.entropy_bounds p
  · intro Ω _ μ _ n p E β
    exact OMA.S_mo_184542.tail μ p E β
