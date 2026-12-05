import OMAStatements.S_mo_96121
import Mathlib

open MeasureTheory OMA.S_mo_96121
open scoped NNReal

namespace OMA.P_mo_96121

lemma test_ae {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → X → ℝ) (y₀ u v : X) (C : ℝ)
    (hm : ∀ x, Measurable (f x)) (hb : ∀ x y, ‖f x y‖ ≤ C)
    (hs : ∀ y, f v y = f u y ^ 2) (ha : Agrees f μ y₀) :
    ∀ᵐ y ∂μ, f u y = f u y₀ := by
  let c := f u y₀
  have hu : Integrable (f u) μ :=
    Integrable.of_bound (hm u).aestronglyMeasurable C (Filter.Eventually.of_forall (hb u))
  have hv : Integrable (f v) μ :=
    Integrable.of_bound (hm v).aestronglyMeasurable C (Filter.Eventually.of_forall (hb v))
  have hpoly (y : X) : (f u y - c) ^ 2 = f v y - (2 * c) * f u y + c ^ 2 := by
    rw [hs]
    ring
  have hvsub : Integrable (fun y => f v y - (2 * c) * f u y) μ :=
    hv.sub (hu.const_mul _)
  have hconst : Integrable (fun _ : X => c ^ 2) μ := integrable_const _
  have hfull : Integrable (fun y => (f u y - c) ^ 2) μ :=
    (hvsub.add hconst).congr (Filter.Eventually.of_forall fun y => (hpoly y).symm)
  have hzero : (∫ y, (f u y - c) ^ 2 ∂μ) = 0 := by
    calc
      _ = ∫ y, f v y - (2 * c) * f u y + c ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hpoly)
      _ = 0 := by
        rw [integral_add hvsub hconst, integral_sub hv (hu.const_mul _), integral_const_mul,
          integral_const, ha v, ha u, hs y₀]
        simp [c]
        ring
  have hnonneg : 0 ≤ (fun y => (f u y - c) ^ 2) := fun y => sq_nonneg _
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnonneg hfull).mp hzero] with y hy
  have hz : (f u y - c) * (f u y - c) = 0 := by simpa only [pow_two, Pi.zero_apply] using hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

lemma identify {X ι : Type} [MeasurableSpace X] [Countable ι] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → X → ℝ) (y₀ : X) (C : ℝ) (u v : ι → X)
    (hm : ∀ x, Measurable (f x)) (hb : ∀ x y, ‖f x y‖ ≤ C)
    (hs : ∀ i y, f (v i) y = f (u i) y ^ 2)
    (hsep : ∀ y, (∀ i, f (u i) y = f (u i) y₀) → y = y₀)
    (ha : Agrees f μ y₀) : μ = Measure.dirac y₀ := by
  have h : ∀ᵐ y ∂μ, ∀ i, f (u i) y = f (u i) y₀ :=
    ae_all_iff.mpr fun i => test_ae μ f y₀ (u i) (v i) C hm hb (hs i) ha
  have hpoint : (id : X → X) =ᵐ[μ] (fun _ => y₀) := h.mono hsep
  calc
    μ = Measure.map id μ := Measure.map_id.symm
    _ = Measure.map (fun _ => y₀) μ := Measure.map_congr hpoint
    _ = _ := by simp [Measure.map_const]

lemma min_le {n : ℕ} (x y : Orthant n) (i : Fin (n + 1)) :
    minProduct x y ≤ x i * y i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma le_min {n : ℕ} (x y : Orthant n) (b : ℝ≥0) (h : ∀ i, b ≤ x i * y i) :
    b ≤ minProduct x y :=
  Finset.le_inf' _ _ fun i _ => h i

lemma min_attain {n : ℕ} (x y : Orthant n) : ∃ i, minProduct x y = x i * y i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => x i * y i)
  exact ⟨i, hi⟩

lemma minTest_measurable {n : ℕ} (x : Orthant n) : Measurable (minTest x) := by
  have hc' (i : Fin (n + 1)) : Continuous (fun y : Orthant n => x i * y i) :=
    continuous_const.mul (continuous_apply i)
  have hc : Continuous (minProduct x) := by
    unfold minProduct
    exact Continuous.finset_inf'_apply _ fun i _ => hc' i
  exact (Real.continuous_exp.comp (NNReal.continuous_coe.comp hc).neg).measurable

lemma minTest_bound {n : ℕ} (x y : Orthant n) : ‖minTest x y‖ ≤ 1 := by
  rw [minTest, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr NNReal.zero_le_coe

lemma minTest_square {n : ℕ} (x y : Orthant n) :
    minTest (fun i => 2 * x i) y = minTest x y ^ 2 := by
  have h : minProduct (fun i => 2 * x i) y = 2 * minProduct x y := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := min_attain x y
      simpa only [hi, mul_assoc] using min_le (fun j => 2 * x j) y i
    · apply le_min
      intro i
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (min_le x y i) (by positivity)
  simp only [minTest, h, NNReal.coe_mul, NNReal.coe_ofNat]
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num

lemma minTest_eq_iff {n : ℕ} (x y z : Orthant n) :
    minTest x y = minTest x z ↔ minProduct x y = minProduct x z := by
  simp [minTest]

noncomputable def probe {n : ℕ} (y₀ : Orthant n) (i : Fin (n + 1)) : Orthant n :=
  fun j => if j = i then 1 / y₀ j else 2 / y₀ j

lemma probe_separates {n : ℕ} (y₀ : Orthant n) (hy₀ : ∀ i, 0 < y₀ i) (y : Orthant n)
    (h : ∀ i, minTest (probe y₀ i) y = minTest (probe y₀ i) y₀) : y = y₀ := by
  have htarget (i : Fin (n + 1)) : minProduct (probe y₀ i) y₀ = 1 := by
    apply le_antisymm
    · simpa [probe, (hy₀ i).ne'] using min_le (probe y₀ i) y₀ i
    · apply le_min
      intro j
      by_cases hji : j = i
      · subst j
        simp [probe, inv_mul_cancel₀ (hy₀ i).ne']
      · simp [probe, hji, (hy₀ j).ne']
  have heq (i : Fin (n + 1)) : minProduct (probe y₀ i) y = 1 :=
    ((minTest_eq_iff _ _ _).mp (h i)).trans (htarget i)
  have hratio (i : Fin (n + 1)) : 1 ≤ y i / y₀ i := by
    have hle := min_le (probe y₀ i) y i
    rw [heq] at hle
    rw [div_eq_mul_inv, mul_comm]
    simpa [probe] using hle
  funext i
  obtain ⟨j, hj⟩ := min_attain (probe y₀ i) y
  rw [heq] at hj
  by_cases hji : j = i
  · subst j
    have hy : 1 = y i / y₀ i := by
      rw [div_eq_mul_inv, mul_comm (y i)]
      simpa [probe] using hj
    exact (div_eq_iff (hy₀ i).ne').mp hy.symm |>.trans (one_mul _)
  · have hge : (2 : ℝ≥0) ≤ probe y₀ i j * y j := by
      simp only [probe, if_neg hji, div_mul_eq_mul_div]
      simpa only [mul_one, mul_div_assoc] using mul_le_mul_of_nonneg_left (hratio j) (by positivity)
    rw [← hj] at hge
    norm_num at hge

lemma boundary_test {n : ℕ} (x y : Orthant n) (h : ∃ i, y i = 0) : minTest x y = 1 := by
  obtain ⟨i, hi⟩ := h
  have hz : minProduct x y = 0 := by
    have hle := min_le x y i
    rw [hi, mul_zero] at hle
    exact le_antisymm hle bot_le
  simp [minTest, hz]

lemma min_example (n : ℕ) (μ : Measure (Orthant n)) [IsProbabilityMeasure μ] (y₀ : Orthant n) :
    ((∀ i, 0 < y₀ i) → (Agrees minTest μ y₀ ↔ μ = Measure.dirac y₀)) ∧
    ((∃ i, y₀ i = 0) → (Agrees minTest μ y₀ ↔ ∀ᵐ y ∂μ, ∃ i, y i = 0)) := by
  constructor
  · intro hy
    constructor
    · apply identify μ minTest y₀ 1 (probe y₀) (fun i j => 2 * probe y₀ i j)
      · exact minTest_measurable
      · exact minTest_bound
      · exact fun i => minTest_square (probe y₀ i)
      · exact probe_separates y₀ hy
    · rintro rfl x
      exact integral_dirac _ _
  · intro hy
    constructor
    · intro ha
      have he := test_ae μ minTest y₀ (fun _ => 1) (fun _ => 2) 1
        minTest_measurable minTest_bound (by
          intro y
          simpa using minTest_square (fun _ => 1) y) ha
      filter_upwards [he] with y hy'
      have hq : minProduct (fun _ => 1) y = minProduct (fun _ => 1) y₀ :=
        (minTest_eq_iff _ _ _).mp hy'
      obtain ⟨i, hi⟩ := min_attain (fun _ => 1) y
      obtain ⟨j, hj⟩ := hy
      have hle := min_le (fun _ => 1) y₀ j
      simp only [one_mul, hj] at hle
      refine ⟨i, le_antisymm ?_ bot_le⟩
      simpa only [hi, one_mul] using hq.le.trans hle
    · intro ha x
      rw [boundary_test x y₀ hy, integral_congr_ae (ha.mono fun y h => boundary_test x y h)]
      simp

end OMA.P_mo_96121

open OMA.P_mo_96121

theorem OMA.solution : type_of% @OMA.S_mo_96121.main := by
  exact ⟨fun X ι _ _ μ _ f y₀ C u v => identify (ι := ι) μ f y₀ C u v, min_example⟩
