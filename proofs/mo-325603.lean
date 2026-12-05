import OMAStatements.S_mo_325603
import Mathlib

namespace OMA.W250d

open MeasureTheory OMA.S_mo_325603

def tens {ι κ : Type} (x : ι → ℝ) (y : κ → ℝ) : ι × κ → ℝ := fun ij => x ij.1 * y ij.2

def L1 {ι κ : Type} (y : κ → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι × κ → ℝ) where
  toFun x := tens x y
  map_add' a b := by funext ij; simp [tens]; ring
  map_smul' c a := by funext ij; simp [tens]; ring

def L2 {ι κ : Type} (x : ι → ℝ) : (κ → ℝ) →ₗ[ℝ] (ι × κ → ℝ) where
  toFun y := tens x y
  map_add' a b := by funext ij; simp [tens]; ring
  map_smul' c a := by funext ij; simp [tens]; ring

theorem sign_of_mem (r : ℝ) (hr : r ∈ ({-1, 1} : Set ℝ)) : signValue (decide (r = 1)) = r := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl <;> norm_num [signValue]

theorem cube {α : Type} [Fintype α] (x : α → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    x ∈ convexHull ℝ (Set.univ.pi fun _ : α => ({-1, 1} : Set ℝ)) := by
  rw [convexHull_pi]
  intro i _
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  exact abs_le.1 (hx i)

theorem tens_mem {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    tens x y ∈ convexHull ℝ (signProducts ι κ) := by
  have step1 : ∀ a ∈ (Set.univ.pi fun _ : ι => ({-1, 1} : Set ℝ)),
      tens a y ∈ convexHull ℝ (signProducts ι κ) := by
    intro a ha
    have hy' := cube y hy
    have : L2 a y ∈ (L2 a) '' convexHull ℝ (Set.univ.pi fun _ : κ => ({-1, 1} : Set ℝ)) :=
      ⟨y, hy', rfl⟩
    rw [LinearMap.image_convexHull] at this
    refine convexHull_mono ?_ this
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨(fun i => decide (a i = 1), fun j => decide (b j = 1)), ?_⟩
    funext ij
    show signValue (decide (a ij.1 = 1)) * signValue (decide (b ij.2 = 1)) = a ij.1 * b ij.2
    rw [sign_of_mem _ (ha ij.1 (Set.mem_univ _)), sign_of_mem _ (hb ij.2 (Set.mem_univ _))]
  have hx' := cube x hx
  have : L1 y x ∈ (L1 y) '' convexHull ℝ (Set.univ.pi fun _ : ι => ({-1, 1} : Set ℝ)) :=
    ⟨x, hx', rfl⟩
  rw [LinearMap.image_convexHull] at this
  refine convexHull_min ?_ (convex_convexHull ℝ _) this
  rintro _ ⟨a, ha, rfl⟩
  exact step1 a ha

theorem fin_P (ι κ : Type) [Fintype ι] [Fintype κ] : (signProducts ι κ).Finite :=
  Set.finite_range _

theorem forward {ι κ : Type} [Fintype ι] [Fintype κ] (C : ι × κ → ℝ) (Ω : Type)
    (_m : MeasurableSpace Ω) (μ : Measure Ω) (hμ : IsProbabilityMeasure μ)
    (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i ω, |X i ω| ≤ 1) (hY : ∀ j ω, |Y j ω| ≤ 1)
    (hC : ∀ i j, C (i, j) = ∫ ω, X i ω * Y j ω ∂μ) :
    C ∈ convexHull ℝ (signProducts ι κ) := by
  let F : Ω → (ι × κ → ℝ) := fun ω => tens (fun i => X i ω) (fun j => Y j ω)
  have hFm : Measurable F := measurable_pi_lambda _ fun ij => (hXm ij.1).mul (hYm ij.2)
  have hFi : Integrable F μ := by
    refine Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun ij => ?_
    show ‖X ij.1 ω * Y ij.2 ω‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (hX _ _) (abs_nonneg _) (hY _ _)
  have hCF : C = ∫ ω, F ω ∂μ := by
    funext ij
    have h : ∫ ω, (ContinuousLinearMap.proj ij : (ι × κ → ℝ) →L[ℝ] ℝ) (F ω) ∂μ =
        (ContinuousLinearMap.proj ij : (ι × κ → ℝ) →L[ℝ] ℝ) (∫ ω, F ω ∂μ) :=
      ContinuousLinearMap.integral_comp_comm _ hFi
    rw [hC ij.1 ij.2]
    exact h
  rw [hCF]
  exact Convex.integral_mem (convex_convexHull ℝ _) ((fin_P ι κ).isClosed_convexHull (𝕜 := ℝ))
    (ae_of_all _ fun ω => tens_mem _ _ (fun i => hX i ω) (fun j => hY j ω)) hFi

theorem backward {ι κ : Type} [Fintype ι] [Fintype κ] (C : ι × κ → ℝ)
    (hC : C ∈ convexHull ℝ (signProducts ι κ)) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ j, Measurable (Y j)) ∧
      (∀ i ω, |X i ω| ≤ 1) ∧ (∀ j ω, |Y j ω| ≤ 1) ∧
      ∀ i j, C (i, j) = ∫ ω, X i ω * Y j ω ∂μ := by
  classical
  rw [convexHull_eq] at hC
  obtain ⟨α, t, w, z, hw0, hw1, hz, hcm⟩ := hC
  choose g hg using hz
  let A := (ι → Bool) × (κ → Bool)
  let gg : α → A := fun i => if h : i ∈ t then g i h else (fun _ => true, fun _ => true)
  have hgg : ∀ i ∈ t, (fun ij : ι × κ => signValue ((gg i).1 ij.1) * signValue ((gg i).2 ij.2))
      = z i := by
    intro i hi
    simp only [gg, dif_pos hi]
    exact hg i hi
  let μ : Measure A := ∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac (gg i)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]
  refine ⟨A, inferInstance, μ, hμ, fun i ω => signValue (ω.1 i), fun j ω => signValue (ω.2 j),
    fun i => measurable_of_countable _, fun j => measurable_of_countable _, ?_, ?_, ?_⟩
  · intro i ω; simp only [signValue]; split_ifs <;> norm_num
  · intro j ω; simp only [signValue]; split_ifs <;> norm_num
  · intro i j
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    simp only [μ]
    rw [integral_finsetSum_measure (fun _ _ => Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ENNReal.toReal_ofReal (hw0 a ha), ← hgg a ha]

end OMA.W250d

theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  intro ι κ _ _ C
  constructor
  · rintro ⟨Ω, m, μ, hμ, X, Y, hXm, hYm, hX, hY, hC⟩
    exact OMA.W250d.forward C Ω m μ hμ X Y hXm hYm hX hY hC
  · exact OMA.W250d.backward C
