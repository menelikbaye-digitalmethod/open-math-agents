import OMAStatements.S_mo_442858
import Mathlib

namespace OMA.MO442858

open MeasureTheory Set

/-- Two reals are related when they differ by a rational. -/
def rel : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv := ⟨fun x => ⟨0, by simp⟩, fun ⟨q, hq⟩ => ⟨-q, by push_cast; linarith⟩,
    fun ⟨q, hq⟩ ⟨q', hq'⟩ => ⟨q + q', by push_cast; linarith⟩⟩

/-- A representative in `[0,1)` of the class of `x` modulo the rationals. -/
noncomputable def rep (x : ℝ) : ℝ := Int.fract (Quotient.out (Quotient.mk rel x))

lemma rep_sub (x : ℝ) : ∃ q : ℚ, x - rep x = q := by
  have h : rel.r (Quotient.out (Quotient.mk rel x)) x := Quotient.mk_out (s := rel) x
  obtain ⟨q, hq⟩ := h
  refine ⟨-q + ⌊Quotient.out (Quotient.mk rel x)⌋, ?_⟩
  have h2 := Int.self_sub_floor (Quotient.out (Quotient.mk rel x))
  unfold rep
  push_cast
  linarith

lemma rep_eq {x y : ℝ} (h : ∃ q : ℚ, x - y = q) : rep x = rep y := by
  have h1 : Quotient.mk rel x = Quotient.mk rel y := Quotient.sound h
  unfold rep
  rw [h1]

/-- The Vitali set. -/
def V : Set ℝ := range rep

lemma V_sub : V ⊆ Icc (0 : ℝ) 1 := by
  rintro _ ⟨x, rfl⟩
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

lemma V_cover (x : ℝ) : ∃ q : ℚ, x - q ∈ V := by
  obtain ⟨q, hq⟩ := rep_sub x
  exact ⟨q, ⟨x, by linarith⟩⟩

lemma V_inj {v w : ℝ} (hv : v ∈ V) (hw : w ∈ V) (h : ∃ q : ℚ, v - w = q) : v = w := by
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  have h1 : rep (rep a) = rep a := by
    obtain ⟨q, hq⟩ := rep_sub a
    exact rep_eq ⟨-q, by push_cast; linarith⟩
  have h2 : rep (rep b) = rep b := by
    obtain ⟨q, hq⟩ := rep_sub b
    exact rep_eq ⟨-q, by push_cast; linarith⟩
  rw [← h1, ← h2]
  exact rep_eq h

lemma V_pos : volume V ≠ 0 := by
  intro h0
  have hcov : (univ : Set ℝ) ⊆ ⋃ q : ℚ, (fun x : ℝ => x + (-(q : ℝ))) ⁻¹' V := by
    intro x _
    obtain ⟨q, hq⟩ := V_cover x
    exact mem_iUnion.2 ⟨q, by simpa [sub_eq_add_neg] using hq⟩
  have h1 : volume (univ : Set ℝ) ≤ ∑' q : ℚ, volume ((fun x : ℝ => x + (-(q : ℝ))) ⁻¹' V) :=
    (measure_mono hcov).trans (measure_iUnion_le _)
  simp only [measure_preimage_add_right, h0, tsum_zero] at h1
  simp at h1

lemma null_of_sub {G : Set ℝ} (hG : MeasurableSet G) (hGV : G ⊆ V) : volume G = 0 := by
  by_contra hne
  let T : ℕ → Set ℝ := fun n => (fun x : ℝ => x + (-(1 / ((n : ℝ) + 1)))) ⁻¹' G
  have hmeas : ∀ n, MeasurableSet (T n) := fun n => (measurable_add_const _) hG
  have hdisj : Pairwise (Function.onFun Disjoint T) := by
    intro n k hnk
    rw [Function.onFun, Set.disjoint_left]
    intro x hxn hxk
    have h1 : x + (-(1 / ((n : ℝ) + 1))) ∈ V := hGV hxn
    have h2 : x + (-(1 / ((k : ℝ) + 1))) ∈ V := hGV hxk
    have h4 : x + (-(1 / ((n : ℝ) + 1))) = x + (-(1 / ((k : ℝ) + 1))) :=
      V_inj h1 h2 ⟨1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1), by push_cast; ring⟩
    have h3 : (1 : ℝ) / ((n : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by linarith
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp at h3
    exact hnk (by exact_mod_cast (by linarith : (n : ℝ) = k))
  have hsub : (⋃ n, T n) ⊆ Icc (0 : ℝ) 2 := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    have h0 : x + (-(1 / ((n : ℝ) + 1))) ∈ Icc (0 : ℝ) 1 := V_sub (hGV hn)
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor <;> linarith [h0.1, h0.2]
  have h1 : volume (⋃ n, T n) = ∑' n, volume (T n) := measure_iUnion hdisj hmeas
  have h2 : ∀ n, volume (T n) = volume G := fun n => measure_preimage_add_right volume _ G
  simp only [h2] at h1
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at h1
  have h3 : volume (⋃ n, T n) ≤ volume (Icc (0 : ℝ) 2) := measure_mono hsub
  rw [h1, Real.volume_Icc] at h3
  simp at h3

/-- The metric space of the counterexample: the Vitali set together with the rationals. -/
def X : Set ℝ := V ∪ range ((↑) : ℚ → ℝ)

/-- Lebesgue measure restricted to the unit interval. -/
noncomputable def ν : Measure ℝ := volume.restrict (Icc 0 1)

/-- The trace on `X` of the outer measure of `ν`. -/
noncomputable def m : OuterMeasure X := OuterMeasure.comap Subtype.val ν.toOuterMeasure

lemma m_apply (t : Set X) : m t = ν (Subtype.val '' t) := by
  simp [m, OuterMeasure.comap_apply]

lemma m_carath : (inferInstance : MeasurableSpace X) ≤ m.caratheodory := by
  intro s hs
  obtain ⟨B, hB, rfl⟩ := hs
  rw [OuterMeasure.isCaratheodory_iff]
  intro t
  simp only [m_apply]
  rw [image_inter_preimage, image_sdiff_preimage]
  exact (measure_inter_add_sdiff _ hB).symm

/-- The trace measure on `X`. -/
noncomputable def μ : Measure X := m.toMeasure m_carath

lemma μ_apply {s : Set X} (hs : MeasurableSet s) : μ s = ν (Subtype.val '' s) := by
  rw [μ, toMeasure_apply _ _ hs, m_apply]

instance : IsFiniteMeasure μ :=
  ⟨by
    rw [μ_apply MeasurableSet.univ]
    exact lt_of_le_of_lt (measure_mono (subset_univ _)) (by simp [ν])⟩

end OMA.MO442858

open MeasureTheory Set OMA.MO442858 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442858.main) := by
  intro h
  have key := h X μ ℝ Subtype.val isometry_subtype_coe (by
    have h1 : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    refine Dense.mono ?_ h1
    rw [Subtype.range_coe]
    exact subset_union_right)
  have hempty : (Subtype.val : X → ℝ) ⁻¹' (range (Subtype.val : X → ℝ))ᶜ = ∅ := by
    ext x
    simp
  obtain ⟨E, hE, hsub, hμ⟩ : ∃ E : Set ℝ, MeasurableSet E ∧
      (range (Subtype.val : X → ℝ))ᶜ ⊆ E ∧ μ (Subtype.val ⁻¹' E) = 0 := by
    rcases key with h1 | h2
    · obtain ⟨E, hE, hBE, hμ⟩ := h1 (range (Subtype.val : X → ℝ))ᶜ (by
        rw [hempty]
        exact MeasurableSet.empty)
      refine ⟨E, hE, hBE, ?_⟩
      rw [hμ, hempty]
      simp
    · exact h2
  rw [Subtype.range_coe] at hsub
  rw [μ_apply (measurable_subtype_coe hE), Subtype.image_preimage_coe] at hμ
  have hEc : volume Eᶜ = 0 := by
    have hG : volume (Eᶜ \ range ((↑) : ℚ → ℝ)) = 0 :=
      null_of_sub (hE.compl.diff (countable_range _).measurableSet) (by
        rintro x ⟨hx1, hx2⟩
        have hxX : x ∈ X := by
          by_contra hx
          exact hx1 (hsub hx)
        rcases hxX with hv | hq
        · exact hv
        · exact absurd hq hx2)
    have hQ : volume (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _
    have hcov : Eᶜ ⊆ (Eᶜ \ range ((↑) : ℚ → ℝ)) ∪ range ((↑) : ℚ → ℝ) := by
      intro x hx
      by_cases hq : x ∈ range ((↑) : ℚ → ℝ)
      · exact Or.inr hq
      · exact Or.inl ⟨hx, hq⟩
    exact le_antisymm ((measure_mono hcov).trans ((measure_union_le _ _).trans
      (by rw [hG, hQ]; simp))) bot_le
  have hνEc : ν Eᶜ = 0 :=
    le_antisymm ((Measure.le_iff'.1 Measure.restrict_le_self Eᶜ).trans hEc.le) bot_le
  have hV0 : ν V = 0 := by
    have hcov : V ⊆ (X ∩ E) ∪ Eᶜ := by
      intro x hx
      by_cases hxE : x ∈ E
      · exact Or.inl ⟨Or.inl hx, hxE⟩
      · exact Or.inr hxE
    exact le_antisymm ((measure_mono hcov).trans ((measure_union_le _ _).trans
      (by rw [hμ, hνEc]; simp))) bot_le
  have hVol : volume V = 0 := by
    rw [ν, Measure.restrict_apply' measurableSet_Icc, inter_eq_left.2 V_sub] at hV0
    exact hV0
  exact V_pos hVol
