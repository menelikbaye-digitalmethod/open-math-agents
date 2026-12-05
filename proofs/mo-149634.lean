import OMAStatements.S_mo_149634
import Mathlib

open MeasureTheory
open OMA.S_mo_149634

private theorem commonFiber {I X Y : Type} [Finite I] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] (p : I → Y → X) (hp : ∀ i, Measurable (p i))
    (x : X) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : ∀ i, ν.map (p i) = Measure.dirac x) : ∃ y, ∀ i, p i y = x := by
  have ha : ∀ i, ∀ᵐ y ∂ν, p i y = x := by
    intro i
    apply (MeasureTheory.ae_map_iff (hp i).aemeasurable (measurableSet_singleton x)).mp
    rw [hν i]
    exact (ae_dirac_iff (measurableSet_singleton x)).2 rfl
  have hall : ∀ᵐ y ∂ν, ∀ i, p i y = x := ae_all_iff.mpr ha
  exact hall.exists

theorem OMA.solution : type_of% @OMA.S_mo_149634.main := by
  constructor
  · intro I X Y _ _ _ _ p hp
    constructor
    · rintro ⟨s, hs, hsec⟩ μ hμ
      letI := hμ
      refine ⟨μ.map s, Measure.isProbabilityMeasure_map hs.aemeasurable, ?_⟩
      intro i
      rw [Measure.map_map (hp i) hs]
      have he : (p i ∘ s) = id := funext (hsec i)
      rw [he, Measure.map_id]
    · intro h x
      obtain ⟨ν, hν, heq⟩ := h (Measure.dirac x) inferInstance
      letI := hν
      exact commonFiber p hp x ν heq
  · intro G _ _ _ _
    letI : MeasurableSpace G := borel G
    letI : MeasurableSpace (G × G) := borel (G × G)
    letI : MeasurableSpace (G × G × G) := borel (G × G × G)
    letI : BorelSpace G := ⟨rfl⟩
    letI : BorelSpace (G × G) := ⟨rfl⟩
    letI : BorelSpace (G × G × G) := ⟨rfl⟩
    have hmaps : ∀ i, Measurable (fourMaps G i) := by
      intro ⟨a,b⟩
      cases a <;> cases b <;> apply Continuous.measurable <;> unfold fourMaps <;> simp only [Prod.fst, Prod.snd, Bool.false_eq_true, if_false, if_true] <;> fun_prop
    have hdr (x : G × G) : (Measure.dirac x).InnerRegular := by
      constructor
      intro U hU r hr
      by_cases hx : x ∈ U
      · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
        simpa [Measure.dirac_apply, hU, hx] using hr
      · simp [Measure.dirac_apply, hU, hx] at hr
    constructor
    · intro h x y
      obtain ⟨ν, hν, _, heq⟩ := h (Measure.dirac (x,y)) inferInstance (hdr (x,y))
      letI := hν
      obtain ⟨⟨a,b,c⟩, hf⟩ := commonFiber (fourMaps G) hmaps (x,y) ν heq
      have h1 := hf (false,false)
      have h2 := hf (true,false)
      have h3 := hf (false,true)
      simp only [fourMaps, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at h1 h2 h3
      rcases h1 with ⟨rfl,rfl⟩
      rcases h2 with ⟨hc,_⟩
      subst c
      have hxy := h3.2
      calc
        a * b = (a * b * a⁻¹) * a := by simp [mul_assoc]
        _ = b * a := by rw [hxy]
    · intro hcomm μ hμ hreg
      letI := hμ
      letI := hreg
      let s : G × G → G × G × G := fun p => (p.1,p.2,p.1)
      have hs : Continuous s := by fun_prop
      refine ⟨μ.map s, Measure.isProbabilityMeasure_map hs.measurable.aemeasurable,
        Measure.InnerRegular.map_of_continuous hs, ?_⟩
      intro i
      rw [Measure.map_map (hmaps i) hs.measurable]
      have he : (fourMaps G i ∘ s) = id := by
        funext p
        rcases p with ⟨x,y⟩
        rcases i with ⟨a,b⟩
        have hc : x * y * x⁻¹ = y := by rw [hcomm x y]; simp [mul_assoc]
        cases a <;> cases b <;> simp [fourMaps, s, hc]
      rw [he, Measure.map_id]