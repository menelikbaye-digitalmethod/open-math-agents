import OMAStatements.S_mo_330454
import Mathlib

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330454.main) := by
  classical
  intro h
  let X := ℝ × Bool
  let m : MeasurableSpace X := MeasurableSpace.comap Prod.snd ⊤
  let p : X := (0, true)
  let q : X := (1, true)
  let μ : Measure X := Measure.dirac p
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac p))
  have hm := h X m μ {p}
  obtain ⟨t, hsub, ht, he⟩ := hm.exists_measurable_superset_ae_eq
  obtain ⟨u, huSub, hu, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have same (s : Set X) (hs : MeasurableSet s) : p ∈ s ↔ q ∈ s := by
    obtain ⟨v, _, rfl⟩ := hs
    rfl
  have hpu : p ∉ u := by
    intro hp
    rw [show μ u = _ from Measure.dirac_apply' p hu, Set.indicator_of_mem hp] at hzero
    simp at hzero
  have hqu : q ∉ u := fun hq => hpu ((same u hu).mpr hq)
  have hqt : q ∈ t := (same t ht).mp (hsub (mem_singleton p))
  apply hqu
  apply huSub
  change ¬ ((q ∈ t) = (q ∈ ({p} : Set X)))
  intro bad
  have hqp : q = p := bad.mp hqt
  exact one_ne_zero (show (1 : ℝ) = 0 from congrArg Prod.fst hqp)
