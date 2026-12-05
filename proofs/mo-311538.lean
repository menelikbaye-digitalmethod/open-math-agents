import OMAStatements.S_mo_311538
import Mathlib

open MeasureTheory Set
open OMA.S_mo_311538

private theorem perimeter_congr_open {n : ℕ} {A B V : Set (Space n)}
    (hV : IsOpen V) (hAB : ∀ x ∈ V, x ∈ A ↔ x ∈ B) :
    openPerimeter A V = openPerimeter B V := by
  have hflux : ∀ φ : Space n → Space n,
      (∫ x in V, A.indicator (divergence φ) x) =
      (∫ x in V, B.indicator (divergence φ) x) := by
    intro φ
    apply setIntegral_congr_fun hV.measurableSet
    intro x hx
    classical
    by_cases h : x ∈ A
    · simp [Set.indicator_of_mem, h, (hAB x hx).mp h]
    · have h' : x ∉ B := fun hb => h ((hAB x hx).mpr hb)
      simp [Set.indicator_of_notMem, h, h']
  simp only [openPerimeter, hflux]

theorem OMA.solution : type_of% @OMA.S_mo_311538.main := by
  intro n U A μ hU hA hmin B ν hB hpert
  obtain ⟨K, hK, hKU, hab⟩ := hpert
  have hV : IsOpen (U \ K) := hU.sdiff hK.isClosed
  have hVU : U \ K ⊆ U := fun _ hx => hx.1
  have hagree : ∀ x ∈ U \ K, x ∈ A ↔ x ∈ B := by
    classical
    intro x hx
    constructor
    · intro ha
      by_contra hb
      exact hx.2 (hab (Or.inl ⟨ha, hb⟩))
    · intro hb
      by_contra ha
      exact hx.2 (hab (Or.inr ⟨hb, ha⟩))
  have hout : μ (U \ K) = ν (U \ K) :=
    (hA.2.2 _ hV hVU).trans ((perimeter_congr_open hV hagree).trans (hB.2.2 _ hV hVU).symm)
  have hsplitμ := measure_inter_add_sdiff (μ := μ) U hK.isClosed.measurableSet
  have hsplitν := measure_inter_add_sdiff (μ := ν) U hK.isClosed.measurableSet
  rw [inter_eq_right.mpr hKU] at hsplitμ hsplitν
  rw [← hsplitμ, ← hsplitν, hout]
  exact add_le_add (hmin K B ν hK hKU hB hab) le_rfl
