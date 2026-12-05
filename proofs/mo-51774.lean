import OMAStatements.S_mo_51774
import Mathlib
open Polynomial Filter MeasureTheory OMA.S_mo_51774
open scoped Topology

private lemma reflected (p : ℂ[X]) (h : ∀ k, (p.coeff k).im = 0) (f : ℂ → ℝ) :
    zeroAverage p f = zeroAverage p (f ∘ starRingEnd ℂ) := by
  have hp : p.map (starRingEnd ℂ) = p := by
    ext k
    rw [coeff_map]
    apply Complex.ext <;> simp [h]
  have hr := ((IsAlgClosed.splits p).roots_map (starRingEnd ℂ)).symm
  rw [hp] at hr
  unfold zeroAverage
  rw [← Multiset.map_map, hr]

theorem OMA.solution : type_of% @OMA.S_mo_51774.main := by
  intro p μ _ _ lim asym
  obtain ⟨f,hf,⟨C,hC⟩,hne⟩ := asym
  have hg : Continuous (f ∘ starRingEnd ℂ) := hf.comp Complex.continuous_conj
  have hd := (lim f hf ⟨C,hC⟩).sub (lim _ hg ⟨C,fun z => hC _⟩)
  filter_upwards [hd.eventually_ne (sub_ne_zero.mpr hne)] with n hn
  by_contra! hall
  exact hn (sub_eq_zero.mpr (reflected _ hall _))
