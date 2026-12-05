import OMAStatements.S_mo_54048
import Mathlib

open MeasureTheory OMA.S_mo_54048
theorem OMA.solution : type_of% @OMA.S_mo_54048.main := fun Ω _ C hC => by
  classical
  have dir (x : Ω) : feasible C (.dirac x) := ⟨inferInstance, fun p hp => by
    obtain ⟨ha, hb⟩ := hC p hp
    by_cases hx : x ∈ p.1 <;> by_cases hy : x ∈ p.2 <;> simp [Measure.dirac_apply', ha, hb, ha.inter hb, hx, hy, Set.indicator]⟩
  have single (A : Set Ω) (hA : MeasurableSet A) :
      (∀ μ ν : Measure Ω, feasible C μ → feasible C ν → μ A = ν A) ↔ A = ∅ ∨ A = Set.univ :=
    ⟨fun agree => by
      by_contra! h
      obtain ⟨x, hx⟩ := h.1
      obtain ⟨y, hy⟩ := Set.nonempty_compl.2 h.2
      simpa [Measure.dirac_apply', hA, Set.indicator, hx, show y ∉ A from hy] using agree _ _ (dir x) (dir y),
     fun h μ ν hm hn => by let := hm.1; let := hn.1; rcases h with rfl | rfl <;> simp⟩
  exact ⟨⟨fun ⟨μ, hm, u⟩ => let := hm.1; ⟨nonempty_of_isProbabilityMeasure μ, fun A hA => (single A hA).1 fun ν ρ hν hρ => by rw [u ν hν, u ρ hρ]⟩,
    fun ⟨⟨x⟩, t⟩ => ⟨_, dir x, fun μ hμ => Measure.ext fun A hA => (single A hA).2 (t A hA) _ _ hμ (dir x)⟩⟩, single⟩
