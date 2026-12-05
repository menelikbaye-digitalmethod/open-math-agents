import OMAStatements.S_mo_53488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_53488.main := by
  intro R _ p
  refine ⟨?_, ?_, fun h => AdicCompletion.isAdicComplete h⟩
  · intro U hU hp
    have hb := @PrimeSpectrum.isBasis_basic_opens R _
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, hsub⟩ := hb.exists_subset_of_mem_open hp hU
    exact ⟨f, hf, hsub, PrimeSpectrum.localization_away_comap_range _ f⟩
  · rw [PrimeSpectrum.localization_comap_range _ p.asIdeal.primeCompl]
    ext q
    change Disjoint (p.asIdeal.primeCompl : Set R) (q.asIdeal : Set R) ↔ _
    rw [Set.mem_setOf_eq, ← specializes_iff_forall_open, ← PrimeSpectrum.le_iff_specializes, Set.disjoint_left]
    change (∀ ⦃x : R⦄, x ∉ p.asIdeal → x ∉ q.asIdeal) ↔ q.asIdeal ≤ p.asIdeal
    constructor
    · intro h x hx
      by_contra hn
      exact h hn hx
    · intro h x hn hx
      exact hn (h hx)
