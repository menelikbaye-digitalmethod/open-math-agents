import OMAStatements.S_mo_165616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_165616.main := by
  intro m n cop hm hn
  have h := frobeniusNumber_pair cop hm hn
  simp only [FrobeniusNumber, AddSubmonoid.mem_closure_pair, smul_eq_mul] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun k hk => ?_⟩
  by_contra hne
  exact absurd (h2 hne) (by omega)
