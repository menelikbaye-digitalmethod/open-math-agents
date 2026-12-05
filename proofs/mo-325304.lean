import OMAStatements.S_mo_325304
import Mathlib
open OMA.S_mo_325304
theorem OMA.solution : type_of% @OMA.S_mo_325304.main := by
  constructor
  · intro K _ a
    apply Set.eq_univ_of_forall
    intro R
    exact R.mem_or_inv_mem a
  · let F := Complex.ofRealHom.fieldRange
    let R : Loc ℂ := ⟨F.toSubring, inferInstanceAs (IsLocalRing F)⟩
    intro h
    have hm : R ∈ V Complex.I ∪ V Complex.I⁻¹ := h.symm ▸ Set.mem_univ R
    rcases hm with h | h
    · obtain ⟨x, hx⟩ := h
      have := congrArg Complex.im hx
      simpa using this
    · obtain ⟨x, hx⟩ := h
      have := congrArg Complex.im hx
      simpa using this
