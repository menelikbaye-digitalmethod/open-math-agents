import OMAStatements.S_mo_282181
import Mathlib
open OMA.S_mo_282181

theorem OMA.solution : type_of% @OMA.S_mo_282181.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V W v f
    simp [atom, subst]
  · intro V s
    calc
      subst s atom = s.map id := Multiset.bind_singleton s id
      _ = s := by simp
  · intro V W U s f g
    exact Multiset.bind_assoc
  · rintro ⟨ε, h⟩
    have e := h Bool Bool Bool.not (0 : Multiset Bool)
    simp only [Multiset.map_zero] at e
    exact Bool.not_ne_self _ e.symm
