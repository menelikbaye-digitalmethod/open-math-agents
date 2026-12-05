-- Credit: @zhibuzhibu
import OMAStatements.S_mo_487326

namespace OMA.Work

theorem rational_loop_constant (x : ℚ) (p : Path x x) : p = Path.refl x := by
  apply Path.ext
  funext t
  calc
    p t = p 0 := TotallyDisconnectedSpace.eq_of_continuous p p.continuous t 0
    _ = x := p.source
    _ = (Path.refl x) t := rfl

theorem rational_condition_six : OMA.S_mo_487326.conditions ℚ 0 (6 : Fin 8) := by
  change ∃ U : Set ℚ, IsOpen U ∧ (0 : ℚ) ∈ U ∧
    ∀ hx : (0 : ℚ) ∈ U, ∀ p : Path (⟨0, hx⟩ : U) ⟨0, hx⟩,
      (p.map continuous_subtype_val).Homotopic (Path.refl 0)
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
  intro hx p
  rw [rational_loop_constant 0 (p.map continuous_subtype_val)]

theorem rational_not_condition_two : ¬ OMA.S_mo_487326.conditions ℚ 0 (2 : Fin 8) := by
  change ¬ ∃ U : Set ℚ, IsOpen U ∧ (0 : ℚ) ∈ U ∧ SimplyConnectedSpace U
  rintro ⟨U, hU, hzero, hsc⟩
  let : SimplyConnectedSpace U := hsc
  have : Subsingleton U := subsingleton_of_preconnected_totallyDisconnected
  have hsingle : U = ({0} : Set ℚ) := by
    apply Set.Subset.antisymm
    · intro q hq
      apply Set.mem_singleton_iff.mpr
      exact congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : U) ⟨0, hzero⟩)
    · exact Set.singleton_subset_iff.mpr hzero
  exact not_isOpen_singleton (0 : ℚ) (hsingle ▸ hU)

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487326.main) := by
  intro h
  exact OMA.Work.rational_not_condition_two
    ((h ℚ 0 (6 : Fin 8) (2 : Fin 8)).mp OMA.Work.rational_condition_six)
