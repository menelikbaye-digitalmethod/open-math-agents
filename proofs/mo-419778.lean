import OMAStatements.S_mo_419778
import Mathlib
open OMA.S_mo_419778

theorem OMA.solution : type_of% @OMA.S_mo_419778.main := by
  intro D E C ⟨v, hv⟩ ⟨z, hz⟩ hs strong
  obtain ⟨s, h⟩ := hs v
  have cv : closure E C v = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    exact Or.inr (fun T _ _ sub => sub a (hv a))
  have cs : closure E C s = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    exact Or.inr (fun T _ tr sub => tr a v (hv a) (sub v ((h v).2 rfl)))
  have iso : GraphIso E C v s := by
    unfold GraphIso
    rw [cv, cs]
    exact ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
  have eq := strong v s iso
  have ez : E z s := eq ▸ hv z
  have zv := (h z).1 ez
  exact hz z (zv ▸ hv z)
