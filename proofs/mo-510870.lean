import OMAStatements.S_mo_510870
import Mathlib
open OMA.S_mo_510870
theorem OMA.solution : type_of% @OMA.S_mo_510870.main := by
  intro D app ξ
  have h (a : D) : OrdObj app a ↔ ¬ ∃ b, app a b := by
    constructor
    · rintro ⟨_, wf⟩ ⟨b, hb⟩
      exact wf.irrefl.irrefl ⟨b, hb⟩ (fun _ hx => hx)
    · intro hn
      exact ⟨fun b hb => (hn ⟨b,hb⟩).elim, ⟨fun b => (hn ⟨b.val,b.property⟩).elim⟩⟩
  exact ⟨h, fun ho p b hb => (h _).mp (ho p) ⟨b,hb⟩⟩
