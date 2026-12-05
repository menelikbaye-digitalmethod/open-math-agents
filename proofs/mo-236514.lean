import OMAStatements.S_mo_236514
import Mathlib

namespace OMA.P236514

open OMA.S_mo_236514

instance : DecidableRel H.Adj := by unfold H; infer_instance

theorem ex : ∃ f : Fin 6 ≃ C3, ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b) := by
  decide +kernel

end OMA.P236514

theorem OMA.solution : type_of% @OMA.S_mo_236514.main := by
  refine ⟨by decide +kernel, ?_⟩
  obtain ⟨f, hf⟩ := OMA.P236514.ex
  exact ⟨⟨f, fun {a b} => (hf a b).symm⟩⟩
