import OMAStatements.S_mo_45096
import Mathlib

open OMA.S_mo_45096

namespace OMA.Aux45096

lemma sq_iff (x : ℕ) : (∃ m : ℕ, x = m ^ 2) ↔ Nat.sqrt x * Nat.sqrt x = x := by
  constructor
  · rintro ⟨m, rfl⟩
    rw [← pow_two, Nat.sqrt_eq' m, pow_two]
  · intro h; exact ⟨Nat.sqrt x, by rw [pow_two]; exact h.symm⟩

lemma check : ∀ n : Fin 21, (Nat.sqrt (n.val.factorial + 1) * Nat.sqrt (n.val.factorial + 1) = n.val.factorial + 1) ↔ (n.val = 4 ∨ n.val = 5 ∨ n.val = 7) := by
  decide +kernel

end OMA.Aux45096

theorem OMA.solution : type_of% @OMA.S_mo_45096.main := by
  intro n hn
  rw [OMA.Aux45096.sq_iff]
  exact OMA.Aux45096.check ⟨n, by omega⟩
