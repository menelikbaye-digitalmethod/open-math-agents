import OMAStatements.S_mo_446056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446056.main := by
  intro n m hn hm
  let j (i : Fin m) : Fin n := ⟨i.val % n, Nat.mod_lt _ hn⟩
  refine ⟨fun i => MvPolynomial.X (j i) ^ 2, ?_, ?_⟩
  · intro i
    simp
  · constructor
    · intro _ h
      have he := @h (fun _ => (1 : ZMod 3)) (fun _ => 2) (by funext i; simp; decide)
      have hh := congrFun he (⟨0, hn⟩ : Fin n)
      exact (by decide : (1 : ZMod 3) ≠ 2) hh
    · intro _ h
      obtain ⟨x, hx⟩ := h (fun _ => 2)
      have hh := congrFun hx (⟨0, hm⟩ : Fin m)
      simp at hh
      exact (by decide : ∀ a : ZMod 3, a ^ 2 ≠ 2) _ hh
