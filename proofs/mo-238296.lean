import OMAStatements.S_mo_238296
import Mathlib
open OMA.S_mo_238296
theorem OMA.solution : type_of% @OMA.S_mo_238296.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I _
    letI := Encodable.ofCountable (I × ℕ)
    refine ⟨⟨Encodable.encode, Encodable.encode_injective⟩, ?_⟩
    intro n x
    refine ⟨?_, ?_, ?_⟩
    · funext t; simp [H]
    · funext t; simp [H, show (1 : Fin 2) ≠ 0 by decide]
    · intros; rfl
  · intro I n x f h
    apply Equiv.ext
    intro i
    have e := congrArg (fun a : Op I => a (i,0)) (h 0)
    have eq : (f i, (0:ℕ)) = (i,0) := (x 0).injective e
    exact (Prod.mk.inj eq).1
  · intros; rfl
  · intros; exact ⟨rfl,rfl⟩
  · intros; exact ⟨rfl,rfl⟩
  · intros; rfl
  · intros; rfl
