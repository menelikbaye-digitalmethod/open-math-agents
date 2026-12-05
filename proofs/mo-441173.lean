import OMAStatements.S_mo_441173
import Mathlib

open Nat.Partrec

private def KH (n : ℕ) : Prop := ((Denumerable.ofNat Code n).eval 0).Dom

private noncomputable def sw (n : ℕ) : ℕ :=
  open scoped Classical in if KH (n / 2) then if n % 2 = 0 then n + 1 else n - 1 else n

theorem OMA.solution : type_of% @OMA.S_mo_441173.main := by
  have hsw (n : ℕ) : sw (sw n) = n := by
    by_cases h : KH (n / 2)
    · have hd : (if n % 2 = 0 then n + 1 else n - 1) / 2 = n / 2 := by split_ifs <;> omega
      dsimp [sw]; simp only [h, ite_true, hd]; split_ifs <;> omega
    · dsimp [sw]; simp [h]
  refine ⟨sw, ?_, fun hc => ?_⟩
  · rw [show (fun x => sw (sw x)) = id from funext hsw]; exact Computable.id
  · rw [show (fun x => sw (sw (sw x))) = sw from funext fun x => by rw [hsw]] at hc
    have h2 := Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
    have hK : ComputablePred KH := ComputablePred.of_eq
      (Primrec.eq.decide.to_comp.comp (hc.comp h2) (Computable.succ.comp h2)).computablePred
      fun m => by by_cases h : KH m <;> simp [sw, h, show 2 * m / 2 = m by omega, show 2 * m % 2 = 0 by omega]
    exact ComputablePred.halting_problem 0
      (ComputablePred.computable_of_manyOneReducible ⟨Encodable.encode, Computable.encode, fun c => by simp [KH]⟩ hK)
