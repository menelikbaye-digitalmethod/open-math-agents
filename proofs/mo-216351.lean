import OMAStatements.S_mo_216351
import Mathlib

namespace OMA.A_mo_216351

abbrev P (m : ℕ) : Prop := (Finset.Ico 1 m).gcd (fun k => m.choose k) = if IsPrimePow m then m.minFac else 1

instance (m : ℕ) : Decidable (P m) := by unfold P; infer_instance

lemma check : ∀ m ∈ Finset.Icc 2 40, P m := by decide +kernel

end OMA.A_mo_216351

theorem OMA.solution : type_of% @OMA.S_mo_216351.main := by
  intro m h2 h40
  have h := OMA.A_mo_216351.check m (Finset.mem_Icc.2 ⟨h2, h40⟩)
  unfold OMA.A_mo_216351.P at h
  rw [h, ArithmeticFunction.vonMangoldt_apply]
  split_ifs with hp
  · rw [Real.exp_log (by exact_mod_cast (Nat.minFac_pos m))]
  · simp
