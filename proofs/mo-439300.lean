import OMAStatements.S_mo_439300
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_439300.main := by
  intro n m ι _ _ χY χ mult hdecomp horth k
  unfold OMA.S_mo_439300.charInnerProduct
  rw [show (∑ x : Equiv.Perm (Fin n), χY (OMA.S_mo_439300.blockPerm x) * star (χ k x)) =
      ∑ x : Equiv.Perm (Fin n), (∑ a : ι, mult a * χ a x) * star (χ k x) by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hdecomp x]]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  trans ∑ a : ι, mult a * OMA.S_mo_439300.charInnerProduct (χ a) (χ k)
  · simp [horth]
  · apply Finset.sum_congr rfl
    intro a ha
    unfold OMA.S_mo_439300.charInnerProduct
    ring
