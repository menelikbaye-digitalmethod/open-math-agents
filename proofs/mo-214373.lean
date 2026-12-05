import OMAStatements.S_mo_214373
import Mathlib

open OMA.S_mo_214373 

theorem OMA.solution : type_of% @OMA.S_mo_214373.main := by
  intro n
  let x : Fin (2 ^ n) → (Fin n → ZMod 3) := fun i m => if i.val.testBit m.val then 1 else 0
  have h01 : ∀ i m, x i m = 0 ∨ x i m = 1 := by
    intro i m; simp only [x]; split_ifs <;> simp
  have hinj : Function.Injective x := by
    intro i j h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro m
    by_cases hm : m < n
    · have := congrFun h ⟨m, hm⟩
      simp only [x] at this
      by_cases hi : i.val.testBit m <;> by_cases hj : j.val.testBit m <;> simp_all
    · have hi : i.val < 2 ^ m := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hj : j.val < 2 ^ m := lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]
  refine ⟨x, hinj, h01, ?_⟩
  intro i j k hne heq
  have key : ∀ a b c : ZMod 3, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      a + a = b + c → b = a ∧ c = a := by decide
  have hj : x j = x i := by
    funext m
    exact (key _ _ _ (h01 i m) (h01 j m) (h01 k m) (congrFun heq m)).1
  have hk : x k = x i := by
    funext m
    exact (key _ _ _ (h01 i m) (h01 j m) (h01 k m) (congrFun heq m)).2
  exact hne ⟨(hinj hj).symm, (hinj hj).trans (hinj hk).symm⟩
