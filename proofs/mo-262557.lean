import OMAStatements.S_mo_262557
import Mathlib

namespace ZSHelp

def bet : Equiv.Perm ℤ where
  toFun n := if Even n then n else n + 2
  invFun n := if Even n then n else n - 2
  left_inv n := by
    by_cases h : Even n
    · simp [h]
    · have h2 : ¬ Even (n + 2) := by
        rw [Int.even_add]; simp [h]
      simp [h, h2]
  right_inv n := by
    by_cases h : Even n
    · simp [h]
    · have h2 : ¬ Even (n - 2) := by
        rw [Int.even_sub]; simp [h]
      simp [h, h2]

lemma neg_zpow (n m : ℤ) : ((Equiv.neg ℤ) ^ n) m = if Even n then m else -m := by
  induction n using Int.induction_on generalizing m with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    by_cases h : Even (k : ℤ)
    · have h2 : ¬ Even ((k : ℤ) + 1) := by rw [Int.even_add_one]; simpa using h
      simp [h, h2]
    · have h2 : Even ((k : ℤ) + 1) := by rw [Int.even_add_one]; exact h
      simp [h, h2]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    by_cases h : Even (-(k : ℤ))
    · have h2 : ¬ Even (-(k : ℤ) - 1) := by rw [Int.even_sub_one]; simpa using h
      simp [h, h2, Equiv.Perm.inv_def]
    · have h2 : Even (-(k : ℤ) - 1) := by rw [Int.even_sub_one]; exact h
      simp [h, h2, Equiv.Perm.inv_def]

lemma bet_zpow (m n : ℤ) : (bet ^ m) n = if Even n then n else n + 2 * m := by
  induction m using Int.induction_on generalizing n with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    by_cases h : Even n
    · have hb : bet n = n := by
        show (if Even n then n else n + 2) = n
        simp [h]
      rw [hb, ih]; simp [h]
    · have hb : bet n = n + 2 := by
        show (if Even n then n else n + 2) = n + 2
        simp [h]
      have h2 : ¬ Even (n + 2) := by rw [Int.even_add]; simp [h]
      rw [hb, ih]; simp [h, h2]; ring
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    by_cases h : Even n
    · have hb : (bet⁻¹) n = n := by
        rw [Equiv.Perm.inv_def]
        show (if Even n then n else n - 2) = n
        simp [h]
      rw [hb, ih]; simp [h]
    · have hb : (bet⁻¹) n = n - 2 := by
        rw [Equiv.Perm.inv_def]
        show (if Even n then n else n - 2) = n - 2
        simp [h]
      have h2 : ¬ Even (n - 2) := by rw [Int.even_sub]; simp [h]
      rw [hb, ih]; simp [h, h2]; ring

end ZSHelp

open ZSHelp in
theorem OMA.solution : type_of% @OMA.S_mo_262557.main := by
  refine ⟨Equiv.neg ℤ, bet, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp [bet]
  · intro n m m'
    rw [neg_zpow, neg_zpow, neg_zpow, bet_zpow]
    by_cases h : Even n
    · simp [h]
    · simp [h, Int.even_add]; ring
  · intro m n n'
    rw [bet_zpow, bet_zpow, bet_zpow, neg_zpow]
    by_cases h : Even n <;> by_cases h' : Even n' <;>
      simp [h, h', Int.even_add] <;> ring
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩)
    · have := congrFun h1 1; simp at this
    · have := congrFun h1 1; simp at this
    · have := congrFun h2 1; simp [bet] at this
    · have := congrFun h2 1; simp [bet] at this
