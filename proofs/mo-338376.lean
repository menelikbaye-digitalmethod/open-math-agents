import OMAStatements.S_mo_338376
import Mathlib
open OMA.S_mo_338376

theorem OMA.solution : type_of% @OMA.S_mo_338376.main := by
  refine ⟨3, by norm_num, ?_⟩
  intro b hb hB
  constructor
  · intro s hs h
    rcases h with ⟨h0, _, h|h⟩ | ⟨h,_⟩ <;> dsimp at * <;> linarith
  let r := fun n : ℕ => (1/2 : ℝ)^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hu (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsucc (n : ℕ) : r (n+1) = r n / 2 := by simp [r,pow_succ,div_eq_mul_inv,mul_comm]
  let y : ℕ → ℝ := fun n => if Even n then 0 else 1
  have hy (n : ℕ) : y n = 0 ∨ y n = 1 := by simp only [y]; split <;> simp
  have hys (n : ℕ) : y (n+1) = 1 - y n := by simp only [y,Nat.even_add_one]; by_cases h : Even n <;> simp [h]
  refine ⟨fun n => (b+1-r n,y n), fun n => (r n/2,1-2*y n), ?_, ?_, ?_⟩
  · simp [r,y]
  · norm_num [r,y]
  intro n
  have A := hr n
  have B := hu n
  refine ⟨Or.inl ⟨by dsimp; linarith, by dsimp; linarith, hy n⟩, by dsimp; linarith, by dsimp; linarith, ?_, ?_, ?_⟩
  · apply Prod.ext <;> dsimp [leg] <;> simp only [hsucc,hys] <;> ring
  · apply Prod.ext <;> dsimp <;> simp only [hsucc,hys] <;> ring
  · intro t ht hT
    dsimp [leg]
    have H := mul_lt_mul_of_pos_right hT (show 0 < r n / 2 by positivity)
    have K : 0 < t * (r n / 2) := by positivity
    refine ⟨add_pos (by linarith) K, ?_, ?_⟩
    · exact lt_trans (add_lt_add_right H _) (by rw [one_mul]; linarith only [A,hB])
    · rcases hy n with h|h <;> rw [h] <;> constructor <;> linarith only [ht,hT]
