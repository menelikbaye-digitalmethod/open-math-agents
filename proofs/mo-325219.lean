import OMAStatements.S_mo_325219
import Mathlib
open OMA.S_mo_325219
private theorem cap {n r} (h : Registers n r) : ∀ x ∈ r, x ≤ 2^n := by
  induction h with
  | start => simp
  | @step n r a b h ha hb ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa [pow_succ, Nat.mul_two] using Nat.add_le_add (ih a ha) (ih b hb)
    · exact (ih x hx).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
private theorem build (n : Nat) : ∃ r, Registers n r ∧ 2^n ∈ r := by
  induction n with
  | zero => exact ⟨[1], .start, by simp⟩
  | succ n ih =>
    obtain ⟨r,h,hm⟩ := ih
    exact ⟨_, Registers.step h hm hm, by simp [pow_succ, Nat.mul_two]⟩
theorem OMA.solution : type_of% @OMA.S_mo_325219.main := by
  intro k
  have low (i n : Nat) (r : List Nat) (h : Registers n r) (hm : 2^i ∈ r) : i ≤ n := by
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (cap h _ hm)
  refine ⟨fun i => 2^i.val, fun _ => rfl, fun i => build _, fun i => low i.val, ?_⟩
  have hp : 0 < 2^k := pow_pos (by decide) _
  let i : Fin (2^k) := ⟨2^k-1, by omega⟩
  refine ⟨i, by dsimp [i]; omega, ?_⟩
  intro n r h hm
  have := low i.val n r h hm
  dsimp [i] at this
  omega
