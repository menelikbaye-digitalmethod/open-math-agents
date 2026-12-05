import OMAStatements.S_mo_476452
import Mathlib

/-!
`seq c n = (n + c) n!` by two-step induction: the recurrence reduces to the polynomial identity
`(n + 4 - c)(n + 1 + c) + (c - 1)(n + c) = (n + 2 + c)(n + 2)`. Hence
`seq c (k+1) / seq c k = (k+1)(k+1+c)/(k+c)` for every `k` (here `c ≥ 2`, so `k + c ≠ 0`).
This gives the formula at any index, in particular at `n + u` and at `2n`.
-/

namespace OMA.P476452

open OMA.S_mo_476452

lemma seq_eq (c : ℕ) : ∀ n, seq c n = ((n : ℤ) + c) * (n.factorial : ℤ)
  | 0 => by simp [seq]
  | 1 => by simp [seq]; ring
  | n + 2 => by
    rw [seq, seq_eq c (n + 1), seq_eq c n, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    ring

lemma ratio_eq (c : ℕ) (hc : 2 ≤ c) (k : ℕ) : ratio c k = formula c k := by
  have hk : ((k : ℚ) + c) ≠ 0 := by positivity
  have hf : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  unfold ratio formula
  rw [seq_eq, seq_eq, Nat.factorial_succ]
  push_cast
  field_simp
  ring

end OMA.P476452

theorem OMA.solution : type_of% @OMA.S_mo_476452.main := fun c hc =>
  ⟨OMA.P476452.seq_eq c, fun n u => OMA.P476452.ratio_eq c hc (n + u),
    fun n => OMA.P476452.ratio_eq c hc (2 * n)⟩
