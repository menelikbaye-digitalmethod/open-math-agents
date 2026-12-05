import OMAStatements.S_mo_229705
import Mathlib

-- Problem: Density of ratios of an increasing sequence of primes (MathOverflow 229705)
-- Upstream: formal-conjectures statements/mo-229705.lean (declaration OMA.S_mo_229705.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- p 0 = 2 and p (n + 1) is a prime at least 2 p n; then p n / p m is 1, at most 1/2, or at least 2.

namespace OMA.P229705

/-- A prime at least `2 k`. -/
noncomputable def nxt (k : ℕ) : ℕ := Classical.choose (Nat.exists_infinite_primes (2 * k))

theorem nxt_spec (k : ℕ) : 2 * k ≤ nxt k ∧ (nxt k).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes (2 * k))

/-- The sequence `2, nxt 2, nxt (nxt 2), ...`. -/
noncomputable def seq : ℕ → ℕ
  | 0 => 2
  | n + 1 => nxt (seq n)

theorem seq_prime (n : ℕ) : (seq n).Prime := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact (nxt_spec (seq n)).2

theorem seq_pos (n : ℕ) : 0 < seq n := (seq_prime n).pos

theorem seq_succ (n : ℕ) : 2 * seq n ≤ seq (n + 1) := (nxt_spec (seq n)).1

theorem seq_gap {m n : ℕ} (h : m < n) : 2 * seq m ≤ seq n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · have := ih h
      have := seq_succ n
      have := seq_pos n
      omega
    · subst h
      exact seq_succ m

end OMA.P229705

open OMA.P229705 in
theorem OMA.solution : type_of% @OMA.S_mo_229705.main := by
  refine ⟨seq, strictMono_nat_of_lt_succ fun n => ?_, seq_prime, fun m n => ?_⟩
  · have := seq_succ n
    have := seq_pos n
    omega
  · have hm : (0 : ℝ) < seq m := by exact_mod_cast seq_pos m
    have hn : (0 : ℝ) < seq n := by exact_mod_cast seq_pos n
    rintro ⟨h1, h2⟩
    rcases lt_trichotomy m n with h | h | h
    · have g : (2 * seq m : ℝ) ≤ seq n := by exact_mod_cast seq_gap h
      rw [div_lt_one hm] at h2
      linarith
    · subst h
      rw [div_self hm.ne'] at h2
      exact lt_irrefl _ h2
    · have g : (2 * seq n : ℝ) ≤ seq m := by exact_mod_cast seq_gap h
      rw [lt_div_iff₀ hm] at h1
      linarith
