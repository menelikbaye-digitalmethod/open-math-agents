import OMAStatements.S_oeis_a305314
import Mathlib

theorem fib_rel (k : ℕ) : Nat.fib (k + 4) + Nat.fib k = 3 * Nat.fib (k + 2) := by
  have h1 := Nat.fib_add_two (n := k)
  have h2 := Nat.fib_add_two (n := k + 1)
  have h3 := Nat.fib_add_two (n := k + 2)
  simp only [show k + 1 + 1 = k + 2 by ring, show k + 1 + 2 = k + 3 by ring,
    show k + 2 + 2 = k + 4 by ring, show k + 2 + 1 = k + 3 by ring] at h1 h2 h3
  omega

theorem markov_fib (n : ℕ) :
    ((1 : ℤ) + (Nat.fib (2 * n + 1) : ℤ) ^ 2 + (Nat.fib (2 * n + 3) : ℤ) ^ 2 =
      3 * (Nat.fib (2 * n + 1) : ℤ) * (Nat.fib (2 * n + 3) : ℤ)) := by
  induction n with
  | zero => norm_num [Nat.fib_add_two]
  | succ n ih =>
    have h := fib_rel (2 * n + 1)
    have e1 : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
    have e2 : 2 * (n + 1) + 3 = 2 * n + 1 + 4 := by ring
    rw [e1, e2]
    have h' : (Nat.fib (2 * n + 1 + 4) : ℤ) = 3 * Nat.fib (2 * n + 3) - Nat.fib (2 * n + 1) := by
      have : (Nat.fib (2 * n + 1 + 4) : ℤ) + Nat.fib (2 * n + 1) = 3 * Nat.fib (2 * n + 1 + 2) := by
        exact_mod_cast h
      rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring] at this
      linarith
    rw [h']
    nlinarith [ih]

theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  refine ⟨Nat.fib_pos.2 (by omega), Nat.fib_mono (by omega), ?_⟩
  have := markov_fib n
  have h : ((1 ^ 2 + Nat.fib (2 * n + 1) ^ 2 + Nat.fib (2 * n + 3) ^ 2 : ℕ) : ℤ) =
      ((3 * 1 * Nat.fib (2 * n + 1) * Nat.fib (2 * n + 3) : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h
