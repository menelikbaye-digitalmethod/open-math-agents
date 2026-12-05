import OMAStatements.S_oeis_a006479
import Mathlib

open OMA.S_oeis_a006479 in
theorem OMA.k : ∀ n : ℕ, a n = -3 - 2 * (u (n + 2) : ℤ) - 3 * (u (n + 1) : ℤ)
    + 2 * (v n : ℤ) + (Nat.fib (n + 5) : ℤ)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by decide
  | n + 7 => by
    have h0 := OMA.k n
    have h1 := OMA.k (n+1)
    have h2 := OMA.k (n+2)
    have h3 := OMA.k (n+3)
    have h4 := OMA.k (n+4)
    have h5 := OMA.k (n+5)
    have h6 := OMA.k (n+6)
    simp [a, u, v, Nat.fib_add_two] at *
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a006479.main := OMA.k
