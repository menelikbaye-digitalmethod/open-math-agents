import Mathlib

/-!
# A Fibonacci orbit of a shift-register dynamical system

For the question's construction with X = ℕ, n = 1, and f(a,b) = a+b,
the map is F(a,b) = (b,a+b). Starting from (0,1), its nth iterate is
(Fibonacci n, Fibonacci (n+1)), giving an explicit orbit.

Source: https://mathoverflow.net/questions/397053
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_397053

def step (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1 + p.2)

theorem main : ∀ n : ℕ, (step^[n]) (0, 1) = (Nat.fib n, Nat.fib (n + 1)) := by sorry

end OMA.S_mo_397053