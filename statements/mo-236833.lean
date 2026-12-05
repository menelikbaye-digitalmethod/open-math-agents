import Mathlib

/-!
An algebraic finite-state ingredient for the generator question: if the
initial row p annihilates Z after every power of Y, then p(Y+Z)^n=pY^n for
all n. Thus the two exponential power series have the same coefficients.
The statement is an algebraic sufficient condition, not a stochastic limit.

Source: https://mathoverflow.net/questions/236833
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_236833

theorem main : ∀ (R : Type) [Ring R] (p y z : R),
    (∀ k : ℕ, p*y^k*z = 0) → ∀ n : ℕ, p*(y+z)^n = p*y^n := by sorry

end OMA.S_mo_236833