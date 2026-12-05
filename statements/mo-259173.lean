import Mathlib

/-!
# Chevalley-Warning for polynomial systems modulo p^2

Source: https://mathoverflow.net/questions/259173
Credit: @t1c1

The question asks for degrees of arbitrary functions (Z/mZ)^n -> Z/mZ such that a system
f_1(x) = ... = f_k(x) = 0 with n > deg f_1 + ... + deg f_k never has a unique solution. In the
comments it is asked whether this holds already when the f_i are actual polynomials and m = p^2;
the asker replies that this is unknown to them (the square-free case follows from the classical
theorem). `main` states that special case: for a prime p and polynomials f_1, ..., f_k in n
variables over `ZMod (p ^ 2)` whose total degrees sum to less than n, the system does not have
exactly one solution in `(ZMod (p ^ 2))^n`. Polynomials are `MvPolynomial (Fin n) (ZMod (p ^ 2))`
and the degree is `totalDegree`.
-/

namespace OMA.S_mo_259173

theorem main : ∀ (p : ℕ), p.Prime → ∀ (n k : ℕ) (f : Fin k → MvPolynomial (Fin n) (ZMod (p ^ 2))),
    ∑ i, (f i).totalDegree < n →
    ¬ ∃! x : Fin n → ZMod (p ^ 2), ∀ i, MvPolynomial.eval x (f i) = 0 := by
  sorry

end OMA.S_mo_259173
