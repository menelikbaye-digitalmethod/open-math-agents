import Mathlib

/-!
# Singularities of Dirichlet series replacing coefficients by absolute values

Source: https://mathoverflow.net/questions/490751
Credit: @pankajarm

What is stated: the answer to the yes/no part of the question (if f(s) = sum a_n n^(-s) converges
absolutely for Re s > 1, has an Euler product and has a pole of order m at s = 1, does
g(s) = sum |a_n| n^(-s) also have a pole of order m at s = 1?) is no. There is a sequence a,
completely multiplicative on the positive integers (a 1 = 1 and a (m n) = a m * a n for m, n nonzero,
so f has an Euler product), whose Dirichlet series converges absolutely for Re s > 1, such that f
agrees on Re s > 1 with a function F meromorphic at 1 of order exactly -1 (a simple pole, m = 1),
while g agrees on Re s > 1 with a function G meromorphic at 1 of order exactly -2 (a double pole).
Reading choices: absolutely convergent for Re s > 1 is `LSeriesSummable a s` for all s with
1 < s.re; with an Euler product is read as multiplicativity of the coefficients (here even complete
multiplicativity on positive integers; the value at 0 is irrelevant to `LSeries`); a pole of order
m at s = 1 is read as: the series agrees on the half plane Re s > 1 with a function meromorphic at
1 whose `meromorphicOrderAt` at 1 is -m. Since the half plane accumulates at 1, the order of such a
continuation is determined by the series. The norm of a n is cast from the reals to the complex
numbers to form g.
Asks left out: the open-ended part (what can be said in general about the singularities of g on the
line Re s = 1), whether an essential singularity can be ruled out, and the variant where f is
assumed to lie in the Selberg class (the witness below does not satisfy the Ramanujan bound and is
not in the Selberg class).
How it is settled: refuted by the explicit witness a n = (-2)^(v_2 n), for which
f(s) = zeta(s) (1 - 2^(-s)) / (1 + 2^(1-s)) and g(s) = zeta(s) (1 - 2^(-s)) / (1 - 2^(1-s)); proved
in the proof file.
-/

namespace OMA.S_mo_490751

theorem main : ∃ a : ℕ → ℂ,
    a 1 = 1 ∧ (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → a (m * n) = a m * a n) ∧
    (∀ s : ℂ, 1 < s.re → LSeriesSummable a s) ∧
    (∃ F : ℂ → ℂ, MeromorphicAt F 1 ∧ meromorphicOrderAt F 1 = ((-1 : ℤ) : WithTop ℤ) ∧
      ∀ s : ℂ, 1 < s.re → F s = LSeries a s) ∧
    (∃ G : ℂ → ℂ, MeromorphicAt G 1 ∧ meromorphicOrderAt G 1 = ((-2 : ℤ) : WithTop ℤ) ∧
      ∀ s : ℂ, 1 < s.re → G s = LSeries (fun n => ((‖a n‖ : ℝ) : ℂ)) s) := by sorry

end OMA.S_mo_490751
