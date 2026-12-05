import Mathlib

/-!
# Diophantine approximation of algebraic number

Source: https://mathoverflow.net/questions/287773
Credit: @pankajarm

What is stated: Problem 2 of the question asks whether the bound
  sum_{k=1..m} ||alpha_k n|| >= c n^(-1/(m-1))   (for all positive integers n, some c > 0),
where alpha_1, ..., alpha_m are all the roots of an integer polynomial of degree m and ||.|| is the
distance to the nearest integer, is still true when the Vandermonde product
prod_{i<j} (alpha_i - alpha_j) vanishes. The answer is no. The Lean statement gives the
counterexample m = 4, (alpha_1, ..., alpha_4) = (sqrt 2, sqrt 2, -sqrt 2, -sqrt 2) = `rts`:
(1) these are exactly the roots, with multiplicity, of the integer polynomial (x^2 - 2)^2;
(2) all four are irrational (so the failure is not the trivial one coming from a rational root);
(3) the Vandermonde product prod_{i<j} (alpha_i - alpha_j) is 0;
(4) there is no c > 0 with c * n^(-1/3) <= sum_i ||alpha_i n|| for all positive integers n
    (here 1/3 = 1/(m-1)).
Reading choices: ||x|| is written |x - round x| (distance from x to a nearest integer). The tuple
in Problem 2 is read, as in the rest of the question, as the full list of roots (with
multiplicity) of an integer polynomial; V = 0 then means a repeated root. The exponent is the
real power n^(-(1/3)).
Asks left out: Problem 1 (only some elementary symmetric functions rational), Problem 3 (higher
dimensional version), and what the correct bound is when V = 0 (here sum = 4 ||n sqrt 2||, which is
of exact order 1/n along a subsequence).
How it is settled: refuted by the explicit counterexample; Dirichlet's approximation theorem gives
k <= N with ||k sqrt 2|| <= 1/(N+1), so the sum is at most 4/(N+1), which beats c N^(-1/3).
-/

namespace OMA.S_mo_287773

open Polynomial

/-- The four roots (with multiplicity) of `(x^2 - 2)^2`. -/
noncomputable def rts : Fin 4 → ℝ := ![√2, √2, -√2, -√2]

theorem main :
    (∏ i, (X - C (rts i))) = ((X ^ 2 - 2) ^ 2 : ℤ[X]).map (Int.castRingHom ℝ) ∧
    (∀ i, Irrational (rts i)) ∧
    (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (rts i - rts j)) = 0 ∧
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ∑ i, |rts i * n - round (rts i * n)| := by sorry

end OMA.S_mo_287773
