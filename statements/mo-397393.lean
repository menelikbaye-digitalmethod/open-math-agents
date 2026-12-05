import Mathlib

/-!
# Number of involutions in finite reductive groups

Source: https://mathoverflow.net/questions/397393
Credit: @pankajarm

What is stated:
Refutation of the yes/no question asking whether i_n(q), the number of elements x of G(F_q)
satisfying x^n = 1 for a connected split reductive group G over Z and a positive integer n, is
always a polynomial in q (even when restricted to finite fields of sufficiently large
characteristic, as permitted by Remark 1). Specifically, for the connected split reductive
group SL_2 and n = 3, there is no real polynomial P and characteristic threshold N such that
the number of solutions to A^3 = 1 in SL_2(K) equals P(|K|) for every finite field K with
char(K) > N.

Reading choices:
We instantiate the universal question over connected split reductive groups G and positive
integers n at G = SL_2 (represented by Matrix.SpecialLinearGroup (Fin 2) K) and n = 3.
Allowing P to be a polynomial with real coefficients rather than integer coefficients makes
the refuted existence claim stronger. The large-characteristic caveat of Remark 1 is modeled
by quantifying over an arbitrary threshold N : Nat and requiring N < ringChar K. Cardinality
of the solution set is expressed via Nat.card so that no DecidableEq assumption is needed.

Asks left out:
The open-ended question asking whether there is a case-free formula akin to Steinberg's
formula for |G(F_q)|, and explicit case-by-case formulas for i_2(q) in general reductive
groups.

How it is settled:
Disproved directly: for any finite field K of characteristic not equal to 3, an element A of
SL_2(K) satisfies A^3 = 1 if and only if A = 1 or tr(A) = -1, giving |K|^2 + |K| + 1 solutions
when |K| = 1 (mod 3) and |K|^2 - |K| + 1 solutions when |K| = 2 (mod 3). Both congruences
occur for infinitely many cardinalities of arbitrarily large characteristic (via GaloisField p 2
for large primes p, and via ZMod p for infinitely many primes p = 2 (mod 3)), so no single
polynomial P can agree with both formulas.
-/

namespace OMA.S_mo_397393

theorem main :
    ¬ ∃ (P : Polynomial ℝ) (N : ℕ),
      ∀ (K : Type) [Field K] [Fintype K],
        N < ringChar K →
        (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} : ℝ) =
          P.eval (Fintype.card K : ℝ) := by
  sorry

end OMA.S_mo_397393
