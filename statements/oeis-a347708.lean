import Mathlib

/-!
# A347708: Number of distinct possible alternating products of odd-length factorizations of n.

Source: https://oeis.org/A347708
Credit: @xor2k

Gus Wiseman (Oct 11 2021), in the formula section of A347708:
  Conjecture: For n > 1, a(n) = 1 + A347460(n) - A038548(n) + A072670(n).

THIS CONJECTURE IS FALSE as written; the file states it literally so that it can be refuted.
Counterexample n = 3: the only factorization of 3 is (3), so a(3) = 1 and A347460(3) = 1; the only
divisor of 3 that is at most sqrt(3) is 1, so A038548(3) = 1; 3 = 1*1 + 1 + 1, so A072670(3) = 1.
The right side is 1 + 1 - 1 + 1 = 2, the left side is 1.

Conventions (each sequence by its own OEIS name and offset):
* A factorization of n is a weakly increasing sequence of integers > 1 with product n (the empty
  sequence for n = 1). `facs n n 2` lists them by the recursion of the Mathematica and PARI
  programs of the entry: choose the first (smallest) factor d ≥ m, d ∣ n, then a factorization of
  n / d with all factors ≥ d. The first argument is a recursion bound; n suffices since every
  factor is at least 2.
* The alternating product of (y_1, ..., y_k) is Product_i y_i^((-1)^(i-1)) = y_1 / y_2 * y_3 / ...,
  a rational number; `altprod` computes it as y_1 / (y_2 / (y_3 / ...)).
* `a n` is A347708(n) (offset 1): the number of distinct alternating products of the odd-length
  factorizations of n.
* `A347460 n` (offset 1): the number of distinct alternating products of all factorizations of n.
* `A038548 n` (offset 1): the number of divisors of n that are at most sqrt(n).
* `A072670 n` (offset 0): the number of ways to write n as i*j + i + j with 0 < i ≤ j.
* The identity is stated in ℤ for every n > 1, every sequence taken at the index n as written.

Numerical check: Python copies of the four definitions were compared with DATA of the entries:
identical for all 105 terms of A347708 (0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1,
2, ...), all 86 terms of A347460 (1, 1, 1, 2, 1, 2, 1, 3, 2, 2, 1, 4, 1, 2, 2, 4, 1, 4, 1, 4, ...),
all 105 terms of A038548 (1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 1, 3, 1, 2, 2, 3, 1, 3, 1, 3, ...) and all
105 terms of A072670 (0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 2, 0, 1, 1, 2, 0, 2, 0, 2, ...).
The literal identity fails for 321 of the n in 2..400 (first at n = 3, 5, 7, 8, 9, 11). It is not
an indexing slip: shifting the index of each of the four sequences independently by -2..2, with
either sign of the A072670 term and the constant in {-1, 0, 1, 2}, no variant holds on 6..395
(each fails at least 20 times). What does hold for 2 ≤ n ≤ 400 is the identity without the last
term, a(n) = 1 + A347460(n) - A038548(n).
-/

namespace OMA.S_oeis_a347708

/-- `facs k n m`: the weakly increasing lists of integers ≥ m with product n, where m ≥ 2
(recursion bound k; complete when k ≥ n). -/
def facs : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 1 then [[]] else []
  | k + 1, n, m =>
    if n = 1 then [[]]
    else ((List.range (n + 1)).filter (fun d => m ≤ d ∧ d ∣ n)).flatMap
      (fun d => (facs k (n / d) d).map (fun l => d :: l))

/-- The alternating product y_1 / y_2 * y_3 / y_4 * ... of a list. -/
def altprod : List ℕ → ℚ
  | [] => 1
  | y :: l => (y : ℚ) / altprod l

/-- A347708 (offset 1): the number of distinct alternating products of odd-length
factorizations of n. -/
def a (n : ℕ) : ℕ :=
  ((((facs n n 2).filter (fun l => l.length % 2 = 1)).map altprod).toFinset).card

/-- A347460 (offset 1): the number of distinct alternating products of factorizations of n. -/
def A347460 (n : ℕ) : ℕ := (((facs n n 2).map altprod).toFinset).card

/-- A038548 (offset 1): the number of divisors of n that are at most sqrt(n). -/
def A038548 (n : ℕ) : ℕ := ((Nat.divisors n).filter (fun d => d * d ≤ n)).card

/-- A072670 (offset 0): the number of ways to write n as i*j + i + j, 0 < i ≤ j. -/
def A072670 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p => p.1 ≤ p.2 ∧ p.1 * p.2 + p.1 + p.2 = n)).card

/-- Wiseman's conjecture as written (false, see the header). -/
theorem main : ∀ n : ℕ, 1 < n →
    (a n : ℤ) = 1 + (A347460 n : ℤ) - (A038548 n : ℤ) + (A072670 n : ℤ) := by
  sorry

end OMA.S_oeis_a347708
