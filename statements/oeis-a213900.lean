import Mathlib

/-!
# A213900: The minimum number of 11's in the relation n*[n,11,11,...,11,n] = [x,...,x] between simple terminating continued fractions.

Source: https://oeis.org/A213900
Credit: @rantech-za

Comments of A213900 (two conjectures, both formalized here as a conjunction):
  If we consider the fixed points such that a(n)=n, we conjecture to obtain the sequence A000057.
  [...] This would mean that a prime is in the sequence A000057 if and only if it divides some
  term in each of the sequences satisfying f(n)=11*f(n-1)+f(n-2).
(A proof sketch by M. Jeremie Lafitte (Levitas), Aug 19 2026, is recorded in the entry; it is
not a Lean proof, so the statement is still worth formalizing, as was done for A213648.)

Conventions:
* `cf a b` is the simple continued fraction of a/b by the Euclidean algorithm, the canonical
  expansion of a positive rational (last quotient > 1 unless it has length one), as computed by
  the programs of the entry.
* `val [x0, x1, ..., xr]` is x0 + 1/(x1 + 1/(... + 1/xr)) in ℚ.
* `a n` (offset 2) is the least m ≥ 1 such that, with m copies of 11, the continued fraction
  of n * [n, 11, ..., 11, n] has equal first and last entries (`sInf` of the empty set is 0).
* `DividesAll k p`: p divides some term f(i), i ≥ 1, of every sequence f with positive integer
  f(1), f(2) and f(i) = k*f(i-1) + f(i-2) for i ≥ 3. A000057 (primes that divide at least one
  term in every Fibonacci sequence) is {p | p.Prime ∧ DividesAll 1 p}; the positive initial
  values follow the Fibonacci-sequence wording of the comment, used for both recurrences.

Numerical check: a Python copy of `a` matches all DATA terms of A213900; its fixed points
below 300 are the primes p < 300 with DividesAll 1 p, which match DATA of A000057, and these
coincide with the primes p < 300 with DividesAll 11 p (checked over all residue pairs mod p).
-/

namespace OMA.S_oeis_a213900

/-- The simple continued fraction of `a / b`: the Euclidean-algorithm quotients. -/
def cf (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | b + 1 => (a / (b + 1)) :: cf (b + 1) (a % (b + 1))
termination_by b => b
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos b)

/-- The value of the finite continued fraction `[x0, x1, ..., xr]`. -/
def val : List ℕ → ℚ
  | [] => 0
  | [x] => x
  | x :: y :: t => x + 1 / val (y :: t)

/-- The continued fraction of `n * [n, 11, ..., 11, n]` with `m` copies of 11. -/
def prodCF (n m : ℕ) : List ℕ :=
  let x : ℚ := (n : ℚ) * val (n :: (List.replicate m 11 ++ [n]))
  cf x.num.natAbs x.den

/-- A213900 (offset 2): the minimum number of 11's. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ (prodCF n m).head? = (prodCF n m).getLast?}

/-- `p` divides some term of every sequence `f(i) = k f(i-1) + f(i-2)` with `f(1), f(2) > 0`. -/
def DividesAll (k p : ℕ) : Prop :=
  ∀ f : ℕ → ℕ, 0 < f 1 → 0 < f 2 → (∀ i, 3 ≤ i → f i = k * f (i - 1) + f (i - 2)) →
    ∃ i, 1 ≤ i ∧ p ∣ f i

/-- The fixed points of A213900 are the terms of A000057, and a prime is in A000057 iff it
divides some term of every sequence `f(i) = 11 f(i-1) + f(i-2)`. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → (a n = n ↔ (n.Prime ∧ DividesAll 1 n))) ∧
      (∀ p : ℕ, p.Prime → (DividesAll 1 p ↔ DividesAll 11 p)) := by
  sorry

end OMA.S_oeis_a213900
