import Mathlib

/-!
# A213648: The minimum number of 1's in the relation n*[n,1,1,...,1,n] = [x,...,x] between simple continued fractions.

Source: https://oeis.org/A213648
Credit: @xor2k

Formula section of A213648 (conjecture of Art DuPre, Jul 01 2012, also recorded in A001177 as
'Apparently a(n) = A213648(n) + 1 for n >= 2'; proof sketch by M. Jeremie Lafitte (Levitas), Aug 10 2026):
  Conjecture: a(n)=A001177(n)-1.

Only this sentence is formalized. The other conjecture of the row (the fixed points of this
sequence are in A000057) is a separate sentence about a different sequence (A000057) and is left out.

Conventions:
* `cfList a b` is the simple continued fraction of a/b produced by the Euclidean algorithm
  (quotients a / b, then recursively for b and a % b). For a positive rational in lowest
  terms this is the canonical expansion (last quotient > 1 unless there is only one),
  the convention of Maple numtheory[cfrac], Mathematica ContinuedFraction and PARI contfrac used
  in the programs of the entry. The expansion of a positive rational x is `cfList x.num.toNat x.den`.
* `cfValue [a0, a1, ..., ak]` is the value a0 + 1/(a1 + 1/(... + 1/ak)) in ℚ.
* `cond n m`: with m ones, the canonical continued fraction of n * [n, 1, ..., 1, n] has equal first
  and last quotients. A213648(n) (offset 2) is the least m ≥ 1 with `cond n m`
  (as in the Maple program, which starts with one 1).
* A001177(n) is the least k ≥ 1 with n ∣ F(k) (`Nat.fib`), its own definition.
* `sInf` of an empty set is 0; for n ≥ 2 both sets are in fact nonempty.

Numerical check: a Python copy of these definitions gives 2, 3, 5, 4, 11, 7, 5, 11, 14, 9, 11, 6, 23,
19, 11, 8, 11, 17, 29, 7 for n = 2..21; compared with DATA: identical for all 66 terms of A213648,
and the copy of A001177 is identical with its DATA for all 70 terms.
-/

namespace OMA.S_oeis_a213648

/-- The simple continued fraction of a/b by the Euclidean algorithm. -/
def cfList (a b : ℕ) : List ℕ :=
  if h : b = 0 then [] else (a / b) :: cfList b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- The value of a finite simple continued fraction [a0; a1, ..., ak]. -/
def cfValue : List ℕ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: l => a + 1 / cfValue (b :: l)

/-- With m ones, the canonical continued fraction of n * [n, 1, ..., 1, n] starts and ends
with the same quotient. -/
def cond (n m : ℕ) : Prop :=
  let x : ℚ := (n : ℚ) * cfValue ([n] ++ List.replicate m 1 ++ [n])
  let c := cfList x.num.toNat x.den
  c.head? = c.getLast?

/-- A213648 (offset 2): the minimum number of 1's. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ cond n m}

/-- A001177: the Fibonacci entry point, least k ≥ 1 with n ∣ F(k). -/
noncomputable def A001177 (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k}

/-- DuPre's conjecture: a(n) = A001177(n) - 1 for n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n = A001177 n - 1 := by
  sorry

end OMA.S_oeis_a213648
