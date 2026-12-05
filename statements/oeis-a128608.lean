import Mathlib

/-!
# A128608: a(n)=sigma(A128607(n)), where A128607(n) is the sequence of perfect (or pure) powers such that a(n) is a perfect power

Source: https://oeis.org/A128608 (the other side: https://oeis.org/A128607)

Comment section of A128608 (Walter Kehowski, Mar 20 2007; the same text is in A128607):
"Denote by egcd(n) the gcd of all the powers in the prime factorization of n. In our context, a
square has egcd=2, a cube has egcd=3 and so on. The only elements n in the sequence for which
egcd(n)>2 are 81 and 343. Are there any others? Conjecture I: egcd(A128607(n))=2 for all n>2. Let
a(n)=sigma(A128607(n)). Note that A128607(11)=1857437604=(2^2)*(3^2)*(11^2)*(653^2) has
a(11)=5168743489=(7^3)*(13^3)*(19^3). Any other cubes or higher egcd's in this sequence?
Conjecture II: egcd(a(n))=2 for all n ne 11."

The statement is the conjunction of Conjecture I and Conjecture II. It is FALSE (see the end of
this header), so it is meant to be settled by a disproof.

Conventions and interpretation choices.
* A128607 is "Perfect (or pure) powers pp such that sigma(pp) is also a perfect (pure) power",
  DATA 1, 81, 343, 400, 32400, 1705636, ... `IsPerfectPower n`: n = b^e with b > 1 and e > 1.
  `IsTerm m`: m > 1 is a term of A128607, i.e. m and sigma(m) are both perfect powers.
* `egcd n` is the gcd of the exponents in the prime factorisation of n (the gcd of
  `n.factorization` over its support).
* The indices in the comment do not match the present DATA, which starts with the term 1: the
  comment calls 1857437604 the 11th term, and it is the 12th term of the DATA, so the comment
  counts the terms from 81 on. Accordingly "for all n>2" in Conjecture I excludes exactly the
  two terms 81 and 343 that the comment has just named as the terms with egcd > 2 (read with
  the present numbering it would not exclude 343 = 7^3 and would contradict the sentence before
  it), and "n ne 11" in Conjecture II excludes exactly the term 1857437604. The conjectures are
  stated with these exceptions named by value instead of by index.
* The leading term 1 of the present DATA is left out of both conjectures (`IsTerm` asks m > 1):
  it has no prime factors, so egcd(1) is not defined in the sense of the comment.
* Conjecture I: every term m other than 81 and 343 has egcd(m) = 2.
  Conjecture II: for every term m other than 1857437604, egcd(sigma(m)) = 2.

Data check (by `#eval` of a computable copy): the DATA terms 81, 343, 400, 32400 of A128607 satisfy
`IsTerm`, with sigma = 121, 400, 961, 116281 (= 11^2, 20^2, 31^2, 341^2) as in the DATA of A128608,
and egcd(81) = 4, egcd(343) = 3, egcd(400) = egcd(32400) = 2.

Why it is false: 751530^3 is a term (sigma(751530^3) = 1292054400^2) with egcd = 3, against
Conjecture I, and sigma(30519275171^2) = 10773399^3 is a cube, against Conjecture II. Both
witnesses are those of the merged proof of `statements/oeis-a128607.lean`, which states the
question "Are there any others?" and answers it affirmatively.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a128608

open scoped ArithmeticFunction.sigma

/-- A perfect (pure) power greater than 1. -/
def IsPerfectPower (n : ℕ) : Prop := ∃ b e : ℕ, 1 < b ∧ 1 < e ∧ b ^ e = n

/-- `m > 1` is a term of A128607: `m` and `sigma(m)` are perfect powers. -/
def IsTerm (m : ℕ) : Prop := 1 < m ∧ IsPerfectPower m ∧ IsPerfectPower (σ 1 m)

/-- The gcd of the exponents in the prime factorisation of `n`. -/
def egcd (n : ℕ) : ℕ := n.factorization.support.gcd n.factorization

/-- Conjecture I and Conjecture II of Kehowski. -/
theorem main :
    (∀ m : ℕ, IsTerm m → m ≠ 81 → m ≠ 343 → egcd m = 2) ∧
    (∀ m : ℕ, IsTerm m → m ≠ 1857437604 → egcd (σ 1 m) = 2) := by
  sorry

end OMA.S_oeis_a128608
