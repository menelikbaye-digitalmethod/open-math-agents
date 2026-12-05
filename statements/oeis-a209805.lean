import Mathlib

/-!
# A209805: Number of k-block noncrossing partitions of an n-set up to rotations

Source: https://oeis.org/A209805
Credit: @xor2k

A209805 (offset 1): triangle read by rows, T(n,k) is the number of k-block noncrossing partitions of
n-set up to rotations, 1 <= k <= n; data 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 4, 2, 1, 1, 3, 10, 10, 3, 1, ...

Comment of the entry:
  The diagonal entries are 1, 1, 4, 25, 196, 1764, ... which is probably sequence A001246 - the
  squares of the Catalan numbers.
(Andrew Howroyd, Nov 15 2017, adds that this conjecture about the diagonal entries T(2*n-1, n) is
true, using a formula of the entry; that formula is not used here.)

Formalized: T(2n-1, n) = A001246(n-1) = catalan(n-1)^2 for every n >= 1 (the diagonal entries
T(1,1), T(3,2), T(5,3), ... are 1, 1, 4, ...; A001246 has offset 0).

Conventions:
* The n-set is `Fin m` = {0, ..., m-1} in its natural cyclic order. A set partition is a
  `Finpartition` of `Finset.univ : Finset (Fin m)`; its blocks are its `parts`, k-block means
  `P.parts.card = k`.
* Noncrossing: there are no a < b < c < d with a, c in one block and b, d in a different block.
* Rotations are the maps i -> i + r (mod m), r a natural number, i.e. the powers of i -> i + 1.
  A rotation acts on a partition by mapping every block. Two k-block noncrossing partitions are
  identified if one is obtained from the other by a rotation (this relation is an equivalence
  relation), and T(m,k) is the number of classes, the cardinality of the quotient.
* A001246 is defined by its name, the squares of the Catalan numbers, with Mathlib's `catalan`.

Numerical check: a Python copy of this definition (all set partitions, crossing test, orbits under
rotation) gives rows 1 to 10 of the triangle, identical with the first 55 terms of the DATA, and
T(2n-1, n) = 1, 1, 4, 25, 196 for n = 1, ..., 5.
-/

namespace OMA.S_oeis_a209805

/-- A set partition of {0, ..., m-1} is noncrossing if no a < b < c < d have a, c in one block
and b, d in another block. -/
def Noncrossing {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m))) : Prop :=
  ∀ B ∈ P.parts, ∀ C ∈ P.parts, B ≠ C → ∀ a b c d : Fin m,
    a < b → b < c → c < d → a ∈ B → c ∈ B → b ∈ C → d ∈ C → False

/-- The rotation i -> i + r (mod m) of {0, ..., m-1}. -/
def rot (m r : ℕ) (i : Fin m) : Fin m :=
  ⟨(i.val + r) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- The k-block noncrossing partitions of {0, ..., m-1}. -/
def NCP (m k : ℕ) : Type :=
  {P : Finpartition (Finset.univ : Finset (Fin m)) // Noncrossing P ∧ P.parts.card = k}

/-- Q is a rotation of P: some rotation maps the blocks of P onto the blocks of Q. -/
def RotRel (m k : ℕ) (P Q : NCP m k) : Prop :=
  ∃ r : ℕ, Q.1.parts = P.1.parts.image (fun B => B.image (rot m r))

/-- A209805: T(m,k), the number of k-block noncrossing partitions of an m-set up to rotations. -/
noncomputable def T (m k : ℕ) : ℕ := Nat.card (Quot (RotRel m k))

/-- Diagonal entries: T(2n-1, n) = catalan(n-1)^2, the squares of the Catalan numbers. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T (2 * n - 1) n = (catalan (n - 1)) ^ 2 := by
  sorry

end OMA.S_oeis_a209805
