import Mathlib

/-!
# OEIS A079243

Source: https://oeis.org/A079243
Credit: @saques

A079243: number of isomorphism classes of associative non-commutative non-anti-associative
anti-commutative closed binary operations on a set of order `n`.

Conjecture (Andrew Howroyd, Jan 26 2022): `a(n) = A000005(n)` for `n > 1`, that is, `a(n)` is the
number of positive divisors of `n`.

## Formalization notes

* The four properties follow the definitions of the source cited by the OEIS entry
  (C. van den Bosch, Closed binary operations on small sets):
  associative: `(x*y)*z = x*(y*z)` for all `x, y, z`;
  anti-associative: `(x*y)*z ≠ x*(y*z)` for all `x, y, z`;
  commutative: `x*y = y*x` for all `x ≠ y`;
  anti-commutative: `x*y ≠ y*x` for all `x ≠ y`.
  The sequence counts operations that are associative, not commutative, not anti-associative
  and anti-commutative.
* A set of order `n` is `Fin n`; a closed binary operation is a function
  `Fin n → Fin n → Fin n`.
* Two operations `*` and `∘` are isomorphic if some bijection `σ` of `Fin n` satisfies
  `σ (a * b) = σ a ∘ σ b` for all `a, b`. The number of isomorphism classes is the cardinality of
  the quotient of the set of admissible operations by this relation (an equivalence relation).
* `A000005(n)` is `(Nat.divisors n).card`.
* Brute force over all operations gives `a(2) = 2`, `a(3) = 2`, matching the OEIS data.
-/

namespace OMA.S_oeis_a079243

/-- `(x*y)*z = x*(y*z)` for all `x, y, z`. -/
def IsAssoc {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y z, op (op x y) z = op x (op y z)

/-- `(x*y)*z ≠ x*(y*z)` for all `x, y, z`. -/
def IsAntiAssoc {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y z, op (op x y) z ≠ op x (op y z)

/-- `x*y = y*x` for all `x ≠ y`. -/
def IsComm {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y, x ≠ y → op x y = op y x

/-- `x*y ≠ y*x` for all `x ≠ y`. -/
def IsAntiComm {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y, x ≠ y → op x y ≠ op y x

/-- The operations counted by A079243. -/
def Admissible (n : ℕ) : Type :=
  {op : Fin n → Fin n → Fin n //
    IsAssoc op ∧ ¬ IsComm op ∧ ¬ IsAntiAssoc op ∧ IsAntiComm op}

/-- Two operations are isomorphic if a bijection of the underlying set carries one to the other. -/
def Iso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (op a b) = op' (σ a) (σ b)

/-- `a(n)`: the number of isomorphism classes of admissible operations on a set of order `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card (Quot (fun p q : Admissible n => Iso p.1 q.1))

/-- Conjecture: `a(n) = A000005(n)` for `n > 1`. -/
theorem main : ∀ n : ℕ, 1 < n → a n = (Nat.divisors n).card := by
  sorry

end OMA.S_oeis_a079243
