import Mathlib

/-!
# OEIS A058129: monoids of order n against semigroups and labeled monoids

Source: https://oeis.org/A058129
`a(n)` is the number of nonisomorphic monoids (semigroups with identity) of order `n` (offset 0,
terms 0, 1, 2, 7, 35, 228, 2237, ...). A027851(n) is the number of nonisomorphic semigroups of
order `n` (offset 0, terms 1, 1, 5, 24, 188, ...), and A058153(n) the number of labeled monoids of
order `n` (offset 1, terms 1, 4, 33, 624, ...).
Conjectures (Elijah Beregovsky, May 13 2025): `a(n) = A027851(n-1)*(1+o(1))` (see Koubek and Rödl),
and `a(n) = A058153(n)/n! * (1+o(1))` (see Grillet).

Conventions. A semigroup on `Fin n` is an associative multiplication table
`Fin n → Fin n → Fin n`, and a monoid one with a two-sided identity. Labeled monoids of order `n`
are the monoid tables on `Fin n`. Two tables are isomorphic when a permutation of `Fin n` carries
one product to the other (isomorphism only, not anti-isomorphism: this is what gives
A027851(2) = 5), and nonisomorphic structures are counted as `Nat.card` of the quotient by this
relation (an equivalence relation, so `Quot` gives its classes). `x(n) = y(n)*(1+o(1))` is
`Asymptotics.IsEquivalent` at `atTop` (`x - y = o(y)`), over `ℝ`. Both conjectures are stated, as
a conjunction. By brute force these definitions give A027851(0..3) = 1, 1, 5, 24,
`a(0..4) = 0, 1, 2, 7, 35` and A058153(1..4) = 1, 4, 33, 624.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a058129

open Asymptotics Filter

/-- An associative multiplication table on `Fin n`. -/
def IsSemigroupTable {n : ℕ} (f : Fin n → Fin n → Fin n) : Prop :=
  ∀ x y z, f (f x y) z = f x (f y z)

/-- An associative multiplication table on `Fin n` with a two-sided identity. -/
def IsMonoidTable {n : ℕ} (f : Fin n → Fin n → Fin n) : Prop :=
  IsSemigroupTable f ∧ ∃ e, ∀ x, f e x = x ∧ f x e = x

/-- Two tables are isomorphic: a permutation `π` with `π (f x y) = g (π x) (π y)`. -/
def Iso {n : ℕ} (f g : Fin n → Fin n → Fin n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ x y, π (f x y) = g (π x) (π y)

/-- A027851: the number of nonisomorphic semigroups of order `n`. -/
noncomputable def semigroups (n : ℕ) : ℕ :=
  Nat.card (Quot (fun f g : {f : Fin n → Fin n → Fin n // IsSemigroupTable f} => Iso f.1 g.1))

/-- A058129: the number of nonisomorphic monoids of order `n`. -/
noncomputable def monoids (n : ℕ) : ℕ :=
  Nat.card (Quot (fun f g : {f : Fin n → Fin n → Fin n // IsMonoidTable f} => Iso f.1 g.1))

/-- A058153: the number of labeled monoids of order `n`. -/
noncomputable def labeledMonoids (n : ℕ) : ℕ :=
  Nat.card {f : Fin n → Fin n → Fin n // IsMonoidTable f}

theorem main :
    (fun n => (monoids n : ℝ)) ~[atTop] (fun n => (semigroups (n - 1) : ℝ)) ∧
      (fun n => (monoids n : ℝ)) ~[atTop]
        (fun n => (labeledMonoids n : ℝ) / (n.factorial : ℝ)) := by
  sorry

end OMA.S_oeis_a058129
