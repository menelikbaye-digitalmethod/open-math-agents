import Mathlib

/-!
# OEIS A262896

Source: https://oeis.org/A262896

OEIS: "for some n this might not even be finite, if it happens that contrary to its conjectured
nature, A259934 is not the unique infinite component".

Formalized: if A259934 is the unique infinite branch, then the set defining each a(n) is finite.

`t` and `S` are the exact objects used in the theorem. `a` is only a table of the first eight
listed OEIS terms (0 afterwards). It is not a definition of the whole sequence.
-/

namespace OMA.S_oeis_a262896

/-- A049820. -/
def f (k : ℕ) : ℕ := k - k.divisors.card

/-- `x` has infinitely many descendants. -/
def Inf' (x : ℕ) : Prop := {k : ℕ | ∃ j, f^[j] k = x}.Infinite

/-- A259934: the lexicographically earliest infinite branch starting at 0. -/
noncomputable def t : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {y : ℕ | t n < y ∧ f y = t n ∧ Inf' y}

/-- Leaves (A045765) reaching `t n` without visiting a later trunk term. -/
def S (n : ℕ) : Set ℕ :=
  {k : ℕ | (∀ m, f m ≠ k) ∧ ∃ j, f^[j] k = t n ∧ ∀ i ≤ j, ∀ m, n < m → f^[i] k ≠ t m}

/-- The exact value of A262896 (noncomputable). -/
noncomputable def aExact (n : ℕ) : ℕ := by
  classical
  exact if S n = ∅ then t n else sSup (S n)

/-- Table of initial terms only. -/
def a (n : ℕ) : ℕ := [8, 2, 79, 12, 18, 40, 30, 140].getD n 0

theorem main : (∀ s : ℕ → ℕ, s 0 = 0 → (∀ n, s n < s (n + 1) ∧ f (s (n + 1)) = s n) → s = t) →
    ∀ n, (S n).Finite := by
  sorry

end OMA.S_oeis_a262896
