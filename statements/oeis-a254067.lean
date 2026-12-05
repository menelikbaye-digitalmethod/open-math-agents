import Mathlib

/-!
# A254067: Rectangular array A read by upward antidiagonals in which the entry in row n and column k is defined by A(n,k) = S(4*A257499(n,k) - 3), n,k >= 1, where the function S is as defined in A257480.

Source: https://oeis.org/A254067
Credit: @timlantin (AI-assisted: drafted with Claude Code)

## Problem statement

The comment section of A254067 (L. Edson Jeffery, May 02 2015; offset 1) reads:

> Conjecture: Arranging the sequence in ascending order gives A189707 (positions of 0 in
> A189706).

The sequences involved:

* A257499: "Array A read by upward antidiagonals in which the entry in row n and column k is
  defined by A(n,k) = (1 + 2^n*(6*k-3+2*(-1)^n))/3, n,k >= 1."
* A257480: "S(n) = (3 + (3/2)^v(1 + F(4*n - 3))*(1 + F(4*n - 3)))/6, n >= 1, where
  F(x) = (3*x + 1)/2^v(3*x + 1) for x odd, and v(y) denotes the 2-adic valuation of y."
* A254067: the array `A(n,k) = S(4*A257499(n,k) - 3)`, `n, k >= 1`
  (first row 1, 4, 7, 10, ...; second row 8, 17, 26, 35, ...; third row 5, 32, 59, 86, ...).
* A189706 (Clark Kimberling, Apr 25 2011; offset 1): "Fixed point of the morphism 0->011,
  1->001." (0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, ...)
* A189707 (offset 1): "Positions of 0 in A189706" (1, 4, 5, 7, 8, 10, 13, 16, 17, 19, ...).

## Conventions

* The function `S`. The name of A254067 says "S as defined in A257480", and A257480 already has
  the substitution `x = 4*n - 3` built into its `S(n)`. The Mathematica program of A254067
  settles which function is meant:

  `v[x_] := IntegerExponent[x, 2]; f[x_] := (3*x + 1)/2^v[3*x + 1];`
  `s[x_] := (3 + (3/2)^v[1 + f[x]] (1 + f[x]))/6;`
  `A257499[n_, k_] := (1 + 2^n*(6*k - 3 + 2*(-1)^n))/3;`
  `A254067[n_, k_] := s[4*A257499[n, k] - 3]`

  So `S(x) = (3 + (3/2)^v(1 + F(x)) * (1 + F(x)))/6` as a function of the odd number `x`, and
  `A(n,k) = S(4*A257499(n,k) - 3) = A257480(A257499(n,k))`. This is the reading that reproduces
  the data of the entry (for example `A(1,2) = S(17) = 4`). The definitions below transcribe
  that program: `v` is `padicValInt 2`, the two divisions by 3 and by a power of 2 are exact
  integer divisions, and `S` takes values in `ℚ` because of the factor `(3/2)^v`.
  The entry also states the closed form `A(n,k) = (3 + 3^n*(6*k - 3 + 2*(-1)^n))/6`; it is not
  used here, the array is defined from its primary definition.
* The fixed point of the morphism is the limit of the iterates of the morphism on the word `0`,
  as in the Mathematica program of A189706 (`Nest[Flatten[# /. {0->{0,1,1}, 1->{0,0,1}}] &,
  {0}, 5]`). The morphism sends `0` to a word that starts with `0` and has length 3, so each
  iterate is a proper prefix of the next and the `n`-th iterate has length `3^n ≥ n + 1`. Hence
  the `n`-th term (offset 1) of the fixed point is entry `n - 1` of the `n`-th iterate.
* "Arranging the sequence in ascending order gives A189707". A189707 lists the positions of 0
  in A189706 in increasing order, each once. So the claim is that the terms of the array are
  exactly the positions of 0 in A189706, and that no value occurs twice in the array. The
  statement has two parts: every entry `A(n,k)` with `n, k ≥ 1` is a position of 0, and every
  position of 0 is `A(n,k)` for exactly one pair `(n, k)` with `n, k ≥ 1`.
-/

namespace OMA.S_oeis_a254067

/-- `F(x) = (3*x + 1)/2^v(3*x + 1)`, where `v` is the 2-adic valuation. -/
def F (x : ℤ) : ℤ := (3 * x + 1) / 2 ^ padicValInt 2 (3 * x + 1)

/-- `S(x) = (3 + (3/2)^v(1 + F(x)) * (1 + F(x)))/6`. -/
def S (x : ℤ) : ℚ := (3 + (3 / 2 : ℚ) ^ padicValInt 2 (1 + F x) * ((1 + F x : ℤ) : ℚ)) / 6

/-- A257499: `(1 + 2^n*(6*k - 3 + 2*(-1)^n))/3`, an exact division for `n, k ≥ 1`. -/
def A257499 (n k : ℕ) : ℤ := (1 + 2 ^ n * (6 * (k : ℤ) - 3 + 2 * (-1) ^ n)) / 3

/-- A254067: the array `A(n,k) = S(4*A257499(n,k) - 3)`, `n, k ≥ 1`. -/
def A (n k : ℕ) : ℚ := S (4 * A257499 n k - 3)

/-- The morphism `0 → 011, 1 → 001`. -/
def phi : ℕ → List ℕ
  | 0 => [0, 1, 1]
  | _ => [0, 0, 1]

/-- The `m`-th iterate of the morphism `phi` on the one-letter word `0`. -/
def iter (m : ℕ) : List ℕ :=
  (fun l : List ℕ => l.flatMap phi)^[m] [0]

/-- A189706 (offset 1): the fixed point of `0 → 011, 1 → 001`. -/
def A189706 (n : ℕ) : ℕ := (iter n).getD (n - 1) 0

theorem main :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∃ x : ℕ, 1 ≤ x ∧ A n k = (x : ℚ) ∧ A189706 x = 0) ∧
    (∀ x : ℕ, 1 ≤ x → A189706 x = 0 →
      ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ A p.1 p.2 = (x : ℚ)) := by
  sorry

end OMA.S_oeis_a254067
