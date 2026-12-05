import Mathlib

/-!
# Derivative of Class number of real quadratic fields

Source: https://mathoverflow.net/questions/114434
Credit: @xor2k

The question (MathOverflow 114434) reads, in the parts that pose the claim:
  Let $\Delta$ be a fundamental quadratic discriminant, set $N = |\Delta|$, and define the Fekete
  polynomials $F_N(X) = \sum_{a=1}^N (\frac{\Delta}{a}) X^a$. Define $f_N(X) = \frac{F_N(X)}{X^N-1}$.
  [...]
  If $\Delta > 0$, then $f_N(1) = 0$, which suggests looking at the first derivative. Here we find
  that $f_N'(1)$ is always even, so we set $f_N'(1) = - 2 h$ and get
  $$ h = \frac{\sum_{a=1}^{N-1} \frac{a(a-1)}2 (\frac{\Delta}a)}N . $$
  [...]
  So I guess my question is whether there is such a mysterious group (connected to real quadratic
  number fields) with order $h$. Even a proof that $h \ne 0$ would be welcome, since in the case of
  negative discriminants this is equivalent to the nonvanishing of Dirichlet's L-function at
  $s = 1$.

What is stated: the sentence 'Even a proof that $h \ne 0$ would be welcome', that is, for every
fundamental discriminant `Δ > 0` (written as the natural number `N = Δ`)
  `∑_{a=1}^{N-1} a (a - 1) (Δ / a) ≠ 0`,
where `(Δ / a)` is the Kronecker symbol.

Reading choices.
* The sum. The displayed formula gives `h = S / (2 N)` with `S = ∑_{a=1}^{N-1} a (a - 1) (Δ / a)`,
  while the table of the post (N = 12, 13, 17, ... with h = 1, 1, 2, ...) equals `S / (4 N)`
  (for instance `S = 48` for `N = 12`): the formula and the table differ by a factor 2. The
  nonvanishing of `h` does not depend on such a factor, so `main` states `S ≠ 0`, with integer terms
  and no division.
* Fundamental discriminant: the discriminant of a quadratic number field, that is `D ≠ 1` and either
  `D ≡ 1 mod 4` with `D` squarefree, or `D = 4 m` with `m ≡ 2` or `3 mod 4` and `m` squarefree
  (`IsFundamentalDiscriminant`). The value `D = 1` is excluded: it belongs to no quadratic field (the
  post speaks of the corresponding quadratic number fields), and for it the sum is empty.
* Kronecker symbol: Mathlib has the Jacobi symbol `jacobiSym` but no Kronecker symbol, so it is
  defined here by the standard formula (`kronecker`, two short definitions): for `a ≥ 1` written as
  `a = 2 ^ e * m` with `m` odd, `(D / a) = (D / 2) ^ e * (D / m)`, where `(D / m)` is the Jacobi
  symbol and `(D / 2)` is `0` for even `D`, `1` for `D ≡ 1, 7 mod 8` and `-1` for `D ≡ 3, 5 mod 8`.
  Only arguments `1 ≤ a < N` occur; the value of the definition at `a = 0` is not used.
* Only `Δ > 0` is stated, because the post defines `h` by this formula for positive discriminants
  only (for `Δ < 0` it uses the class number formula).

Not stated: the main question of the post (whether a group of order `h` exists), which is not a
precise claim; the parity and divisibility remarks ('h is odd if and only if ...', divisibility by
`2^(n-2)`), which do not agree with the table of the post (for example `h = 1` for `N = 12`) and
are separate claims; the numerical observations on `h_2(N)` and `h_3(N)` in the edit.

The edit of the post identifies the numbers with the generalized Bernoulli numbers `B_{2,χ}` of the
quadratic character of conductor `N` (after a remark of Rene Schoof), but it does not state that
they are nonzero. With that identification the nonvanishing is the classical fact that
`L(-1, χ) = - B_{2,χ} / 2` is nonzero for an even primitive character, by the functional equation
and `L(2, χ) ≠ 0`. The page had no answers in the public data dump of April 2024; later answers and
edits were not seen.
-/

namespace OMA.S_mo_114434

/-- The Kronecker symbol `(D / 2)`: `0` if `D` is even, `1` if `D ≡ 1, 7 mod 8`, `-1` if
`D ≡ 3, 5 mod 8`. -/
def kroneckerTwo (D : ℤ) : ℤ :=
  if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1

/-- The Kronecker symbol `(D / a)` for a natural number `a ≥ 1`: with `a = 2 ^ e * m`, `m` odd
(`e = a.factorization 2`), it is `(D / 2) ^ e` times the Jacobi symbol `(D / m)`. -/
def kronecker (D : ℤ) (a : ℕ) : ℤ :=
  kroneckerTwo D ^ a.factorization 2 * jacobiSym D (a / 2 ^ a.factorization 2)

/-- `D` is a fundamental discriminant (the discriminant of a quadratic number field): `D ≠ 1` and
either `D ≡ 1 mod 4` is squarefree, or `D = 4 m` with `m` squarefree and `m ≡ 2` or `3 mod 4`. -/
def IsFundamentalDiscriminant (D : ℤ) : Prop :=
  D ≠ 1 ∧ ((D % 4 = 1 ∧ Squarefree D) ∨
    (D % 4 = 0 ∧ Squarefree (D / 4) ∧ ((D / 4) % 4 = 2 ∨ (D / 4) % 4 = 3)))

/-- For every positive fundamental discriminant `Δ = N`, the sum
`∑_{a=1}^{N-1} a (a - 1) (Δ / a)` (which is `2 N h` for the `h` of the post) is not zero. -/
theorem main : ∀ N : ℕ, IsFundamentalDiscriminant (N : ℤ) →
    ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * ((a : ℤ) - 1) * kronecker (N : ℤ) a ≠ 0 := by
  sorry

end OMA.S_mo_114434
