import Mathlib

/-!
# A binomial identity with Euler numbers

The question proves by induction, for `m ≥ 2`, the identity
`∑_{j=0}^{n-1} 2^{2m(n-j)} E_{2j} binom(2n, 2j) = 2 ∑_{j=1}^{2^{m-1}} (-1)^j (2j-1)^{2n}`
where `E_{2j}` are the Euler numbers (`E_0 = 1, E_2 = -1, E_4 = 5, E_6 = -61, ...`).

This statement formalizes only the finite special cases `m ∈ {2, 3, 4}` and `n ≤ 7` of this
identity (the general identity in `m` and `n` and the asymptotic claim (2) with general `r` are not
formalized). The Euler numbers are defined by the standard recurrence coming from
`sech x = ∑ E_n x^n / n!`, namely `E_0 = 1` and `∑_{k=0}^{n} binom(2n, 2k) E_{2k} = 0` for
`n ≥ 1`; `eulList n` is the list `[E_0, E_2, ..., E_{2n}]`.

Source: https://mathoverflow.net/questions/314219

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_314219

/-- `eulList n = [E_0, E_2, ..., E_{2n}]`, built from the recurrence
`E_{2n} = - ∑_{k<n} binom(2n, 2k) E_{2k}`. -/
def eulList : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
    eulList n ++ [-(∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * (n + 1)) (2 * k) : ℕ) : ℤ) * (eulList n).getD k 0)]

/-- The Euler number `E_{2j}`. -/
def euler2 (j : ℕ) : ℤ := (eulList j).getD j 0

/-- Sanity controls: `E_0, E_2, E_4, E_6 = 1, -1, 5, -61`. -/
example : (euler2 0, euler2 1, euler2 2, euler2 3) = (1, -1, 5, -61) := by decide +kernel

/-- The identity (1) of the question for given `m` and `n`. -/
abbrev Ident (m n : ℕ) : Prop :=
  ∑ j ∈ Finset.range n, (2 : ℤ) ^ (2 * m * (n - j)) * euler2 j * ((Nat.choose (2 * n) (2 * j) : ℕ) : ℤ) =
    2 * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ (m - 1)), (-1 : ℤ) ^ j * ((2 * (j : ℤ) - 1) ^ (2 * n))

theorem main : ∀ m ∈ Finset.Icc 2 4, ∀ n ∈ Finset.range 8, Ident m n := by sorry

end OMA.S_mo_314219
