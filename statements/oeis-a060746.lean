import Mathlib

/-!
# OEIS A060746: the rational part of the constant Laurent coefficient of `Γ` at `-n`

Source: https://oeis.org/A060746
A060746 is the absolute value of the numerator of the non-Euler-constant term of the Laurent
expansion of the Gamma function at `s = -n` (offset 0): 0, 1, 3, 11, 25, 137, 49, 121, 761, ...
The entry's example: at `s = -4`, `Γ(s) = (1/24) (s + 4)^(-1) + (25/288 - γ/24) + O(s + 4)`, so
`a(4) = 25`. Conjectures in the entry: `a(n) = lcm(Wolstenholme(n), n!)/n!`, cf. A007406
(Vladeta Jovovic, May 20 2004); the equivalent form `a(n) = numerator(harmonic(n)/(n-1)!)` for
`n ≥ 1` (Peter Luschny, May 13 2023); and, for `n ≥ 2`, `a(n)` is the numerator of
`H(n)/((n-1)! H(n-1))`, `H(n) = ∑_{k=1}^{n} 1/k` (Gary Detlefs, Sep 09 2010). The entry adds
(Natalia L. Skirrow, Jun 07 2026) that the conjectures hold, with a proof sketch; the sketch
derives Jovovic's form `a(n) = numerator(H(n)/n!)`, but its final claim
`gcd(denominator(H(n)), n) = n` fails at `n = 6` (`H(6) = 49/20`), so the Luschny and Detlefs
forms are not established there.

Conventions. The Laurent expansion is taken along the real line: `r` is the limit of
`(s + n) Γ(s)` and `c` the limit of `Γ(s) - r/(s + n)` as `s → -n`, `s ≠ -n`, so `r` is the
residue and `c` the constant coefficient. The entry's examples and derivation give
`r = (-1)^n/n!` and `c = r (H(n) - γ)`, `γ` the Euler-Mascheroni constant (numerical check for
`n ≤ 6`), so the non-Euler-constant term is the rational `A` with `c = A - r γ`, and
`a(n) = |num A|`. This fixes `A` without assuming `γ` is irrational (an open problem).
`Wolstenholme(n)` is read as A001008(n), the numerator of `H(n)`: A001008 was titled Wolstenholme
numbers until 2016 (the formula is from 2004), and the entry's proof sketch reads Jovovic's
formula as `a(n) = numerator(H(n)/n!)`. The pointer A007406 (numerators of `∑_{k=1}^{n} 1/k^2`,
the Wolstenholme numbers in today's naming) does not fit the terms:
`lcm(A007406(2), 2!)/2! = 5`, but `a(2) = 3`. Jovovic's formula has no stated range and is stated
for all `n ≥ 0`, with `A001008(0) = 0` from the empty sum `H(0) = 0` (both sides are `0` at
`n = 0`). `harmonic n` is Mathlib's `H(n)`. `numerator(H(n)/n!)` reproduces the 31 listed terms
and agrees with all three formulas for `n ≤ 1500` (Python check; the three right-hand sides
below, evaluated in Lean, give the listed terms in their ranges).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a060746

open Filter Topology

/-- `A` is the non-Euler-constant term of `Γ` at `s = -n`: the constant Laurent coefficient is
`A - r γ`, where `r` is the residue (both limits taken as `s → -n`, `s ≠ -n`). -/
def IsNonEulerTerm (n : ℕ) (A : ℚ) : Prop :=
  ∃ r : ℝ,
    Tendsto (fun s : ℝ => (s + n) * Real.Gamma s) (𝓝[≠] (-(n : ℝ))) (𝓝 r) ∧
    Tendsto (fun s : ℝ => Real.Gamma s - r / (s + n)) (𝓝[≠] (-(n : ℝ)))
      (𝓝 ((A : ℝ) - r * Real.eulerMascheroniConstant))

/-- A001008, extended by `A001008(0) = 0`: the numerator of the harmonic number `H(n)`. -/
def a001008 (n : ℕ) : ℕ := (harmonic n).num.natAbs

theorem main :
    ∀ n : ℕ, ∃ A : ℚ, IsNonEulerTerm n A ∧
      A.num.natAbs = Nat.lcm (a001008 n) n.factorial / n.factorial ∧
      (1 ≤ n → (A.num.natAbs : ℤ) = (harmonic n / ((n - 1).factorial : ℚ)).num) ∧
      (2 ≤ n → (A.num.natAbs : ℤ) =
        (harmonic n / (((n - 1).factorial : ℚ) * harmonic (n - 1))).num) := by
  sorry

end OMA.S_oeis_a060746
