import Mathlib

/-!
# Degree of a vertex in the power graph of `ℤ/nℤ`

Source: https://mathoverflow.net/questions/397273
Credit: @marcusbuffett

Question (MathOverflow 397273, 2021). In the power graph `𝒫(ℤₙ)` two distinct elements are
adjacent when one is a power (here: a multiple) of the other. The asker quotes, from the paper
"A note on the power graph of a finite group", the degree formula
`deg(x) = φ(o(x)) - 2 + ∑_{o(x) ∣ d ∣ n} φ(d)` and asks how it is obtained.

`main` answers this by giving the degree of every vertex and showing that the quoted formula does
not hold as stated:
* for every `n ≥ 1` and `x ∈ ℤₙ` of order `o = o(x)`,
  `deg(x) = ∑_{o ∣ d ∣ n} φ(d) + o - φ(o) - 1`
  (the elements whose order is a multiple of `o`, plus the `o - φ(o)` elements of `⟨x⟩` of
  smaller order, minus `x` itself);
* the quoted formula `φ(o(x)) - 2 + ∑_{o(x) ∣ d ∣ n} φ(d)` fails for some `n` and `x` (for
  instance `n = 5`, `x = 1`, where `𝒫(ℤ₅)` is complete and `deg(1) = 4`, not `6`).

Conventions:
* `ℤₙ` is `ZMod n`, `o(x)` is `addOrderOf x`, `φ` is `Nat.totient`, and the sums run over the
  divisors `d` of `n` with `o(x) ∣ d`.
* `PowAdj x y` is adjacency in the power graph: `x ≠ y` and `y = k • x` or `x = k • y` for some
  natural number `k`. The degree of `x` is the number of `y` with `PowAdj x y`.
* All subtractions are in `ℕ`. In the first formula the sum contains the term `φ(o)`, so the
  subtractions never truncate.
-/

namespace OMA.S_mo_397273

/-- Adjacency in the power graph of `ZMod n`: distinct, and one is a multiple of the other. -/
def PowAdj {n : ℕ} (x y : ZMod n) : Prop :=
  x ≠ y ∧ ((∃ k : ℕ, y = k • x) ∨ (∃ k : ℕ, x = k • y))

/-- The degree of `x` in the power graph of `ℤₙ` is `∑_{o(x) ∣ d ∣ n} φ(d) + o(x) - φ(o(x)) - 1`,
and the formula `φ(o(x)) - 2 + ∑_{o(x) ∣ d ∣ n} φ(d)` quoted in the question is not correct in
general. -/
theorem main :
    (∀ n : ℕ, 0 < n → ∀ x : ZMod n,
      Nat.card {y : ZMod n // PowAdj x y} =
        (∑ d ∈ n.divisors.filter (addOrderOf x ∣ ·), d.totient) + addOrderOf x -
          (addOrderOf x).totient - 1) ∧
    ¬ (∀ n : ℕ, 0 < n → ∀ x : ZMod n,
      Nat.card {y : ZMod n // PowAdj x y} =
        (addOrderOf x).totient - 2 + ∑ d ∈ n.divisors.filter (addOrderOf x ∣ ·), d.totient) := by
  sorry

end OMA.S_mo_397273
