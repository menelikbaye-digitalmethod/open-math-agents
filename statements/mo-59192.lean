import Mathlib

/-!
# Partitions with no even part repeated, modulo 4

`A001935(n)` is the number of partitions of `n` in which no even part is repeated
(defined below by the usual recursion on the largest allowed part size). The question
recalls (with a proof by Zaimi) the congruence `σ(8n+1) ≡ A001935(n) (mod 4)`, and observes
numerically (up to `10^7`) that `A001935(9n+4) ≡ 0` and `A001935(9n+7) ≡ 0 (mod 4)`.

This statement formalizes only finite checks of these recalled facts: the congruence
`σ(8n+1) ≡ A001935(n) (mod 4)` for `n < 20`, and the vanishing mod 4 of `A001935(9n+4)` and
`A001935(9n+7)` for `n < 3`. The algorithmic question (is `σ(m) mod 4` computable in time
polynomial in `log m`) is not formalized.

Source: https://mathoverflow.net/questions/59192

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_59192

/-- `pc k n`: the number of partitions of `n` into parts of size at most `k` in which no even part
is repeated. Recursion on the largest allowed part size `k + 1`: choose its multiplicity `j`
(at most `1` when `k + 1` is even), the rest of the partition uses parts of size at most `k`. -/
def pc : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n =>
    ∑ j ∈ Finset.range (n / (k + 1) + 1),
      if (k + 1) % 2 = 0 ∧ 2 ≤ j then 0 else pc k (n - j * (k + 1))

/-- `A001935(n)`: the number of partitions of `n` in which no even part is repeated. -/
def a001935 (n : ℕ) : ℕ := pc n n

/-- Sanity control: the first values `1, 1, 2, 3, 4, 6, 9, 12` of A001935. -/
example : (List.range 8).map a001935 = [1, 1, 2, 3, 4, 6, 9, 12] := by decide +kernel

theorem main :
    (∀ n ∈ Finset.range 20,
        (((ArithmeticFunction.sigma 1 (8 * n + 1) : ℕ) : ZMod 4) = (a001935 n : ZMod 4))) ∧
    (∀ n ∈ Finset.range 3, (a001935 (9 * n + 4) : ZMod 4) = 0 ∧ (a001935 (9 * n + 7) : ZMod 4) = 0) := by
  sorry

end OMA.S_mo_59192
