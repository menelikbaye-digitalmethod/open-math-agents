import Mathlib

/-!
# OEIS A244331: binary lengths of the high-water marks of the continued fraction of the base-2 Champernowne constant

Source: https://oeis.org/A244331
Credit: Sudharsan Rajendiran

A244331(n) (offset 1) is the number of binary digits in the n-th high-water mark (record) of the
terms of the continued fraction of the base-2 Champernowne constant
`C = 0.1 10 11 100 101 110 111 ...` (binary). Sean A. Irvine conjectured (Jul 16 2022) that
A244331 is the sequence of partial sums of A296965, i.e. `a(n) = A296965(0) + ... + A296965(n-1)`,
where A296965 is `0, 1, 2, 6, 14, 30, ...` (`A296965(k) = 2^k - 2` for `k ≥ 2`). The entry also
states (as formulas that it appears hold) that for `n ≥ 4`, `a(n) = 2^n - 2n + 1`, and
`a(n) = NCD(n) - 2 NCD(n-1) - 3n + 4` where `NCD(N) = (Sum_{m=1..N} m 2^(m-1)) - N`.
We state all three as a conjunction.

Conventions: `C = Sum_{k ≥ 1} k / 2^(L k)`, where `L k` is the total number of binary digits of
`1, ..., k` (this places the binary digits of `1, 2, 3, ...` one after another after the point).
The continued fraction terms are `t 0 = ⌊C⌋` (the integer part, here `0`) and `t (i + 1)` = the
`i`-th partial denominator of `GenContFract.of C` (with junk value `0` if the continued fraction
were finite). A high-water mark is a term `t i` with `t j < t i` for all `j < i`; the n-th one
(n ≥ 1) is `t (Nat.nth IsRecord (n - 1))`, so the first is `t 0 = 0`, which has `0` binary digits
(`Nat.digits 2 0 = []`), matching a(1) = 0.
-/

namespace OMA.S_oeis_a244331

/-- Total number of binary digits of `1, 2, ..., k`. -/
def L (k : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 k, (Nat.digits 2 j).length

/-- The base-2 Champernowne constant `0.1 10 11 100 101 ...` (binary). -/
noncomputable def C : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / 2 ^ L (k + 1)

/-- The terms of the (simple) continued fraction of `C`: `t 0` is the integer part and `t (i+1)`
is the `i`-th partial denominator (junk `0` if it does not exist). -/
noncomputable def t (i : ℕ) : ℕ :=
  match i with
  | 0 => ⌊(GenContFract.of C).h⌋₊
  | i + 1 =>
    match (GenContFract.of C).partDens.get? i with
    | some b => ⌊b⌋₊
    | none => 0

/-- Index `i` carries a high-water mark: `t i` exceeds every earlier term. -/
def IsRecord (i : ℕ) : Prop := ∀ j < i, t j < t i

/-- A244331(n): the number of binary digits of the n-th high-water mark (n ≥ 1). -/
noncomputable def a (n : ℕ) : ℕ := (Nat.digits 2 (t (Nat.nth IsRecord (n - 1)))).length

/-- A296965: `0, 1`, then `2^k - 2` for `k ≥ 2`. -/
def b (k : ℕ) : ℕ := if k = 0 then 0 else if k = 1 then 1 else 2 ^ k - 2

/-- `NCD(N) = (Sum_{m=1..N} m 2^(m-1)) - N`. -/
def NCD (N : ℕ) : ℤ := (∑ m ∈ Finset.Icc 1 N, (m : ℤ) * 2 ^ (m - 1)) - N

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = ∑ k ∈ Finset.range n, b k) ∧
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = 2 ^ n - 2 * n + 1) ∧
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = NCD n - 2 * NCD (n - 1) - 3 * n + 4) := by
  sorry

end OMA.S_oeis_a244331
