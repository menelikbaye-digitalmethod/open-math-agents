import Mathlib

/-!
# When is Conway's nim-multiplication table singular?

Source: https://mathoverflow.net/questions/513363
Credit: @lightsmite

Let `a ⊗ b` be Conway's nim-multiplication on `ℕ`, defined recursively by
`a ⊗ b = mex {(a' ⊗ b) ⊕ (a ⊗ b') ⊕ (a' ⊗ b') : 0 ≤ a' < a, 0 ≤ b' < b}`, where `⊕` is XOR and
`mex S` is the least non-negative integer not in `S`. Let `M_n` be the `n × n` matrix with entries
`i ⊗ j` for `1 ≤ i, j ≤ n`, the entries read as ordinary integers, and consider `det M_n` over `ℚ`.
Philip Weiss (MathOverflow question 513363, July 2026) computed that for `n ≤ 1260`, `det M_n = 0` exactly
for `n ∈ [19,28] ∪ {43,44} ∪ {55} ∪ [259,508] ∪ [517,764] ∪ [773,1018] ∪ [1035,1161]`, and that
`M_n` is nonsingular at every other tested `n ≤ 2048`. With `q_k = 2^(2^k)`, they conjecture:

* `M_n` is nonsingular for all `1162 ≤ n ≤ 65538`, and the next singular interval is exactly
  `[q_4 + 3, 2 q_4 - 4] = [65539, 131068]`;
* the maximal corank in the range following `q` (for `q = q_k`, `k ≥ 2`) is `q/4 - 1`, attained at
  `n = 3q/2 - 1` (giving `3` at `n = 23`, `63` at `n = 383`, and predicting `16383` at `n = 98303`).

Formalization notes.
* `nimMul` is the recursive mex definition above, with `mex S = sInf {m | m ∉ S}`.
* `M n` is indexed by `Fin n`; entry `(i, j)` is `(i + 1) ⊗ (j + 1)`, cast to `ℚ`.
  The corank is `n - rank (M n)` (rank over `ℚ`).
* "The next singular interval is exactly `[65539, 131068]`" is stated as: `det M_n = 0` for every
  `n` in that interval, and `det M_131069 ≠ 0` (the left end is maximal by the first clause,
  which covers `n = 65538`).
* "The range following `q_k`" is read as `q_k ≤ n < q_(k+1)`: by the source, the singular `n`
  occur only in a finite range after each `q_k`, and the data place every singular `n` with
  `16 ≤ n < 256` after `q_2` and those with `256 ≤ n ≤ 2048` after `q_3`. The second clause is
  stated for every `k ≥ 2`, as the source states it as a rule for each `q`.
* Validation: a direct implementation of this mex recursion reproduces `2 ⊗ 2 = 3`,
  `16 ⊗ 16 = 24`, the singular set `[19,28] ∪ {43,44} ∪ {55} ∪ [259, …)` for `n ≤ 300`, maximal
  corank `3` on `[16, 256)` attained only at `n = 23`, and corank `63` at `n = 383`.
-/

namespace OMA.S_mo_513363

/-- Conway's nim-multiplication on `ℕ`:
`a ⊗ b = mex {(a' ⊗ b) ⊕ (a ⊗ b') ⊕ (a' ⊗ b') : a' < a, b' < b}`. -/
noncomputable def nimMul (a b : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ a' < a, ∀ b' < b, (nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b') ≠ m}
termination_by a + b

/-- The nim times table `M_n`: entry `(i, j)` is `(i + 1) ⊗ (j + 1)`, as a rational number. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (nimMul (i.val + 1) (j.val + 1) : ℚ)

/-- The corank `n - rank M_n` of the nim times table. -/
noncomputable def corank (n : ℕ) : ℕ := n - (M n).rank

/-- The Fermat 2-power `q_k = 2^(2^k)`. -/
def q (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem main :
    ((∀ n, 1162 ≤ n → n ≤ 65538 → (M n).det ≠ 0) ∧
      (∀ n, q 4 + 3 ≤ n → n ≤ 2 * q 4 - 4 → (M n).det = 0) ∧
      (M (2 * q 4 - 3)).det ≠ 0) ∧
    (∀ k, 2 ≤ k →
      corank (3 * q k / 2 - 1) = q k / 4 - 1 ∧
      ∀ n, q k ≤ n → n < q (k + 1) → corank n ≤ q k / 4 - 1) := by
  sorry

end OMA.S_mo_513363
