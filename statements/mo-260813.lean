import Mathlib.Data.Nat.Basic

/-!
# Occurrence of simultaneous small remainders?

Source: https://mathoverflow.net/questions/260813
Credit: @yhay81

In a comment on an answer, the asker tests the answer's discrepancy heuristic on
`a = 22`, `b = 27`, the prime `q = a² + b² = 1213`, `c₁ = b² - a² = 245` and `c₂ = 2ab = 1188`,
and argues: "the discrepancy of the sequence is at most `1/min(c₁, c₂) = 1/245`. So there should
be a common integer `m` such that `m·245 mod 1213` and `m·1188 mod 1213` should be both in box
`[0, 1213/245] × [0, 1213/245]`. I could not find any."

Stated here: the asker's expectation, that such an `m` exists. Since `m ≡ 0 (mod 1213)` gives
the trivial point `(0, 0)`, `m` ranges over `1, ..., 1212` (the residues only depend on
`m mod 1213`). The condition `x ≤ 1213/245` on a natural number `x` is written `245 x ≤ 1213`.

Not stated here: the question's problems, the Erdős-Turán-Koksma estimates in the answer, and the
next comment's explanation (the small relation `a c₁ - b c₂ ≡ 0 (mod q)`).
-/

namespace OMA.S_mo_260813

/-- Some nonzero `m mod 1213` puts both `245 m mod 1213` and `1188 m mod 1213` in
`[0, 1213/245]`. -/
theorem main :
    ∃ m : ℕ, 1 ≤ m ∧ m < 1213 ∧ 245 * (245 * m % 1213) ≤ 1213 ∧
      245 * (1188 * m % 1213) ≤ 1213 := by
  sorry

end OMA.S_mo_260813
