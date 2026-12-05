import Mathlib

/-!
# A214033: places `n` where `A214030 n = n` or `A214030 n = n - 2`

Source: https://oeis.org/A214033
Credit: @trnorga

`A214030` is the multiplication continued fraction sequence for the periodic quotient list
`2, 3, 2, 3, ...`; by the formula recorded in its entry it equals `z n - 1`, where `z n` is the
least `k >= 1` with `n` dividing `U k` and `U` is the integer sequence with `U 0 = 0`, `U 1 = 1`
and `U (k+2) = 2 * U (k+1) + U k` for even `k`, `U (k+2) = 3 * U (k+1) + U k` for odd `k`.
`A214033` lists the `n` with `A214030 n = n` (that is `A214031`) together with those with
`A214030 n = n - 2` (that is `A214032`); it begins
`13, 17, 19, 23, 37, 41, 47, 67, 89, 109, 137, 139, 157, 181, ...` (offset 1).

The conjecture recorded in the entry (Art DuPre, 2012) reads, verbatim:
`there is the further conjecture that these two disjoint sequences are primes and roughly
comparable in density.` The density half is not a statement about individual integers, so `main`
states the sharp half: every `n >= 2` counted by `A214033` is prime. This is exactly the claim
that all terms of `A214031` and of `A214032` are prime.

Conventions. `A030 n` is `sInf` of the set of admissible `k` minus one, as in the source's
formula; for `n >= 1` that set is nonempty (`U` is periodic modulo `n`), so this is the source's
`z n - 1`. The range `n >= 2` is the source's own range for `A214032` (`{k >= 2 : ...}`); at
`n = 1` one has `A030 1 = 0 = 1 - 2`, which is the usual truncation artefact of subtraction on
`Nat` rather than a term of the sequence. The first values of `A030`, `0, 1, 5, 3, 4, 5, 2, 3,
5, 9, 4, 11, 13, 5, ...`, are `A214030`. (Later comments in `A214031` and `A214032`, added in
2026, sketch proofs that these two sequences consist of primes; the entry `A214033` still records
the statement as a conjecture, and that is what is formalized here.)
-/

namespace OMA.S_oeis_a214033

/-- The alternating `2, 3, 2, 3, ...` recurrence behind `A214030`: `U 0 = 0`, `U 1 = 1` and
`U (k+2) = 2 * U (k+1) + U k` for even `k`, `U (k+2) = 3 * U (k+1) + U k` for odd `k`. -/
def U : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => (if k % 2 = 0 then 2 else 3) * U (k + 1) + U k

/-- `A214030 n`: one less than the least `k >= 1` with `n` dividing `U k`. -/
noncomputable def A030 (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ n ∣ U k} - 1

/-- `A214033`: every `n >= 2` with `A030 n = n` or `A030 n = n - 2` is prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (A030 n = n ∨ A030 n = n - 2) → Nat.Prime n := by
  sorry

end OMA.S_oeis_a214033
