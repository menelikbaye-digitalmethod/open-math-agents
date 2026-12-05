import Mathlib

/-!
# A214948: a(n) is the sum over all proper integer partitions of n of the previous terms.

Source: https://oeis.org/A214948
Credit: @lightsmite

Definition (OEIS, offset 1): `a(1) = 1` and, for `n ≥ 2`,
`a(n) = ∑_{p ∈ P*(n)} ∑_{i ∈ p} a(i)`, where `P*(n)` is the set of integer partitions of `n`
other than the one-part partition `{n}`, and the inner sum runs over the parts of `p` with
multiplicity. For example `a(4) = (a(3)+a(1)) + (a(2)+a(2)) + (a(2)+a(1)+a(1)) + 4·a(1) = 19`.

Conjecture (Bill McEachen, Dec 26 2023, %F line of the entry):
`a(n) ~ exp(k) * a(n-1)` with `k = 0.992632731...`.

Formalization notes:
* `a(n) ~ exp(k) * a(n-1)` is read as `a(n) / a(n-1) → exp(k)`.
* `k = 0.992632731...` is read as: the decimal expansion of `k` begins `0.992632731`, i.e.
  `0.992632731 ≤ k < 0.992632732`. This is consistent with the entry's later comment by
  Vaclav Kotesovec, `a(n) ~ c * d^n` with `d = A246828 = 2.6983291064742...`,
  `log d = 0.99263273198...`.
* A proper partition of `n` has every part `< n`, so the recursion only uses earlier terms;
  the `if h : i < n` guard is never taken in its `else` branch and only serves termination.
* `a 0 = 0` is a placeholder: index `0` is outside the OEIS offset and never used.
-/

namespace OMA.S_oeis_a214948

/-- The sequence A214948 (offset 1). -/
def a : ℕ → ℕ :=
  Nat.strongRec fun n f =>
    if n = 0 then 0
    else if n = 1 then 1
    else ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts ≠ {n}),
      (p.parts.map fun i => if h : i < n then f i h else 0).sum

theorem main : ∃ k : ℝ, 0.992632731 ≤ k ∧ k < 0.992632732 ∧
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
      (nhds (Real.exp k)) := by
  sorry

end OMA.S_oeis_a214948
