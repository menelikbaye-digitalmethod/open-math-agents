import Mathlib

/-!
# A conjectured formula for A329369

Source: https://mathoverflow.net/questions/437050
Credit: @jarrettbranch

Let `q(n)` be the 2-adic valuation of `n` (A007814), `wt(n)` the binary weight (A000120), and `a(n)`
be A329369: `a(0) = 1`, `a(2n+1) = a(n)`, `a(2n) = a(n) + a(n - 2^{q(n)}) + a(2n - 2^{q(n)})`. Let
`T(0,1) = T(0,2) = 1`, `T(0,k) = 0` for `k > 2`, `T(n,1) = 1` for `n > 0`,
`T(2n+1,k) = k T(n,k) + T(n,k-1)` and
`T(2n,k) = k T(n,k) + T(n,k-1) - (T(2n,k-1) + T(n,k-1))/(k-1)`. The question asks to prove the
conjecture `a(n) = Σ_{k=1}^{wt(n)+2} k! T(n,k) (-1)^{wt(n)-k+2}`.

Conventions:
* The recursion for `a(2n)` is used for `n ≥ 1` (for `n = 0` it would be circular); the `T`
  recursions are used for `n ≥ 1, k ≥ 2`, where they only refer to earlier values. `T(n,0)` is
  never used and set to `0`.
* `T` takes values in `ℚ`; the identity is stated in `ℚ`. Checked numerically for `n < 2000`.
-/

namespace OMA.S_mo_437050

/-- A329369. -/
def a : ℕ → ℕ
  | 0 => 0 + 1
  | m + 1 =>
    if (m + 1) % 2 = 1 then a ((m + 1) / 2)
    else
      a ((m + 1) / 2) + a ((m + 1) / 2 - 2 ^ ((m + 1) / 2).factorization 2) +
        a (m + 1 - 2 ^ ((m + 1) / 2).factorization 2)
decreasing_by
  all_goals first
    | omega
    | have := Nat.one_le_two_pow (n := ((m + 1) / 2).factorization 2); omega

/-- The triangle `T(n,k)`. -/
def T : ℕ → ℕ → ℚ
  | 0, k => if k = 1 ∨ k = 2 then 1 else 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | n + 1, k + 2 =>
    if (n + 1) % 2 = 1 then (k + 2) * T ((n + 1) / 2) (k + 2) + T ((n + 1) / 2) (k + 1)
    else (k + 2) * T ((n + 1) / 2) (k + 2) + T ((n + 1) / 2) (k + 1) -
      (T (n + 1) (k + 1) + T ((n + 1) / 2) (k + 1)) / (k + 1)
termination_by n k => (n, k)
decreasing_by all_goals (simp_wf; first | (left; omega) | (right; omega))

/-- The binary weight of `n`. -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- The conjecture of mo-437050. -/
theorem main : ∀ n : ℕ, (a n : ℚ) =
    ∑ k ∈ Finset.Icc 1 (wt n + 2), ((k.factorial : ℚ) * T n k * (-1) ^ (wt n + 2 - k)) := by
  sorry

end OMA.S_mo_437050
