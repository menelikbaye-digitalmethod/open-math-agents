import Mathlib

/-!
# A100826: a(1) = 1; a(n+1) = gcd(n,a(n))-th smallest positive integer not already in the sequence.

Source: https://oeis.org/A100826
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: `gcd(n, a(n)) = 1` holds with natural density `6 / π^2`.
-/

namespace OMA.S_oeis_a100826

/-- Prefix `[a(1), ..., a(n)]` of A100826 as a list of length `n`. -/
noncomputable def prefixList : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 1 =>
    let prev := prefixList n
    let last := prev.getLastD 1
    let g := Nat.gcd n last
    let next := Nat.nth (fun m : ℕ => 1 ≤ m ∧ m ∉ prev) (g - 1)
    prev ++ [next]

/-- The `n`-th term `a(n)` of A100826 (for `n ≥ 1`, with `a(0) = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (prefixList n).getLastD 0

theorem main :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => Nat.gcd n (a n) = 1)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (6 / Real.pi ^ 2)) := by
  sorry

end OMA.S_oeis_a100826
