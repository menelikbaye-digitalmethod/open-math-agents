import Mathlib

/-!
# OEIS A277848: Index at which n occurs in A217727 (every n ≥ 2 occurs)

Source: https://oeis.org/A277848
Credit: Sudharsan Rajendiran

A277848(n) is the index at which `n` occurs in A217727, or `0` if there is no such index. A217727
(offset 1) is defined by `a(1) = 2` and, for `n ≥ 1`, with `k = floor(log a(n))` (natural
logarithm): if `k ≥ 2` and `k` is not already in the sequence then `a(n+1) = k`, otherwise
`a(n+1) = a(n)^2`. It is conjectured (question of N. J. A. Sloane in A217727, after a posting by
Keith F. Lynch; stated in A277848) that all integers `≥ 2` appear in A217727, i.e. that
A277848(n) is nonzero for every `n ≥ 2`. We state: every `m ≥ 2` equals `a(n)` for some `n ≥ 1`.

Conventions: `floor(log x)` is `⌊Real.log x⌋₊`. `terms k` lists the first `k + 1` terms of
A217727, newest first, and `a n` is the `n`-th term for `n ≥ 1` (`a 0 = 0` is a placeholder).
-/

namespace OMA.S_oeis_a277848

/-- The term following the earlier terms `l` of A217727 (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  if 2 ≤ ⌊Real.log (l.headD 0)⌋₊ ∧ ⌊Real.log (l.headD 0)⌋₊ ∉ l then ⌊Real.log (l.headD 0)⌋₊
  else l.headD 0 ^ 2

/-- The first `k + 1` terms of A217727, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A217727(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a277848
