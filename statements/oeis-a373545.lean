import Mathlib

/-!
# OEIS A373545: smallest unused number sharing a factor with an odd predecessor, coprime to an even one

Source: https://oeis.org/A373545
Credit: Sudharsan Rajendiran

A373545: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive number that
shares a factor with `a(n-1)` if `a(n-1)` is odd, otherwise is coprime to `a(n-1)` if `a(n-1)` is
even. Michael De Vlieger conjectured (Jun 11 2024) that an odd prime `p` precedes `2p`, and that an
odd prime `p` appears for odd `n`. We state both precise parts together: every odd prime `p` occurs
as `a(n)` for some odd `n`, and then `a(n+1) = 2p`.

Conventions: `pre n` is the list `[a(1), ..., a(n+2)]`; sharing a factor means `gcd > 1`;
`a 0 = 0` is a junk value (offset 1). The greedy choice always exists (e.g. a large unused multiple
of `a(n-1)`, or a large unused prime).
-/

namespace OMA.S_oeis_a373545

/-- The next term after the list `L` of terms so far. -/
noncomputable def next (L : List ℕ) : ℕ :=
  if Odd (L.getLastD 0) then
    sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getLastD 0)}
  else
    sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.getLastD 0)}

/-- `pre n = [a(1), ..., a(n+2)]`. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => pre n ++ [next (pre n)]

/-- A373545(n) for `n ≥ 1` (junk value `0` at `n = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (pre n).getD (n - 1) 0

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∃ n : ℕ, Odd n ∧ a n = p ∧ a (n + 1) = 2 * p := by
  sorry

end OMA.S_oeis_a373545
