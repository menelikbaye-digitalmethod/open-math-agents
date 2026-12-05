import Mathlib

/-!
# OEIS A365536

`a(n) = n` for `n <= 2`. Thereafter `a(n)` is the least novel multiple of the greatest
prior term which is coprime to `a(n - 1)`.

Conjecture (OEIS A365536):
'Conjecture: All terms are 7-smooth numbers.'
-/

namespace OMA.S_oeis_a365536

/-- Least positive integer `k >= 1` such that `k * g` does not appear in `L`.
By the pigeonhole principle, whenever `g >= 1`, such a `k <= L.length + 1` exists. -/
def leastNovelMult (L : List ℕ) (g : ℕ) : ℕ :=
  (((List.range (L.length + 1)).map (· + 1)).find? (fun k => decide (k * g ∉ L))).getD (L.length + 1)

/-- Prefix `[a(n), a(n - 1), ..., a(1)]` of OEIS A365536 in reverse order. -/
def a365536Rev : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [2, 1]
  | n + 3 =>
    let L := a365536Rev (n + 2)
    let prev := L.headD 0
    let g := (L.filter (fun x => decide (Nat.Coprime x prev))).foldl max 0
    let k := leastNovelMult L g
    (k * g) :: L

/-- The `n`-th term of OEIS A365536 (for `n >= 1`). -/
def a365536 (n : ℕ) : ℕ :=
  (a365536Rev n).headD 0

/-- OEIS A365536 conjecture: All terms `a(n)` (`n >= 1`) are 7-smooth numbers
(i.e. positive integers with no prime factor exceeding 7). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → 0 < a365536 n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a365536 n → p ≤ 7 := by
  sorry

end OMA.S_oeis_a365536
