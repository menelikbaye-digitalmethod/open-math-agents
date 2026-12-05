import Mathlib

/-!
# OEIS A131971: a(n) = (a(n-1) + a(n-2) + a(n-3)) mod n

Source: https://oeis.org/A131971
Credit: Sudharsan Rajendiran

A131971 (offset 0): `a(0) = a(1) = a(2) = 1`; `a(n) = (a(n-1) + a(n-2) + a(n-3)) mod n` for `n ≥ 3`.
This is the tribonacci analog of A096535, and the entry states that the analogs of Klaus Brockhaus's
three conjectures apply. We state the two precise ones:
(1) every number `k ≥ 0` appears infinitely often in the sequence;
(3) there are sections `a(g+1), ..., a(g+k)` of arbitrary length `k` in which no reduction happens,
i.e. `a(g+h) = a(g+h-1) + a(g+h-2) + a(g+h-3)` for `h = 1, ..., k`.
(Conjecture (2), that the two cases occur with asymptotic frequency ratio 1, is a limit statement and
is not included.)

Conventions: in (3) we require `g ≥ 2` so that all indices `g + h - 3` are genuine (nonnegative).
-/

namespace OMA.S_oeis_a131971

/-- A131971(n). -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => (a (n + 2) + a (n + 1) + a n) % (n + 3)

theorem main :
    (∀ k N : ℕ, ∃ i : ℕ, N ≤ i ∧ a i = k) ∧
    (∀ k : ℕ, ∃ g : ℕ, 2 ≤ g ∧ ∀ h : ℕ, 1 ≤ h → h ≤ k →
      a (g + h) = a (g + h - 1) + a (g + h - 2) + a (g + h - 3)) := by
  sorry

end OMA.S_oeis_a131971
