import Mathlib

/-!
# OEIS A383922: a(n) = A002104(n) + A002104(n+1) - 1.

Source: https://oeis.org/A383922
Conjecture (Junyan Xu): -log_2 m_0(3) = 1541023937; here a(12) = 1541023936.
-/

namespace OMA.S_oeis_a383922

/-- A002104: partial sums of A000522. -/
def A002104 (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (i + 1), Nat.factorial i / Nat.factorial k

/-- A383922. -/
def a (n : ℕ) : ℕ := A002104 n + A002104 (n + 1) - 1

theorem main : a 12 = 1541023936 := by
  sorry

end OMA.S_oeis_a383922
