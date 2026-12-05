import Mathlib

/-!
# OEIS A363593: numbers k such that A359804(k) and A359804(k+1) are both odd

Source: https://oeis.org/A363593
Credit: Sudharsan Rajendiran

A359804: b(1) = 1, b(2) = 2; thereafter let p be the smallest prime that does not divide
b(n-2) b(n-1); then b(n) is the smallest multiple of p not yet in the sequence.
A363593 lists the k with b(k) and b(k+1) both odd; D(n) denotes the pair b(a(n)), b(a(n)+1).

The entry states two conjectures:
1. For every prime q > 11, the even squarefree semiprime 2q follows D(n) for
   some n, i.e. b(k+2) = 2q for some k with b(k) and b(k+1) odd.
2. (David James Sycamore, Jun 2023) A363593 is infinite, i.e. consecutive odd terms appear
   infinitely often in A359804.
We state both, as a conjunction.

Conventions: terms n is the list b(1), ..., b(n+2); b has offset 1 (b 0 is a junk value and is
not used: all indices in the statement are >= 1). Multiples are required to be positive.
-/

namespace OMA.S_oeis_a363593

/-- The next term after the list l = [b(1), ..., b(m)] (m >= 2). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧
    sInf {p : ℕ | p.Prime ∧ ¬ p ∣ l.getD (l.length - 2) 0 * l.getLastD 0} ∣ m ∧ m ∉ l}

/-- terms n = [b(1), ..., b(n + 2)]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => terms n ++ [next (terms n)]

/-- A359804(n), offset 1. -/
noncomputable def b (n : ℕ) : ℕ :=
  (terms n).getD (n - 1) 0

theorem main :
    (∀ q : ℕ, q.Prime → 11 < q →
      ∃ k : ℕ, 1 ≤ k ∧ Odd (b k) ∧ Odd (b (k + 1)) ∧ b (k + 2) = 2 * q) ∧
    Set.Infinite {k : ℕ | 1 ≤ k ∧ Odd (b k) ∧ Odd (b (k + 1))} := by
  sorry

end OMA.S_oeis_a363593
