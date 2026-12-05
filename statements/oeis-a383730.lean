import Mathlib

/-!
# A383730: a bidirectional Recamán sequence

Source: https://oeis.org/A383730
Credit: @PieLord757

Name: a(0) = 0, a(n) = a(n-1) + A002260(n) * (-1)^(n-1) if not already in the sequence, otherwise
a(n) = a(n-1) - A002260(n) * (-1)^(n-1). Offset 0.
A002260 (offset 1) is the triangle read by rows T(n, k) = k for 1 ≤ k ≤ n: 1, 1, 2, 1, 2, 3, ...

Conjectures (in the comments):
  Conjecture: the sequence is unbounded both above and below.
  Conjecture: each integer appears finitely often.

Conventions:
* `t n` is A002260(n): writing n = m (m + 1) / 2 + k with 1 ≤ k ≤ m + 1, t n = k.
* `pre n` is the list a(0), ..., a(n); "already in the sequence" means among a(0), ..., a(n-1).
* Both conjectures are stated (as a conjunction).
-/

namespace OMA.S_oeis_a383730

/-- A002260(n) for n ≥ 1: with m the largest m with m (m + 1) / 2 < n, t n = n - m (m + 1) / 2. -/
def t (n : ℕ) : ℕ :=
  n - Nat.findGreatest (fun m => m * (m + 1) / 2 < n) n *
      (Nat.findGreatest (fun m => m * (m + 1) / 2 < n) n + 1) / 2

/-- The first n + 1 terms a(0), ..., a(n). -/
def pre : ℕ → List ℤ
  | 0 => [0]
  | n + 1 =>
    let p := pre n
    let last := p.getLastD 0
    let s : ℤ := (t (n + 1) : ℤ) * (-1) ^ n
    p ++ [if last + s ∉ p then last + s else last - s]

/-- A383730(n). -/
def a (n : ℕ) : ℤ := (pre n).getLastD 0

/-- The two conjectures. -/
theorem main :
    (¬ BddAbove (Set.range a) ∧ ¬ BddBelow (Set.range a)) ∧
    ∀ z : ℤ, {n : ℕ | a n = z}.Finite := by
  sorry

end OMA.S_oeis_a383730
