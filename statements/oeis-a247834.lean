import Mathlib

/-!
# Maximal non-semiprime preprimes

Source: https://oeis.org/A247834 (preprime classes are described in
https://oeis.org/A247393 and https://oeis.org/A247394).
Credit: @OriRune
-/
namespace OMA.S_oeis_a247834

/-- For kind k, the least prime factor is the kth largest prime at most √m.
The two factors in a semiprime are allowed to coincide. -/
def candidates (k : ℕ) : Set ℕ :=
  {m | 1 < m ∧ ¬ m.Prime ∧
    m.minFac ≤ m.sqrt ∧
    ((Nat.primesLE m.sqrt).filter (fun p => m.minFac ≤ p)).card = k ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q}

/-- A sequence value is the greatest candidate in its one-based class. -/
def occurs (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsGreatest (candidates k) m

theorem main :
    (∀ p : ℕ, p.Prime → (occurs (p^3) ↔ p ≠ 3)) ∧
    (∀ m : ℕ, occurs m → ∃ p q r : ℕ,
      p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ m = p*q*r) := by
  sorry

end OMA.S_oeis_a247834
