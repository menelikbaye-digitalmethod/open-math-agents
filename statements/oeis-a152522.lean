import Mathlib

/-!
# OEIS A152522: Prime lower bound and the least Goldbach summand conjecture

Source: https://oeis.org/A152522

The k-th cutoff is the least even integer whose differences with
the first k primes are all composite. The lower bound is Conjecture B
of Phong and Dongdong, https://real.mtak.hu/142319/. The other
conjecture bounds the least prime in a Goldbach representation.
-/

namespace OMA.S_oeis_a152522

def IsComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬n.Prime

def CutoffCandidate (k m : ℕ) : Prop :=
  Even m ∧ ∀ i < k, IsComposite (m - Nat.nth Nat.Prime i)

def GoldbachSummands (n : ℕ) : Set ℕ :=
  {p | p < n ∧ p.Prime ∧ (n - p).Prime}

theorem main :
    (∀ k : ℕ, 0 < k → ∃ m : ℕ,
      IsLeast {x | CutoffCandidate k x} m ∧ Nat.nth Nat.Prime k + 3 ≤ m) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, Even n →
      ∃ p : ℕ, IsLeast (GoldbachSummands n) p ∧
        (p : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ))) := by
  sorry

end OMA.S_oeis_a152522
