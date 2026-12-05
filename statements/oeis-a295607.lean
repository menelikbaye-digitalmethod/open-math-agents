import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs

/-!
# Missing odd distances from base-two Fermat pseudoprimes to powers of two

Source: https://oeis.org/A295607 (Jonas Kaiser, 2017) and
https://oeis.org/A001567 (base-two Fermat pseudoprimes).
Formalization: @NOELOO6.

For a composite n passing the base-two Fermat congruence, subtract the
greatest power of two at most n. The conjecture asks whether the resulting
distances omit any possible value. Since parity alone excludes every even
distance, we ask for positive odd omissions. The theorem exhibits an infinite
arithmetic progression of such distances.
-/

namespace OMA.S_oeis_a295607

/-- A composite integer passing the base-two Fermat congruence. -/
def BaseTwoPseudoprime (n : ℕ) := 1 < n ∧ ¬n.Prime ∧ 2^(n-1) ≡ 1 [MOD n]

def offset (n : ℕ) := n-2^(Nat.log 2 n)
def start : ℕ := 137803200435570871
def stride : ℕ := 325089121192977960

theorem main :
    (∀ i : ℕ,Odd (start+stride*i) ∧
      ∀ n : ℕ,BaseTwoPseudoprime n → offset n≠start+stride*i) ∧
    Set.Infinite {d : ℕ | 0 < d ∧ Odd d ∧ ∀ n : ℕ,BaseTwoPseudoprime n → offset n≠d} := by
  sorry

end OMA.S_oeis_a295607
