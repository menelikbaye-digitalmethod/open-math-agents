import Mathlib

/-!
# OEIS A367504: Lexicographic minimality for the ordered prime-factor commas sequence

Source: https://oeis.org/A367504

The comparison is against infinite sequences satisfying the difference
rule. At the first differing index the proposed sequence must choose
the smaller term. The prime-factor conventions assign value 1 at 1.
-/

namespace OMA.S_oeis_a367504

def greatestPrimeFactor (n : ℕ) : ℕ :=
  max 1 (n.primeFactors.sup id)

def IsCommasSequence (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ n, 0 < a n) ∧
    ∀ n, greatestPrimeFactor (a n) * (a (n + 1)).minFac = Nat.dist (a (n + 1)) (a n)

def proposed : ℕ → ℕ
  | 0 => 2
  | n + 1 => proposed n + 2 * greatestPrimeFactor (proposed n)

theorem main :
    IsCommasSequence proposed ∧
      ∀ a : ℕ → ℕ, IsCommasSequence a → ∀ n : ℕ,
        (∀ i < n, proposed i = a i) → proposed n ≤ a n := by
  sorry

end OMA.S_oeis_a367504
