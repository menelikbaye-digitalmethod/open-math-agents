import Mathlib

/-!
# OEIS A356867

For `n ≥ 1`, write `n = 3 ^ m + k`, where `3 ^ m` is the greatest power of 3 that is at most `n`
(so `0 ≤ k < 3 ^ (m + 1) - 3 ^ m`). If `k = 0` then `a(n) = n`; if `k > 0` then `a(n)` is the
smallest prime multiple `p * a(k)`, with `p` a prime other than 3, that is not already a term.

Conjecture: the sequence is a permutation of the positive integers in which the primes appear in
order. (Antti Karttunen, Sep 16 2023, notes that the conjecture is true.)

Formalization: `Rule f` says that `f : ℕ → ℕ` follows this definition at every `n ≥ 1`, with
`m = Nat.log 3 n` and `k = n - 3 ^ m`; not already a term means different from
`f 1, ..., f (n - 1)`. The theorem states that such an `f` exists, and that every such `f` is a
bijection from the positive integers onto themselves in which a smaller prime value always occurs
at a smaller index.
-/

namespace OMA.S_oeis_a356867

/-- `f` follows the defining rule of A356867 at every `n ≥ 1`. -/
def Rule (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n - 3 ^ Nat.log 3 n = 0 → f n = n) ∧
    (0 < n - 3 ^ Nat.log 3 n →
      IsLeast {x : ℕ | (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ x = p * f (n - 3 ^ Nat.log 3 n)) ∧
          ∀ i : ℕ, 1 ≤ i → i < n → f i ≠ x} (f n))

theorem main :
    (∃ f : ℕ → ℕ, Rule f) ∧
    ∀ f : ℕ → ℕ, Rule f →
      Set.BijOn f {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} ∧
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (f i).Prime → (f j).Prime → f i < f j → i < j := by
  sorry

end OMA.S_oeis_a356867
