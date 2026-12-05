import OMAReductions.R_OeisA130911_conjecture_R1

/-!
# Reduction OeisA130911.conjecture.R1.H2.R1

Since `OeisA130911.a 4 = 0`, the signed prefix sum `OeisA130911.a n` for `n > 1000000`
reduces to the `±1` sum over `Finset.Ico 4 n`. Expressing a `±1` sum as
`2 * #(odd-popcount primes) - #(all primes)` over `Finset.Ico 4 n` converts the integer
inequality `OeisA130911.a n ≥ 0` into a pure natural-number counting lower bound
`n ≤ 2 * card + 4` on primes with odd binary digit sum.
-/

namespace OMA.R_OeisA130911_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 1000000 < n →
    n ≤ 2 * ((Finset.Ico 4 n).filter
      (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card + 4) →
  (∀ n : ℕ, 1000000 < n → OeisA130911.a n ≥ 0)

def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    n ≤ 2 * ((Finset.Ico 4 n).filter
      (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card + 4

theorem main : H1 → H2 → OMA.R_OeisA130911_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA130911_conjecture_R1_H2_R1
