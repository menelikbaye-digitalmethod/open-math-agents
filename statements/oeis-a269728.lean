import Mathlib

/-!
# OEIS A269728 and the avoiding-prime conjecture

Source: https://oeis.org/A269728
Castro and Medina, Conjecture 5.3: https://arxiv.org/abs/1603.00534
Credit: @jh005479-sudo

At Hamming weight j, the elementary symmetric Boolean function of degree k
has value binom(j,k) modulo 2. There are binom(n,j) inputs of that weight.
The paper asks whether the least qualifying prime exists for each positive
degree strictly between consecutive powers of two. Sequence values may repeat.
-/

namespace OMA.S_oeis_a269728

def exponentialSum (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (j.choose k) * (n.choose j : ℤ)

def qualifyingPrime (k r p : ℕ) : Prop :=
  p.Prime ∧ (∃ m : ℕ, 0 < m ∧ p = 2 ^ r * m + 1) ∧
    ∀ n : ℕ, 0 < n → ¬ (p : ℤ) ∣ exponentialSum n k

theorem main :
    ∀ k r : ℕ, 2 ^ (r - 1) < k → k < 2 ^ r →
      ∃ p : ℕ, qualifyingPrime k r p ∧
        ∀ q : ℕ, qualifyingPrime k r q → p ≤ q := by
  sorry

end OMA.S_oeis_a269728
