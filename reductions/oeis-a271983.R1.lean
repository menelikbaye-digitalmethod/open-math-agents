import OMAStatements.S_oeis_a271983
import Mathlib

-- Reduction oeis-a271983.R1: if a totient value has exactly the two preimages n ≠ m, one of them
-- is odd and the other even. For odd x, φ(2x) = φ(x). So if n is odd, 2n is a preimage, hence
-- 2n = m is even; symmetrically for m. If n ≡ 2 (mod 4), then n / 2 is odd with the same totient,
-- so n / 2 = m is odd; symmetrically for m. This settles every case except n ≡ m ≡ 0 (mod 4)
-- (H1, elementary); the case of two multiples of 4 is H2.

namespace OMA.R_oeis_a271983_R1

/-- The cases where `n` or `m` is not a multiple of `4`. -/
def H1 : Prop := ∀ n m : ℕ, n ≠ m → Nat.totient n = Nat.totient m →
    (∀ k : ℕ, Nat.totient k = Nat.totient n → k = n ∨ k = m) → (n % 4 ≠ 0 ∨ m % 4 ≠ 0) →
    (Odd n ∧ Even m) ∨ (Even n ∧ Odd m)

/-- Two multiples of `4` are never the only two preimages of a totient value. -/
def H2 : Prop := ∀ n m : ℕ, n ≠ m → Nat.totient n = Nat.totient m →
    (∀ k : ℕ, Nat.totient k = Nat.totient n → k = n ∨ k = m) → n % 4 = 0 → m % 4 = 0 →
    (Odd n ∧ Even m) ∨ (Even n ∧ Odd m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271983.main := by
  intro h1 h2 n m hnm htot hall
  by_cases h : n % 4 ≠ 0 ∨ m % 4 ≠ 0
  · exact h1 n m hnm htot hall h
  · push_neg at h
    exact h2 n m hnm htot hall h.1 h.2

end OMA.R_oeis_a271983_R1
