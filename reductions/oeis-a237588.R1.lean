import OMAStatements.S_oeis_a237588

-- Reduction oeis-a237588.R1 of A237588: sigma(n) - 2n + 1 = 0 iff n is a power of 2.
-- Credit: @PieLord757
-- Proved here: powers of 2 are solutions, as sigma(2^k) = 2^(k+1) - 1. What remains is that no
-- other n is (no almost perfect numbers besides powers of 2): H1 for odd n > 1, H2 for even n
-- that are not powers of 2.

namespace OMA.R_oeis_a237588_R1

open ArithmeticFunction OMA.S_oeis_a237588

/-- No odd `n > 1` has `sigma(n) = 2n - 1`. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n → a n ≠ 0

/-- No even `n` that is not a power of `2` has `sigma(n) = 2n - 1`. -/
def H2 : Prop := ∀ n : ℕ, Even n → 1 ≤ n → (∀ k : ℕ, n ≠ 2 ^ k) → a n ≠ 0

lemma sigma_two_pow (k : ℕ) : sigma 1 (2 ^ k) + 1 = 2 * 2 ^ k := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237588.main := by
  intro h1 h2 n hn
  constructor
  · intro h0
    by_contra hne
    rcases Nat.even_or_odd n with he | ho
    · exact h2 n he hn (fun k hk => hne ⟨k, hk⟩) h0
    · have h1n : 1 < n := by
        by_contra hc
        have : n = 1 := by omega
        exact hne ⟨0, by rw [this]; rfl⟩
      exact h1 n ho h1n h0
  · rintro ⟨k, rfl⟩
    have hs := sigma_two_pow k
    unfold a
    have hz : ((sigma 1 (2 ^ k) : ℕ) : ℤ) + 1 = 2 * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hs
    push_cast at hz ⊢
    linarith

end OMA.R_oeis_a237588_R1
