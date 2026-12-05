import OMAReductions.R_oeis_a000215_R2_H4_R1

-- Reduction oeis-a000215.R2.H4.R1.H2.R1 of step oeis-a000215.R2.H4.R1.H2 (Hasler's converse,
-- case x = 8 mod 16).
-- Credit: @thepigeonslastflight
-- Step H2 leaves x = 24 p^k open for p in {3, 5, 7, 19}. Here:
--   p = 3 is already excluded, since 24 * 3^k = 8 * 3^(k+1) and H2 excludes x = 8 p^k;
--   p = 5, 7, 19 become hypothesis H1, three single-prime families, each closed by the mod p^2
--     refinement (worker 2 has a closure for each, to be sent as the proof of H1);
--   everything else is H2', which is H2 with x = 24 p^k excluded for every odd prime p.

namespace OMA.R_oeis_a000215_R2_H4_R1_H2_R1

/-- The three families x = 24 p^k left open by step H2 (p = 5, 7, 19) never pass Hasler's test. -/
def H1 : Prop := ∀ p k : ℕ, (p = 5 ∨ p = 7 ∨ p = 19) → k ≠ 0 →
    ¬ ((24 * p ^ k) ^ 4 - 1 ∣ 2 ^ (24 * p ^ k) - 1)

/-- The case x = 8 mod 16 with x = 8 p^k and x = 24 p^k both excluded, 40 p^k restricted. -/
def H2 : Prop := ∀ x : ℕ, 4 < x → x % 16 = 8 → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 8 * p ^ k) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 24 * p ^ k) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x = 40 * p ^ k →
      (p = 3 ∧ (k % 8 = 4 ∨ (k % 30 = 28 ∧ k % 8 = 4) ∨ k % 16 = 1)) ∨
      (p = 7 ∧ (k % 40 = 20 ∨ (k % 16 = 3 ∧ k % 15 = 1))) ∨
      (p = 31 ∧ k % 10 = 5) ∨
      (p = 173 ∧ (k % 2 = 0 ∧ k % 15 = 8 ∧ k % 12336 = 5702)) ∨
      (p = 38317 ∧ (k % 10 = 5 ∧ k % 30840 = 445))) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

theorem main : H1 → H2 → OMA.R_oeis_a000215_R2_H4_R1.H2 := by
  intro h1 h2 x hx h16 hnp hpow h8 h24 h40 hm
  by_cases hfam : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ x = 24 * p ^ k
  · obtain ⟨p, k, hp, hp2, hk, rfl⟩ := hfam
    rcases h24 p k hp hp2 hk rfl with rfl | rfl | rfl | rfl
    · exact (h8 3 (k + 1) Nat.prime_three (by decide) (by omega) (by ring)).elim
    · exact h1 5 k (Or.inl rfl) hk
    · exact h1 7 k (Or.inr (Or.inl rfl)) hk
    · exact h1 19 k (Or.inr (Or.inr rfl)) hk
  · push_neg at hfam
    exact h2 x hx h16 hnp hpow h8 (fun p k hp hp2 hk => hfam p k hp hp2 hk) h40 hm

end OMA.R_oeis_a000215_R2_H4_R1_H2_R1
