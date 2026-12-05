import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1

-- Contribution prepared for @osasimitabetaikamoo-ux with Codex (gpt-6.2-astra).

/-!
The odd part of the final factor q+1 must spend a divisor of the unused prefix
budget, while its prime q is then fixed by integer division. For each prefix T
the remaining question therefore ranges over divisors of an explicit integer.
The minimum prefix size in H1 is 12.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R2

/-- Recover the greatest residual prime and its odd part from the preceding primes. -/
def H1 : Prop :=
  ∀ a : ℕ, ∀ P : Finset ℕ, 128 ≤ a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) →
    (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p) →
    ∃ (T : Finset ℕ) (d q : ℕ),
      let N := ∏ p ∈ T, (p+1)
      let D := ∏ p ∈ T, p
      let g := 243*D-128*N
      let b := 128*N + N.divMaxPow 2*d
      P = insert q T ∧ (∀ p ∈ T, p < q) ∧ 12 ≤ T.card ∧
      d = (q+1).divMaxPow 2 ∧ d ∣ 243*D / N.divMaxPow 2 ∧
      0 < g ∧ g ∣ b ∧ q = b/g

/-- Bound the dyadic exponent among the surviving prefix and divisor pairs. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ r : ℕ, 7 ≤ r → ∀ (T : Finset ℕ) (d : ℕ),
    let N := ∏ p ∈ T, (p+1)
    let D := ∏ p ∈ T, p
    let g := 243*D-128*N
    let b := 128*N + N.divMaxPow 2*d
    let q := b/g
    let P := insert q T
    12 ≤ T.card → d ∣ 243*D / N.divMaxPow 2 → 0 < g → g ∣ b →
    d = (q+1).divMaxPow 2 → (∀ p ∈ T, p < q) →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) →
    (2^(2^r)+1)*256*(∏ p ∈ P, (p+1)) = 2^(2^r+1)*243*(∏ p ∈ P, p) →
    (∑ p ∈ P, padicValNat 2 (p+1))+7 = 2^r →
    (∑ p ∈ P, padicValNat 3 (p+1)) = 5 → 2^r ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1.H4 := by
  rintro recover ⟨A, bound⟩
  refine ⟨A, ?_⟩
  rintro n _ _ _ _ ⟨r, hr, ha⟩ _ ⟨P, primes, balance, twos, threes⟩
  rw [ha] at balance twos ⊢
  have large : 128 ≤ 2^r :=
    (show 128 = 2^7 by decide).le.trans (Nat.pow_le_pow_right (by decide) hr)
  obtain ⟨T, d, q, pins, upper, size, dval, budget, pos, divides, quotient⟩ :=
    recover (2^r) P large primes balance
  rw [pins] at primes balance twos threes
  have hb := bound r hr T d
  dsimp only at hb quotient
  rw [← quotient] at hb
  exact hb size budget pos divides dval upper primes balance twos threes

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R2
