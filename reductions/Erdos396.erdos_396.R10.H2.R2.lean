import OMAReductions.R_Erdos396_erdos_396_R10

namespace OMA.R_Erdos396_erdos_396_R10_H2_R2

-- Prime divisors of a falling factorial come from individual interval terms.
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → p ∣ Nat.descFactorial n (k + 1) →
    ∃ i ≤ k, p ∣ n - i

-- Kummer counts the carries when adding n to itself in base p.
def H2 : Prop :=
  ∀ n p : ℕ, p.Prime →
    ((Finset.Icc 1 (2 * n)).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
      (Nat.centralBinom n).factorization p

-- Seek a smooth interval with enough carries at each possible prime divisor.
def H3 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ 2 * n) ∧
    (∀ p : ℕ, p.Prime → p ^ 2 ≤ 2 * n →
      (Nat.descFactorial n (k + 1)).factorization p ≤
        ((Finset.Icc 1 (2 * n)).filter
          (fun j => p ^ j ≤ 2 * (n % p ^ j))).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R10.H2 := by
  intro interval carries witness k
  obtain ⟨n, hkn, smooth, enough⟩ := witness k
  have bound (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.descFactorial n (k + 1)) :
      p ^ 2 ≤ 2 * n := by
    obtain ⟨i, hi, hdiv⟩ := interval k n p hkn hp hd
    exact smooth i hi p hp hdiv
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp _
    by_cases hd : p ∣ Nat.descFactorial n (k + 1)
    · exact (enough p hp (bound p hp hd)).trans_eq (carries n p hp)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · intro p hp hthree hlarge hd
    have hs := bound p hp hd
    nlinarith [Nat.mul_le_mul_right p hthree]

end OMA.R_Erdos396_erdos_396_R10_H2_R2
