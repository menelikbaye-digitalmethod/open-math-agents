import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5

namespace OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2

-- Removing the last digit leaves the carries from doubling q. An incoming
-- carry contributes once itself and propagates across the trailing digits
-- of 2*q that are equal to p-1.
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    let q := n / p
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
      q.centralBinom.factorization p +
        (if p ≤ 2 * (n % p) then 1 + (2 * q + 1).factorization p else 0)

-- For a shift divisible by p, its quotient q has valuation one less
-- than the shift. The lowest digit determines the correction term.
def H2 : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧
    let n := m * (k + 2).factorial ^ (k + 1) - 1
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      let q := n / p
      (n - i).factorization p ≤ q.centralBinom.factorization p +
        (if p ≤ 2 * i then 1 + (2 * q + 1).factorization p else 0)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R5.H3 := by
  intro hdigit hex k
  obtain ⟨m, hm, h⟩ := hex k
  refine ⟨m, hm, ?_⟩
  dsimp only at h ⊢
  intro p hp hpk i hi hdiv
  let n := m * (k + 2).factorial ^ (k + 1) - 1
  change (n - i).factorization p ≤ _
  by_cases hin : i ≤ n
  · obtain ⟨t, ht⟩ := hdiv
    change n - i = p * t at ht
    have hn : n = i + p * t := by omega
    have hmod : n % p = i := by
      rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hdigit p n hp, hmod]
    exact h p hp hpk i hi (by change p ∣ n - i; exact ⟨t, ht⟩)
  · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ i)]

end OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2
