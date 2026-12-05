import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2

-- Localize the odd part of one plus a square to the full prime powers
-- of n whose bases are one modulo four.
def H1 : Prop :=
  ∀ n q e : ℕ, 0 < n → Even e → (1 + q ^ e) % 8 = 2 →
    1 + q ^ e ∣ 2 * n →
    (1 + q ^ e) / 2 ∣
      ∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), p ^ n.factorization p

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → 2 ≤ n.factorization q →
      Even (n.factorization q) →
      (1 + q ^ n.factorization q) / 2 ∣
        (∏ p ∈ n.primeFactors.filter (fun p => p % 4 = 1), p ^ n.factorization p) →
      q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3.H2 := by
  rintro hloc ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn ha hseed hcard q hq h5 hdiv he heven hmod _
  apply hA n hn ha hseed hcard q hq h5 hdiv he heven
  apply hloc n q _ hn.2 heven hmod
  rw [← OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hdiv, hn.2.ne'⟩)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2
