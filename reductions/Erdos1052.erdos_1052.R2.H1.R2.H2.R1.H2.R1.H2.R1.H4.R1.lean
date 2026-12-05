import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R1.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R1.H2.R1.H4
-- Credit: @athenasgarden
-- Split: the target asks for one uniform bound D on two different p-adic
-- quantities, for odd primes p dividing 1 + q ^ (n.factorization q):
-- the valuation X = (n.factorization q).factorization p of the exponent
-- itself, and the valuation Y of 1 + q ^ (n.factorization q / p ^ X),
-- where the exponent has been stripped of its p-part. H1 bounds X alone:
-- a factorization-ledger problem, since X counts how often p divides an
-- exponent that the product identity of the first premise ties to the
-- size of n. The bound on Y splits by whether p divides the exponent.
-- H2 is the case X = 0, where the stripped exponent is the full exponent
-- and is prime to p, so Y is the p-adic valuation of 1 + q ^ e with
-- p not dividing e: a lifting problem governed by the order of q modulo
-- powers of p. H3 is the case X at least 1, where p divides the exponent
-- e but the stripped exponent e / p ^ X is prime to p: here the second
-- and third premises (the exact 2-adic valuation of 1 + p ^ e and the
-- coprimality of 1 + p ^ e with p ^ e) interact with p dividing e in a
-- genuinely different way, and the bound must be proved in that regime
-- separately. The three bounds add to a single uniform D.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 →
    2 ∣ 1 + p ^ e ∧ Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      p ∣ 1 + q ^ n.factorization q →
        (n.factorization q).factorization p ≤ D)

def H2 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 →
    2 ∣ 1 + p ^ e ∧ Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      p ∣ 1 + q ^ n.factorization q →
        (n.factorization q).factorization p = 0 →
        (1 + q ^ (n.factorization q / p ^ (n.factorization q).factorization p)).factorization p
          ≤ D)

def H3 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 →
    2 ∣ 1 + p ^ e ∧ Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      p ∣ 1 + q ^ n.factorization q →
        1 ≤ (n.factorization q).factorization p →
        (1 + q ^ (n.factorization q / p ^ (n.factorization q).factorization p)).factorization p
          ≤ D)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 hA hB hC
  obtain ⟨D1, hD1⟩ := h1 hA hB hC
  obtain ⟨D2, hD2⟩ := h2 hA hB hC
  obtain ⟨D3, hD3⟩ := h3 hA hB hC
  refine ⟨D1 + D2 + D3, fun n hn hcard p hp hp2 q hq hqp hdvd => ?_⟩
  have hX := hD1 n hn hcard p hp hp2 q hq hqp hdvd
  by_cases hcase : (n.factorization q).factorization p = 0
  · have hY := hD2 n hn hcard p hp hp2 q hq hqp hdvd hcase
    exact ⟨by omega, by omega⟩
  · have hge : 1 ≤ (n.factorization q).factorization p := by omega
    have hY := hD3 n hn hcard p hp hp2 q hq hqp hdvd hge
    exact ⟨by omega, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R1_H4_R1
