import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3

/-- The order of two modulo a Fermat divisor gives a lower bound on its size. -/
def H1 : Prop :=
  ∀ s p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ s) + 1 → s ≤ p

/-- Removing the even prime power and its unitary divisor-sum factor leaves
all odd prime contributions from odd sources in the residual cofactor. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ (n.factorization 2).factorization 2) + 1 →
    ∀ q ∈ n.primeFactors.erase 2, p ∣ 1 + q ^ n.factorization q →
    p ∣ (n / 2 ^ padicValNat 2 n) / (2 ^ padicValNat 2 n + 1)

/-- Uniform finite support for the overlap of the residual odd cofactor
and the distinguished Fermat factor. -/
def H3 : Prop :=
  ∃ primes : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    let s := (n.factorization 2).factorization 2
    let P := (n / 2 ^ padicValNat 2 n) / (2 ^ padicValNat 2 n + 1)
    ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (2 ^ (2 ^ s) + 1) P → p ∈ primes

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1.H2 := by
  rintro horder hcofactor ⟨primes, hprimes⟩
  refine ⟨primes.sup id, ?_⟩
  intro n hn ha hseed
  dsimp only
  rintro hcard ⟨p, hp, hF, q, hq, hd⟩
  have hres := hcofactor n hn ha hseed p hp hF q hq hd
  have hmem := hprimes n hn ha hseed hcard p hp (Nat.dvd_gcd hF hres)
  exact (horder _ p hp hF).trans (Finset.le_sup (f := id) hmem)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3
