import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1

/-!
Split the bound on the prime factors of the smaller index d by the residues
modulo 3 of the primes of the fixed core c.

H1: every prime of c is 1 mod 3. Then 3 is a simple prime, so the 3-adic
ledger forces every other simple prime to be 1 mod 3 and 3 not to divide a.
A prime q dividing a that is 2 mod 3 would need a prime 2 mod 3 in the
quotient (2^a+1)/(2^(a/q)+1). A prime q that is 1 mod 3 puts a prime s that
is 3 mod 8 and 1 mod 2q into (2^q+1)/3; s cannot be simple, because then
(1+s)/4 would be 2 mod 3. So s divides c and q < c: this case is expected to
hold with L = c.

H2: the core has a prime factor 3 or 2 mod 3, the remaining open case.
-/
-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R1.H1
-- Credit: @sarrazola

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1

/-- Cores whose prime factors are all 1 modulo 3. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    (∀ t ∈ c.primeFactors, t % 3 = 1) →
    ∀ m : ℕ, ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S, t) →
    a%2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p*r ∣ 2^a+1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q ≤ L

/-- Cores with a prime factor that is 0 or 2 modulo 3. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    (∃ t ∈ c.primeFactors, t % 3 ≠ 1) →
    ∀ m : ℕ, ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S, t) →
    a%2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p*r ∣ 2^a+1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 c hc hpow
  by_cases hall : ∀ t ∈ c.primeFactors, t % 3 = 1
  · exact h1 c hc hpow hall
  · push_neg at hall
    exact h2 c hc hpow hall

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1
