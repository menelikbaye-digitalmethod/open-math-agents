import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R1

/-- Bound the number of Mersenne primes in a balanced support with fixed core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        (S.filter (fun q => q+1 = 2^(Nat.log2 (q+1)))).card ≤ B

/-- Count odd prime factors with multiplicity across a product identity.
Each shift that is not a power of two consumes at least one odd factor.
The core contributes at most its total number of prime factors. -/
def H2 : Prop :=
  ∀ (n K c a : ℕ) (S : Finset ℕ), Odd n → 0 < K → 0 < c →
    (∀ q ∈ S, q.Prime) →
    n*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
    n.primeFactors.card ≤ c.primeFactorsList.length +
      (S.filter (fun q => q+1 = 2^(Nat.log2 (q+1)))).card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1.H1 := by
  intro hM hcount c hc hpow hexc
  dsimp only
  intro hsieve
  obtain ⟨B, hb⟩ := hM c hc hpow hexc hsieve
  refine ⟨c.primeFactorsList.length + B, ?_⟩
  intro a S ha hcard hsub hp hbal
  have hn : Odd (2^a+1 : ℕ) := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    exact ⟨2^b, by rw [pow_succ]; omega⟩
  exact (hcount _ _ _ _ _ hn (Finset.prod_pos (fun p _ => by omega))
    hc.pos (fun q hq => (hp q hq).1) hbal).trans
    (Nat.add_le_add_left (hb a S ha hcard hsub hp hbal) _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H1_R1
