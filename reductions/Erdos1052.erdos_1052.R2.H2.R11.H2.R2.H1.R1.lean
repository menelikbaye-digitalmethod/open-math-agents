import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2

/-! Separate prime divisors of binary powers plus one from divisors of support shifts. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H1_R1

private lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- Prime divisors of a binary power plus one avoid the class minus one modulo eight. -/
def H1 : Prop :=
  ∀ a p : ℕ, p.Prime → p ∣ 2^a+1 → ¬ 8 ∣ 1+p

/-- Internal divisibility edges have bounded binary height at their lower endpoint. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ q ∈ S, ∀ p ∈ S, p ∣ 1+q → (1+p).factorization 2 ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2.H1 := by
  classical
  intro roots edges c hc powerful other
  obtain ⟨K, edge⟩ := edges c hc powerful other
  let σ := ∏ r ∈ c.primeFactors, (1+r^c.factorization r)
  refine ⟨max K (σ+3), ?_⟩
  intro a S
  dsimp only
  intro ha size sub primes bal p hp
  have prime := (primes p hp).1
  have divides : p ∣ (2*(2^a*c))*(∏ q ∈ S, q) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) _
  rw [← bal, sigma_power_two_times (by omega) hc hc.pos.ne'] at divides
  rcases prime.dvd_mul.mp divides with left | shifts
  · rcases prime.dvd_mul.mp left with binary | core
    · have small := roots a p prime binary
      have h : (1+p).factorization 2 < 3 := by
        by_contra! h
        exact small ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p≠0)).mpr h)
      omega
    · have bound := Nat.le_of_dvd (show 0 < σ from Finset.prod_pos fun r hr => by positivity) core
      have v := Nat.factorization_lt 2 (by omega : 1+p ≠ 0)
      omega
  · obtain ⟨q,hq,hdiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp shifts
    exact (edge a S ha size sub primes bal q hq p hp hdiv).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2_H1_R1
