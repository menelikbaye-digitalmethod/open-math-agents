import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1

/-! A set T of odd primes away from the core is closed when each of its
elements divides K times the shifts 1+t of T, where K is the fixed numerator
of the core. Every closed set is forced into the support, so an external odd
square in K times the shifts of a closed set rules out the whole core, for
every exponent and every support. This generalizes the 7,13 collision
(T = {13}) and the external square condition (T empty). For example
c = 3^2*5^2*19^2 gives 13*181 in K and 1+181 = 2*7*13. Below 3*10^9 this
closes 83% of the cores left by the parent. Only cores where no closed set
collides remain. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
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

/-- A closed set of external primes is forced into the support. -/
def H1 : Prop :=
  ∀ (a c z K : ℕ) (S T : Finset ℕ), (∀ r ∈ S, r.Prime) →
    (∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬t ∣ c) →
    (∀ t ∈ T, t ∣ K * ∏ r ∈ T, (1+r)) →
    z*K*(∏ r ∈ S, (1+r)) = 2*(2^a*c)*∏ r ∈ S, r → T ⊆ S

/-- The fork bound for cores where no closed set collides. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    (∀ T : Finset ℕ, (∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬t ∣ c) →
      (∀ t ∈ T, t ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) * ∏ r ∈ T, (1+r)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) * ∏ r ∈ T, (1+r)) →
    ∃ M : ℕ, ∀ a : ℕ, (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
    q ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) → ¬ q ∣ 2^a+1) → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      let V := S.filter (fun r => r % 8 = 7)
      let L := V.filter (fun r => c < r)
      (∀ r ∈ L, (V.filter (fun p => r ∣ 1+p)).card ≤ 1) →
      (∀ p ∈ V, ∀ r ∈ L, r ∣ 1+p → 8*r ∣ 1+p) →
      (∃ p ∈ V, 2 ≤ (L.filter (fun r => r ∣ 1+p)).card) →
      (∑ p ∈ V, ((L.filter (fun r => r ∣ 1+p)).card - 1)) ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2 c hc hpow hcard h91 _core
  by_cases gen : (∀ T : Finset ℕ, (∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬t ∣ c) →
      (∀ t ∈ T, t ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) * ∏ r ∈ T, (1+r)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) * ∏ r ∈ T, (1+r))
  · exact h2 c hc hpow hcard h91 gen
  refine ⟨0, ?_⟩
  intro a _seed S b u ha _ _ hs bal
  exfalso
  apply gen
  intro T hT hTK q hq hq2 hqc hdq
  have hc0 : c ≠ 0 := by obtain ⟨k,hk⟩ := hc; omega
  have bal' : (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p))*(∏ r ∈ S, (1+r))
      = 2*(2^a*c)*∏ r ∈ S, r := by
    rw [← sigma_power_two_times (by omega) hc hc0]; exact bal
  have hsub := h1 a c (2^a+1) _ S T (fun p h => (hs p h).1) hT hTK bal'
  rw [show 2*(2^a*c) = 2^(a+1)*c by rw [pow_succ]; ac_rfl] at bal'
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2.no_external_square hq hq2 hqc
    (fun p h => (hs p h).1) bal'
    (hdq.trans (mul_dvd_mul (dvd_mul_left _ _) (Finset.prod_dvd_prod_of_subset T S _ hsub)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1
