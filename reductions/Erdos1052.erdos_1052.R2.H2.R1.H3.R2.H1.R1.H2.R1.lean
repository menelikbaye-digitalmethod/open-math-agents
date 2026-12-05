import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1

/-! An external square in the fixed numerator rules out the entire core.
A common external prime of the fixed numerator and the seed rules out
the exponent, independently of the support. A child up to the fixed core cutoff can be charged only once across all
parents. After deleting these children, only forks with two children above
the cutoff can make a positive contribution. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1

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

private theorem admissible_of_balance {a c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 0 < a) (hp : ∀ p ∈ S, p.Prime)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*∏ p ∈ S, p) : (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
    ¬ q*q ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p)) ∧ (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
    q ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) → ¬ q ∣ 2^a+1) := by
  rw [sigma_power_two_times ha hc hc.pos.ne',
    show 2*(2^a*c) = 2^(a+1)*c by rw [pow_succ]; ac_rfl] at bal
  constructor
  · intro q hq h2 hqc hd
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2.no_external_square
      hq h2 hqc hp bal ((hd.mul_left _).mul_right _)
  · intro q hq h2 hqc hK hz
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2.no_external_square
      hq h2 hqc hp bal ((mul_dvd_mul hz hK).mul_right _)

/-- Multiplicity one on the right of the balance prevents repeated incidences. -/
def H1 : Prop :=
  ∀ (b u : ℕ) (S : Finset ℕ), b ≠ 0 →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
    ∀ r ∈ S, r ≠ 2 → (S.filter (fun p => r ∣ 1+p)).card ≤ 1

/-- Deleting children up to a cutoff costs at most one per deleted label. -/
def H2 : Prop :=
  ∀ (V : Finset ℕ) (c : ℕ),
    (∀ r ∈ V, (V.filter (fun p => r ∣ 1+p)).card ≤ 1) →
    let L := V.filter (fun r => c < r)
    (∑ p ∈ V, ((V.filter (fun r => r ∣ 1+p)).card - 1)) ≤
      c + 1 + ∑ p ∈ V, ((L.filter (fun r => r ∣ 1+p)).card - 1)

/-- Only supports with a fork between two large children need a further bound. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
    ¬ q*q ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p)) →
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1.H2 := by
  intro hu hd hb c hc hpow hcard h91
  by_cases core : (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
    ¬ q*q ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  swap
  · refine ⟨0, ?_⟩
    intro a S b u ha _ _ hs bal
    exact (core (admissible_of_balance hc (by omega : 0 < a) (fun p h => (hs p h).1) bal).1).elim
  obtain ⟨M, hM⟩ := hb c hc hpow hcard h91 core
  refine ⟨c + 1 + M, ?_⟩
  intro a S b u ha hS4 hsub hs hbal V
  let L := V.filter (fun r => c < r)
  have huniq (r) (hr : r ∈ V) : (V.filter (fun p => r ∣ 1+p)).card ≤ 1 := by
    obtain ⟨hrs, hr7⟩ := Finset.mem_filter.mp hr
    have hc0 : c ≠ 0 := by obtain ⟨k,hk⟩ := hc; omega
    have h := hu b u S (mul_ne_zero (by positivity) hc0) hs hbal r hrs (by omega)
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))) h
  apply (hd V c huniq).trans
  apply Nat.add_le_add_left
  by_cases h : ∃ p ∈ V, 2 ≤ (L.filter (fun r => r ∣ 1+p)).card
  · have seed := (admissible_of_balance hc (by omega : 0 < a) (fun p h => (hs p h).1) hbal).2
    apply hM a seed S ha hS4 hsub hs hbal (fun r hr => huniq r (Finset.mem_filter.mp hr).1) _ h
    intro p hp r hr hd
    have hp7 := (Finset.mem_filter.mp hp).2
    have hrV : r ∈ V := (Finset.mem_filter.mp hr).1
    obtain ⟨hrS, hr7⟩ := Finset.mem_filter.mp hrV
    have cop := ((Nat.coprime_primes Nat.prime_two (hs r hrS).1).mpr (by omega)).pow_left 3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 8 r from cop) (by omega) hd
  · have hz : (∑ p ∈ V, ((L.filter (fun r => r ∣ 1+p)).card - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hsmall : ¬ 2 ≤ (L.filter (fun r => r ∣ 1+p)).card := fun hh => h ⟨p,hp,hh⟩
      omega
    exact hz.trans_le (Nat.zero_le _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1
