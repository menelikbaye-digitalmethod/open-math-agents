import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1
-- Credit: @tsik2011-dev

/-!
# Multi-collision multiplicity and simple/repeated split for gcd(n, F'(1))

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1` (`(n.gcd d).primeFactors.card ≤ K`
for the non-admissible unitary perfect family) via two unconditional structural lemmas proved
below before `def H1`:

1. `multi_collision_of_mem_gcd_primeFactors`: Using `∏ q ∈ n.primeFactors, (1 + q ^ e_q) = 2 * n`
   and `d = ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, (1 + t ^ e_t)`, no prime
   `p ∈ (n.gcd d).primeFactors` can divide only one factor `1 + q₀ ^ e_{q₀}` (since that would
   make `p` divide every summand `g r` for `r ≠ q₀` while `p ∤ g q₀`, contradicting `p ∣ d`).
   Hence every `p ∈ (n.gcd d).primeFactors` divides `1 + q ^ e_q` for at least `2` distinct
   primes `q ∈ n.primeFactors.erase p`.
2. `factorization_eq_one_of_odd_not_mem_S`: Every odd prime `p ∈ n.primeFactors` outside `S` is
   unitarily simple (`n.factorization p = 1`).

This splits the collision prime count cleanly modulo the single prime `p = 2` into:
- `H1`: Simple odd multi-collision primes (`p ∈ n.primeFactors`, `p ≠ 2`, `p ∉ S`, `n.factorization p = 1`).
- `H2`: Repeated odd multi-collision primes (`p ∈ S`, `p ∣ d`, dividing `≥ 2` other shifts).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1

open Finset

theorem multi_collision_of_mem_gcd_primeFactors {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ (n.gcd (∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q,
      (1 + t ^ n.factorization t))).primeFactors) :
    2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ 1 + q ^ n.factorization q)).card := by
  classical
  let f : ℕ → ℕ := fun q => 1 + q ^ n.factorization q
  let g : ℕ → ℕ := fun q => ∏ t ∈ n.primeFactors.erase q, f t
  let d : ℕ := ∑ q ∈ n.primeFactors, g q
  change p ∈ (n.gcd d).primeFactors at hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_gcd : p ∣ n.gcd d := Nat.dvd_of_mem_primeFactors hp
  have hpn : p ∣ n := hp_gcd.trans (Nat.gcd_dvd_left n d)
  have hpd : p ∣ d := hp_gcd.trans (Nat.gcd_dvd_right n d)
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn.2.ne'⟩
  have hprod : ∏ q ∈ n.primeFactors, f q = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have hp_prod : p ∣ ∏ q ∈ n.primeFactors, f q := by
    rw [hprod]
    exact hpn.trans (dvd_mul_left n 2)
  have hp_not_fp : ¬ p ∣ f p := by
    intro hfp
    have hfac : 1 ≤ n.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpmem
      omega
    have hppow : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    have hp1 : p ∣ 1 := by
      have : f p = p ^ n.factorization p + 1 := by dsimp [f]; omega
      rw [this] at hfp
      exact (Nat.dvd_add_right hppow).mp hfp
    exact hp_prime.not_dvd_one hp1
  let hits := (n.primeFactors.erase p).filter (fun q => p ∣ f q)
  have hhits_pos : 0 < hits.card := by
    obtain ⟨q, hq, hfq⟩ := (hp_prime.prime.dvd_finsetProd_iff f).mp hp_prod
    have hqp : q ≠ p := by
      rintro rfl
      exact hp_not_fp hfq
    exact card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_erase.mpr ⟨hqp, hq⟩, hfq⟩⟩
  change 2 ≤ hits.card
  by_contra hlt
  have hcard1 : hits.card = 1 := by omega
  obtain ⟨q₀, hq₀_eq⟩ := card_eq_one.mp hcard1
  have hq₀_mem : q₀ ∈ hits := by rw [hq₀_eq]; exact mem_singleton_self q₀
  have hq₀_er : q₀ ∈ n.primeFactors.erase p := (mem_filter.mp hq₀_mem).1
  have hq₀_T : q₀ ∈ n.primeFactors := (mem_erase.mp hq₀_er).2
  have hnot_div_others : ∀ t ∈ n.primeFactors.erase q₀, ¬ p ∣ f t := by
    intro t ht hft
    by_cases htp : t = p
    · subst htp
      exact hp_not_fp hft
    · have ht_hits : t ∈ hits :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨htp, (mem_erase.mp ht).2⟩, hft⟩
      rw [hq₀_eq, mem_singleton] at ht_hits
      exact (mem_erase.mp ht).1 ht_hits
  have hrest : p ∣ ∑ r ∈ n.primeFactors.erase q₀, g r := by
    apply Finset.dvd_sum
    intro r hr
    have hq₀_er_r : q₀ ∈ n.primeFactors.erase r :=
      mem_erase.mpr ⟨(mem_erase.mp hr).1.symm, hq₀_T⟩
    exact ((mem_filter.mp hq₀_mem).2).trans (dvd_prod_of_mem f hq₀_er_r)
  have hsum : d = (∑ r ∈ n.primeFactors.erase q₀, g r) + g q₀ :=
    (sum_erase_add n.primeFactors g hq₀_T).symm
  have hpg₀ : p ∣ g q₀ := by
    rw [hsum] at hpd
    exact (Nat.dvd_add_right hrest).mp hpd
  obtain ⟨t, ht, hft⟩ := (hp_prime.prime.dvd_finsetProd_iff f).mp hpg₀
  exact hnot_div_others t ht hft

theorem factorization_eq_one_of_odd_not_mem_S {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hpmem : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S) :
    n.factorization p = 1 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hnot_sq : ¬ p ^ 2 ∣ n := fun hsq => hpS ((hS p).mpr ⟨hp_prime, hp2, hsq⟩)
  have hlt2 : n.factorization p < 2 := by
    by_contra! hge2
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hsqpow : p ^ 2 ∣ p ^ n.factorization p := Nat.pow_dvd_pow p hge2
    exact hnot_sq (hsqpow.trans hdvd)
  have hpos : 0 < n.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpmem
    omega
  omega

/-- Bound the number of simple odd primes in gcd(n, d) dividing at least two shifts. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
    ((n.gcd d).primeFactors.filter (fun p =>
      p ≠ 2 ∧ p ∉ S ∧ n.factorization p = 1 ∧
      2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card ≤ K

/-- Bound the number of repeated odd primes in gcd(n, d) dividing at least two shifts. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let f := fun q : ℕ => 1 + q ^ n.factorization q
    let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
    ((n.gcd d).primeFactors.filter (fun p =>
      p ∈ S ∧ 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1.H1 := by
  classical
  rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
  refine ⟨K₁ + K₂ + 1, ?_⟩
  intro n hn hnsq S hS hfail
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  let d := ∑ q ∈ n.primeFactors, ∏ t ∈ n.primeFactors.erase q, f t
  let U := (n.gcd d).primeFactors
  let U₁ := U.filter (fun p => p ≠ 2 ∧ p ∉ S ∧ n.factorization p = 1 ∧
    2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)
  let U₂ := U.filter (fun p => p ∈ S ∧
    2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)
  have hsub : U ⊆ U₁ ∪ U₂ ∪ {2} := by
    intro p hp
    have hmulti : 2 ≤ ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card :=
      multi_collision_of_mem_gcd_primeFactors hn hp
    by_cases hp2 : p = 2
    · exact mem_union_right _ (by simp [hp2])
    · apply mem_union_left
      by_cases hpS : p ∈ S
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, hpS, hmulti⟩)
      · have hpn : p ∣ n := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left n d)
        have hpmem : p ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpn, hn.2.ne'⟩
        have hfac1 : n.factorization p = 1 :=
          factorization_eq_one_of_odd_not_mem_S hS hpmem hp2 hpS
        exact mem_union_left _ (mem_filter.mpr ⟨hp, hp2, hpS, hfac1, hmulti⟩)
  have hcard_le : U.card ≤ U₁.card + U₂.card + 1 := by
    calc
      U.card ≤ (U₁ ∪ U₂ ∪ {2}).card := card_le_card hsub
      _ ≤ (U₁ ∪ U₂).card + ({2} : Finset ℕ).card := card_union_le _ _
      _ ≤ U₁.card + U₂.card + 1 := by
        have h12 := card_union_le U₁ U₂
        simp only [card_singleton]
        omega
  have h1 : U₁.card ≤ K₁ := hK₁ n hn hnsq S hS hfail
  have h2 : U₂.card ≤ K₂ := hK₂ n hn hnsq S hS hfail
  change U.card ≤ K₁ + K₂ + 1
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1
