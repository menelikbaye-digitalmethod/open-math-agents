import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# A modulo-three obstruction for the valuation bound in Erdős 1052

Credit: @bdolan02. The single-copy-of-three observation is due to @endrehj
(desk note 224030); the square obstruction and exponent parity also appear
in @saientropy's sibling reduction. The prime-divisor lemma used below
is already proved in the imported Graham1052 namespace.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2

theorem prime_product_squarefree (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime (f := fun p : ℕ => p)
  · intro p hp r hr hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS r hr)).mpr hne)
  · intro p hp
    exact (hS p hp).squarefree

theorem prime_in_supply {a q e r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hd : r ∣ (2 ^ (a+1) * q^e) * ∏ p ∈ S, p) : r ∈ S := by
  rcases hr.dvd_mul.mp hd with core | outside
  · rcases hr.dvd_mul.mp core with two | base
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow two))).elim
    · exact (hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow base))).elim
  · obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp outside
    exact ((Nat.prime_dvd_prime_iff_eq hr (hS p hp)).mp hrp) ▸ hp

/-- If the odd core supplies a factor of three, then the power-of-two
    component must supply the core prime itself. -/
theorem core_three_sieve {a q e : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2) (he : Odd e)
    (hS : ∀ p ∈ S, p.Prime)
    (balance : (1+2^a) * (1+q^e) * (∏ p ∈ S, (1+p)) =
        (2^(a+1) * q^e) * ∏ p ∈ S, p) :
    Even a ∧ q ∣ 1+2^a ∧ q % 12 = 5 ∧ 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2 := by
  have h3q : 3 ≠ q := by omega
  have three_core : 3 ∣ 1 + q^e := by
    have hbase : 3 ∣ 1+q := by omega
    exact hbase.trans (by simpa only [one_pow] using he.nat_add_dvd_pow_add_pow 1 q)
  have cop : Nat.Coprime 9 (2^(a+1)*q^e) :=
    (((by decide : Nat.Coprime 3 2).pow_right (a+1)).mul_right
      (((Nat.coprime_primes Nat.prime_three hq).mpr h3q).pow_right e)).pow_left 2
  have no_nine : ¬ 9 ∣ (1+2^a) * (1+q^e) * (∏ p ∈ S, (1+p)) := by
    rw [balance]
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp (prime_product_squarefree S hS)
      3 Nat.prime_three (cop.dvd_of_dvd_mul_left h)
  have three_not_two : ¬ 3 ∣ 1+2^a := by
    intro h
    exact no_nine (dvd_mul_of_dvd_left (mul_dvd_mul h three_core) _)
  have aeven : Even a := by
    by_contra hn
    have hodd := Nat.not_even_iff_odd.mp hn
    exact three_not_two ((by decide : 3 ∣ 1+(2:ℕ)).trans
      (by simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 1 (2:ℕ)))
  have twopow : (2:ℕ) ∣ 2^a := dvd_pow_self _ (by omega)
  have m3 : (1+2^a) % 3 = 2 := by
    obtain ⟨k,hk⟩ := aeven
    have h := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
    rw [← pow_mul, one_pow, show 2*k = a by omega] at h
    have : 2^a % 3 = 1 := h
    omega
  have outside : ∀ p ∈ S, p % 3 ≠ 2 := by
    intro p hp hbad
    have hp3 : 3 ∣ ∏ r ∈ S, (1+r) :=
      (show 3 ∣ 1+p by omega).trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r) hp)
    exact no_nine (mul_dvd_mul (dvd_mul_of_dvd_right three_core _) hp3)
  obtain ⟨r,hr,hrM,hrmod⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.exists_prime_mod3 _ m3
  have rcore : r = q := by
    by_contra hn
    have hr2 : r ≠ 2 := by rintro rfl; omega
    have hs := prime_in_supply hq hS hr hr2 hn
      (balance ▸ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrM _) _))
    exact outside r hs hrmod
  have qM : q ∣ 1+2^a := rcore ▸ hrM
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v,hv⟩ := aeven
  have root : ((2 : ZMod q)^v)^2 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr qM
    push_cast at hz
    rw [pow_two, ← pow_add, ← hv]
    linear_combination hz
  have qfour := ZMod.mod_four_ne_three_of_sq_eq_neg_one root
  have qodd := hq.eq_two_or_odd.resolve_left hq2
  have three_mem : 3 ∈ S := prime_in_supply hq hS Nat.prime_three (by decide) h3q
    (balance ▸ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right three_core _) _))
  exact ⟨⟨v,hv⟩, qM, by omega, three_mem, outside⟩


/-- The whole class of odd powers of prime bases congruent to eleven
    modulo twelve is impossible, uniformly in the exponent on two. -/
theorem impossible_single_core (q k a : ℕ) (S : Finset ℕ)
    (hq : q.Prime) (hqr : q % 12 = 11) (hk : Odd k) (ha : 0 < a)
    (hs : ∀ p ∈ S, p.Prime) :
    (1+2^a)*(1+q^k)*(∏ p ∈ S, (1+p)) ≠ (2*(2^a*q^k))*(∏ p ∈ S, p) := by
  intro balance
  rw [show 2*(2^a*q^k) = 2^(a+1)*q^k by ring] at balance
  have sieve := (core_three_sieve ha hq (by omega) (by omega) hk hs balance).2.2.1
  omega

/-- Outside the odd-exponent, minus-one-modulo-three prime bases, keep the
    usual valuation problem with its two prime-power factors explicit. -/
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → q^e ≠ 9 → (q % 3 ≠ 2 ∨ Even e) →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1+2^a)*(1+q^e)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*q^e) →
      (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*q^e)*(∏ p ∈ S, p) →
      ∀ p ∈ S, (1+p).factorization 2 ≤ V

/-- In the odd-exponent minus-one-modulo-three branch only bases congruent
    to five modulo twelve and outside primes congruent to seven modulo
    twelve still need a bound. The exponent on two is also constrained. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q % 12 = 5 → 2 ≤ e → Odd e →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card → Even a → q ∣ 1+2^a →
      S ⊆ Finset.Icc 3 ((1+2^a)*(1+q^e)) → 3 ∈ S →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*q^e) → (∀ p ∈ S, p % 3 ≠ 2) →
      (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*q^e)*(∏ p ∈ S, p) →
      ∀ p ∈ S, p % 12 = 7 → (1+p).factorization 2 ≤ V

theorem small_valuation {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 3 ≠ 2) (hp12 : p % 12 ≠ 7) : (1+p).factorization 2 ≤ 2 := by
  by_cases three : p = 3
  · subst p
    change ((2:ℕ)^2).factorization 2 ≤ 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  · have hn3 : ¬ 3 ∣ p := fun h => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    have low : ¬ 4 ∣ 1+p := by omega
    by_contra! h
    exact low ((Nat.prime_two.pow_dvd_iff_le_factorization (n := 1+p) (by omega)).mpr
      (by omega : 2 ≤ (1+p).factorization 2))

theorem normalized_bound (h1 : H1) (h2 : H2) {q e : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he : 2 ≤ e) (hne : q^e ≠ 9) :
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1+2^a)*(1+q^e)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*q^e) →
      (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = (2^(a+1)*q^e)*(∏ p ∈ S, p) →
      ∀ p ∈ S, (1+p).factorization 2 ≤ V := by
  by_cases elsewhere : q % 3 ≠ 2 ∨ Even e
  · exact h1 q e hq hq2 he hne elsewhere
  push Not at elsewhere
  obtain ⟨hq3,he_not_even⟩ := elsewhere
  have hodd : Odd e := Nat.not_even_iff_odd.mp he_not_even
  by_cases allowed : q % 12 = 5
  · obtain ⟨V, bound⟩ := h2 q e hq allowed he hodd
    refine ⟨max V 2, ?_⟩
    intro a S ha hcard hcap hS hbal p hp
    obtain ⟨haeven, hdiv, _, hthree, hclasses⟩ :=
      core_three_sieve (by omega) hq hq2 hq3 hodd (fun r hr => (hS r hr).1) hbal
    by_cases congruent : p % 12 = 7
    · exact (bound a S ha hcard haeven hdiv hcap hthree hS hclasses hbal p hp congruent).trans
        (le_max_left _ _)
    · have lo := (Finset.mem_Icc.mp (hcap hp)).1
      exact (small_valuation (hS p hp).1 (by omega) (hclasses p hp) congruent).trans (le_max_right _ _)
  · refine ⟨0, ?_⟩
    intro a S ha _ _ hS hbal
    have qodd := hq.eq_two_or_odd.resolve_left hq2
    have impossible := impossible_single_core q e a S hq (by omega) hodd (by omega)
      (fun r hr => (hS r hr).1)
    rw [show 2*(2^a*q^e) = 2^(a+1)*q^e by ring] at impossible
    exact (impossible hbal).elim

/-- Evaluate the two factors in the unitary divisor product for a single
    odd prime power. This uses the same expansion as @saientropy's R1. -/
theorem expand_core {q e a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (he : 0 < e) (ha : 0 < a) :
    (∏ r ∈ (2^a*q^e).primeFactors, (1+r^(2^a*q^e).factorization r)) =
      (1+2^a)*(1+q^e) := by
  have htwo : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have hprime : q^e ≠ 0 := pow_ne_zero _ hq.ne_zero
  have support : (2^a*q^e).primeFactors = {2,q} := by
    rw [Nat.primeFactors_mul htwo hprime, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
      Nat.primeFactors_prime_pow he.ne' hq]
    ext x
    simp
  rw [support, Finset.prod_pair hq2.symm, Nat.factorization_mul htwo hprime,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hq]
  simp [Finsupp.add_apply, hq2, Ne.symm hq2]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 c hodd hpower hcard hnine
  obtain ⟨q, hsupport⟩ := Finset.card_eq_one.mp hcard
  have hmem : q ∈ c.primeFactors := by simp [hsupport]
  have hq := Nat.prime_of_mem_primeFactors hmem
  have hdiv := Nat.dvd_of_mem_primeFactors hmem
  have hcpos : c ≠ 0 := by rintro rfl; simp at hodd
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdiv)
  obtain ⟨e, he, hc⟩ : ∃ e : ℕ, 2 ≤ e ∧ c = q^e := by
    have h := Nat.prod_factorization_pow_eq_self hcpos
    rw [Finsupp.prod, Nat.support_factorization, hsupport, Finset.prod_singleton] at h
    exact ⟨_, hpower q hmem, h.symm⟩
  subst c
  obtain ⟨V, bound⟩ := normalized_bound h1 h2 hq hq2 he hnine
  refine ⟨V, ?_⟩
  intro a S
  dsimp only
  intro ha hcardS hcap hS hbal
  have expan := expand_core (a := a) hq hq2 (by omega : 0 < e) (by omega)
  rw [expan] at hcap hbal
  rw [show 2*(2^a*q^e) = 2^(a+1)*q^e by ring] at hbal
  exact bound a S ha hcardS hcap hS hbal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2
