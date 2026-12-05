import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3
import Mathlib

/-!
Aurifeuillean factorization of `2 ^ (4 * k + 2) + 1` and mod-4 congruence for prime-pair
divisors in Erdos problem 1052, splitting `a = 2 (mod 4)` pairs into same-branch
(`p * r | L` or `p * r | M`) and cross-branch (`(p | L /\ r | M)` or `(p | M /\ r | L)`)
configurations.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1

theorem aurifeuillean_factorization {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) ∧
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) = 2 ^ (4 * k + 2) + 1 ∧
    Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle1 : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 := by omega
  refine ⟨hle, ?_, ?_⟩
  · have h1 : (2 : ℤ) ^ (4 * k + 2) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      omega
    have h2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    zify [hle1]
    rw [h1]
    linear_combination -h2
  · apply Nat.coprime_of_dvd
    intro q hqp hqL hqM
    have h2k2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    have hdiff : (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) - (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) =
        2 ^ (k + 2) := by omega
    have hq_diff : q ∣ 2 ^ (k + 2) := by
      rw [← hdiff]
      exact Nat.dvd_sub hqM hqL
    have hq2 : q = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow hq_diff)).resolve_left hqp.ne_one
    subst hq2
    have h2_pow1 : 2 ∣ 2 ^ (2 * k + 1) := by
      rw [show 2 * k + 1 = (2 * k) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    have h2_pow2 : 2 ∣ 2 ^ (k + 1) := by
      rw [pow_succ']
      exact dvd_mul_right 2 _
    have hqM' : 2 ∣ (2 ^ (2 * k + 1) + 2 ^ (k + 1)) + 1 := by rwa [add_right_comm]
    have h2_dvd_one : 2 ∣ 1 := (Nat.dvd_add_right (dvd_add h2_pow1 h2_pow2)).mp hqM'
    omega

theorem orderOf_two_mod_odd_prime_dvd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) (ha1 : 1 ≤ a) :
    2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := by omega
  have hp_gt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hcast : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow_a : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hcast
  have hneg_ne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -h
      simpa using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  have hpow_2a : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hpow_a]
    norm_num
  have hdvd_2a : orderOf (2 : ZMod p) ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hpow_2a
  have hndvd_a : ¬ orderOf (2 : ZMod p) ∣ a := by
    intro hda
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    exact hneg_ne (hpow_a.symm.trans h1)
  have ho0 : orderOf (2 : ZMod p) ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd_2a
  have h2k_dvd : 2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod p) := by
    by_contra hnot
    have hlt : (orderOf (2 : ZMod p)).factorization 2 < a.factorization 2 + 1 :=
      Nat.lt_of_not_le fun hge =>
        hnot ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ho0).mpr hge)
    have hfac_le : ∀ q : ℕ, (orderOf (2 : ZMod p)).factorization q ≤ a.factorization q := by
      intro q
      by_cases hq2 : q = 2
      · subst hq2
        omega
      · have hle_2a_q : (orderOf (2 : ZMod p)).factorization q ≤ (2 * a).factorization q :=
          (Nat.factorization_le_iff_dvd ho0 (by omega)).mpr hdvd_2a q
        rw [Nat.factorization_mul (by norm_num) ha0, Finsupp.add_apply,
          Nat.prime_two.factorization] at hle_2a_q
        simp only [Finsupp.single_apply, Ne.symm hq2, ↓reduceIte, zero_add] at hle_2a_q
        exact hle_2a_q
    exact hndvd_a ((Nat.factorization_le_iff_dvd ho0 ha0).mp hfac_le)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact absurd (Nat.le_of_dvd (by norm_num) h2dvd) (by omega)
  exact h2k_dvd.trans (ZMod.orderOf_dvd_card_sub_one h2ne0)

theorem mod_four_eq_one_of_dvd_aurifeuillean {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha5 : 5 ≤ a) (ha42 : a % 4 = 2) (hd : p ∣ 2 ^ a + 1) : p % 4 = 1 := by
  have ha0 : a ≠ 0 := by omega
  have h2a : 2 ∣ a := ⟨a / 2, by omega⟩
  have ha_fac : 1 ≤ a.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two ha0).mp h2a
  have h2k : 2 ^ (a.factorization 2 + 1) ∣ p - 1 := orderOf_two_mod_odd_prime_dvd hp hp2 hd (by omega)
  have h4 : 2 ^ 2 ∣ 2 ^ (a.factorization 2 + 1) := Nat.pow_dvd_pow 2 (by omega)
  have h4p : 4 ∣ p - 1 := by simpa using h4.trans h2k
  have hpmod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have := hp.two_le
  omega

theorem aurifeuillean_pair_split {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hk : 1 ≤ k) (hpr : p * r ∣ 2 ^ (4 * k + 2) + 1) :
    let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
    let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
    (p * r ∣ L ∨ p * r ∣ M) ∨ ((p ∣ L ∧ r ∣ M) ∨ (p ∣ M ∧ r ∣ L)) := by
  obtain ⟨_, hfac, _⟩ := aurifeuillean_factorization hk
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hmul : p * r ∣ L * M := by rwa [hfac]
  have hpLM : p ∣ L * M := (dvd_mul_right p r).trans hmul
  have hrLM : r ∣ L * M := (dvd_mul_left r p).trans hmul
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hne
  rcases hp.dvd_mul.mp hpLM with hpL | hpM <;> rcases hr.dvd_mul.mp hrLM with hrL | hrM
  · exact Or.inl (Or.inl (hcop.mul_dvd_of_dvd_of_dvd hpL hrL))
  · exact Or.inr (Or.inl ⟨hpL, hrM⟩)
  · exact Or.inr (Or.inr ⟨hpM, hrL⟩)
  · exact Or.inl (Or.inr (hcop.mul_dvd_of_dvd_of_dvd hpM hrM))

/-- Same-branch Aurifeuillean prime-pair bound: both `p` and `r` divide `L` or both divide `M`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B1 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
      let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
      6 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      (p * r ∣ L ∨ p * r ∣ M) → min p r ≤ B1

/-- Cross-branch Aurifeuillean prime-pair bound: `p` and `r` divide opposite factors `L` and `M`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
      let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
      6 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      ((p ∣ L ∧ r ∣ M) ∨ (p ∣ M ∧ r ∣ L)) → min p r ≤ B2

/-- Combines the same-branch and cross-branch Aurifeuillean prime-pair bounds into parent H2. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨B1, hB1⟩ := h1 c hc hpow
  obtain ⟨B2, hB2⟩ := h2 c hc hpow
  refine ⟨max B1 B2, fun a S ha5 hS4 hSsub hSprime heq ha42 p r hp hr hpr hpS hrS hne => ?_⟩
  have ha6 : 6 ≤ a := by omega
  have hk1 : 1 ≤ a / 4 := by omega
  have ha_eq : 4 * (a / 4) + 2 = a := by omega
  have h2_dvd_b : 2 ∣ 2 ^ a * c := by
    refine dvd_mul_of_dvd_left ?_ c
    rw [show a = (a - 1) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  have hp_ne2 : p ≠ 2 := fun h => (hSprime p hpS).2 (h ▸ h2_dvd_b)
  have hr_ne2 : r ≠ 2 := fun h => (hSprime r hrS).2 (h ▸ h2_dvd_b)
  have hp4 : p % 4 = 1 :=
    mod_four_eq_one_of_dvd_aurifeuillean hp hp_ne2 ha5 ha42 ((dvd_mul_right p r).trans hpr)
  have hr4 : r % 4 = 1 :=
    mod_four_eq_one_of_dvd_aurifeuillean hr hr_ne2 ha5 ha42 ((dvd_mul_left r p).trans hpr)
  have hpr_k : p * r ∣ 2 ^ (4 * (a / 4) + 2) + 1 := by rwa [ha_eq]
  rcases aurifeuillean_pair_split hp hr hne hk1 hpr_k with hsame | hcross
  · exact (hB1 a S ha6 hS4 hSsub hSprime heq ha42 p r hp hr hp4 hr4 hpS hrS hne hsame).trans
      (le_max_left _ _)
  · exact (hB2 a S ha6 hS4 hSsub hSprime heq ha42 p r hp hr hp4 hr4 hpS hrS hne hcross).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1
