import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3
import Mathlib

/-!
Mod-4 congruence and even-exponent Fermat elimination for the 2-adic valuation bound
on non-core odd primes in Erdos problem 1052 (multi-prime odd powerful core `225 <= c`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1

theorem c_ge_225 {c : ℕ} (hc_odd : Odd c) (hc_pow : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hc_card : 2 ≤ c.primeFactors.card) : 225 ≤ c := by
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    simp at hc_odd
  obtain ⟨q1, hq1, q2, hq2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < c.primeFactors.card)
  have hodd_prime : ∀ q ∈ c.primeFactors, q.Prime ∧ 3 ≤ q ∧ q ^ 2 ∣ c := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ c := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨m, hm⟩ := hqd
      obtain ⟨k, hk⟩ := hc_odd
      omega
    have hqmod : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq_ne2
    have := hqp.two_le
    have hqpow : q ^ 2 ∣ c :=
      (Nat.pow_dvd_pow q (hc_pow q hq)).trans (Nat.ordProj_dvd c q)
    exact ⟨hqp, by omega, hqpow⟩
  obtain ⟨hq1p, hq1_ge3, hq1_sq⟩ := hodd_prime q1 hq1
  obtain ⟨hq2p, hq2_ge3, hq2_sq⟩ := hodd_prime q2 hq2
  have hq1_mod : q1 % 2 = 1 := hq1p.eq_two_or_odd.resolve_left (by omega)
  have hq2_mod : q2 % 2 = 1 := hq2p.eq_two_or_odd.resolve_left (by omega)
  have hcop : Nat.Coprime (q1 ^ 2) (q2 ^ 2) :=
    ((Nat.coprime_primes hq1p hq2p).mpr hne).pow 2 2
  have hdvd : q1 ^ 2 * q2 ^ 2 ∣ c := hcop.mul_dvd_of_dvd_of_dvd hq1_sq hq2_sq
  have hle : q1 ^ 2 * q2 ^ 2 ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hc_ne0) hdvd
  have h225 : 225 ≤ q1 ^ 2 * q2 ^ 2 := by
    by_cases h1 : q1 = 3
    · subst h1
      have h2 : 5 ≤ q2 := by omega
      nlinarith
    · have h1ge : 5 ≤ q1 := by omega
      by_cases h2 : q2 = 3
      · subst h2
        nlinarith
      · have h2ge : 5 ≤ q2 := by omega
        calc (225 : ℕ) ≤ 5 ^ 2 * 5 ^ 2 := by norm_num
          _ ≤ q1 ^ 2 * q2 ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1ge 2) (Nat.pow_le_pow_left h2ge 2)
  omega

theorem u_eq_mul_sigmaStar {c a : ℕ} (hc_odd : Odd c) (ha5 : 5 ≤ a) :
    let b := 2 ^ a * c
    (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    simp at hc_odd
  have h2_ndvd_c : ¬ 2 ∣ c := fun h => by obtain ⟨k, hk⟩ := hc_odd; omega
  have h2_nmem_c : 2 ∉ c.primeFactors := fun h => h2_ndvd_c (Nat.dvd_of_mem_primeFactors h)
  have hc_fac2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_ndvd_c
  have h2a_ne0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have ha_ne0 : a ≠ 0 := by omega
  have hb_pf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a_ne0 hc_ne0, Nat.primeFactors_pow 2 ha_ne0,
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hb_fac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a_ne0 hc_ne0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hc_fac2, add_zero]
  have hb_fac_odd : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := fun h => h2_nmem_c (h ▸ hq)
    have hq_ndvd : ¬ q ∣ 2 ^ a := fun h => by
      rcases (Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow h) with h1 | h2
      · exact hqp.ne_one h1
      · exact hq_ne2 h2
    rw [Nat.factorization_mul h2a_ne0 hc_ne0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd, zero_add]
  dsimp only
  rw [hb_pf, Finset.prod_insert h2_nmem_c, hb_fac2]
  congr 1
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [hb_fac_odd q hq]

theorem two_adic_balance_multi {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha5 : 5 ≤ a)
    (hSprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 := by
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    simp at hc_odd
  have h2_ndvd_c : ¬ 2 ∣ c := fun h => by obtain ⟨k, hk⟩ := hc_odd; omega
  have hc_fac2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_ndvd_c
  have h2a_ne0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hb_ne0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a_ne0 hc_ne0
  have hb_fac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a_ne0 hc_ne0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hc_fac2, add_zero]
  have h2_dvd_b : 2 ∣ 2 ^ a * c := by
    refine dvd_mul_of_dvd_left ?_ c
    rw [show a = (a - 1) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  have hu := u_eq_mul_sigmaStar hc_odd ha5
  dsimp only at hu
  rw [hu] at heq
  have h12a_ne0 : 1 + 2 ^ a ≠ 0 := by positivity
  have hsig_ne0 : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hS1_ne0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hS_ne0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hSprime p hp).1.ne_zero)
  have h2b_ne0 : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero (by decide) hb_ne0
  have h12a_fac2 : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have h2_dvd_2a : 2 ∣ 2 ^ a := by
      rw [show a = (a - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    have h2_dvd_1 : 2 ∣ 1 := (Nat.dvd_add_left h2_dvd_2a).mp hdvd
    omega
  have hlhs_fac2 : ((1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      ∏ p ∈ S, (1 + p)).factorization 2 =
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul (mul_ne_zero h12a_ne0 hsig_ne0) hS1_ne0, Finsupp.add_apply,
      Nat.factorization_mul h12a_ne0 hsig_ne0, Finsupp.add_apply, h12a_fac2, zero_add,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.factorization_prod_apply _ _ (fun _ _ => by positivity),
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.factorization_prod_apply _ _ (fun _ _ => by positivity)]
  have hrhs_fac2 : ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul h2b_ne0 hS_ne0, Finsupp.add_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hb_ne0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hb_fac2,
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.factorization_prod_apply _ _
        (fun p hp => (hSprime p hp).1.ne_zero)]
    have hsum0 : ∑ p ∈ S, p.factorization 2 = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hp_prime, hp_ndvd⟩ := hSprime p hp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h2_dvd_p
      rcases (Nat.dvd_prime hp_prime).mp h2_dvd_p with h1 | h2
      · omega
      · subst h2
        exact hp_ndvd h2_dvd_b
    rw [hsum0]
    omega
  have hle_sum : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp_prime, hp_ndvd⟩ := hSprime p hp
        have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ h2_dvd_b)
        have hpmod : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp_ne2
        have h2_dvd_1p : 2 ∣ 1 + p := by omega
        exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by positivity)).mp h2_dvd_1p
  have hv2_eq : (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
    rw [← hlhs_fac2, heq, hrhs_fac2]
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

theorem prime_supply_trichotomy_multi {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha5 : 5 ≤ a)
    (hSprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    ∀ p ∈ S, p ∈ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).primeFactors ∨
      p ∣ 2 ^ a + 1 ∨
      (∃ r ∈ S, p < r ∧ p ∣ r + 1) := by
  intro p hp
  obtain ⟨hpp, hp_ndvd⟩ := hSprime p hp
  have h2_dvd_b : 2 ∣ 2 ^ a * c := by
    refine dvd_mul_of_dvd_left ?_ c
    rw [show a = (a - 1) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ h2_dvd_b)
  have hu := u_eq_mul_sigmaStar hc_odd ha5
  dsimp only at hu
  rw [hu] at heq
  have hp_dvd_prodS : p ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem _ hp
  have hp_dvd_rhs : p ∣ (2 * (2 ^ a * c)) * ∏ r ∈ S, r := dvd_mul_of_dvd_right hp_dvd_prodS _
  rw [← heq] at hp_dvd_rhs
  have hsig_ne0 : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  rcases hpp.dvd_mul.mp hp_dvd_rhs with hleft | hSprod
  · rcases hpp.dvd_mul.mp hleft with hF | hC
    · exact Or.inr (Or.inl (by rwa [add_comm] at hF))
    · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hpp, hC, hsig_ne0⟩)
  · obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hSprod
    obtain ⟨hrp, hr_ndvd⟩ := hSprime r hr
    have hr_ne2 : r ≠ 2 := fun h => hr_ndvd (h ▸ h2_dvd_b)
    have hrmod : r % 2 = 1 := hrp.eq_two_or_odd.resolve_left hr_ne2
    have h2_dvd_r1 : 2 ∣ r + 1 := by omega
    have hcop : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hp_ne2 ((Nat.dvd_prime hpp).mp h |>.resolve_left (by decide)).symm
    have h2p_dvd : 2 * p ∣ r + 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd_r1 (by rwa [add_comm] at hpr)
    have h2p_le : 2 * p ≤ r + 1 := Nat.le_of_dvd (by omega) h2p_dvd
    have hp3 : 3 ≤ p := by
      have hpmod : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp_ne2
      have := hpp.two_le
      omega
    exact Or.inr (Or.inr ⟨r, hr, by omega, by rwa [add_comm] at hpr⟩)

theorem fac2_add_one_eq_one_of_mod_four_eq_one {p : ℕ} (hp4 : p % 4 = 1) :
    (1 + p).factorization 2 = 1 := by
  have hne0 : 1 + p ≠ 0 := by omega
  have h2 : 2 ∣ 1 + p := by omega
  have h4 : ¬ 2 ^ 2 ∣ 1 + p := by omega
  have hge : 1 ≤ (1 + p).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hne0).mp h2
  have hlt : (1 + p).factorization 2 < 2 :=
    Nat.lt_of_not_le fun hle =>
      h4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0).mpr hle)
  omega

theorem fac2_add_one_le_of_dvd_sigmaStar {c p : ℕ}
    (hp : p ∈ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).primeFactors) :
    (1 + p).factorization 2 ≤ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) + 1 := by
  have hsig_pos : 0 < ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    Finset.prod_pos fun _ _ => by positivity
  have hple : p ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    Nat.le_of_dvd hsig_pos (Nat.dvd_of_mem_primeFactors hp)
  have hpow_le : 2 ^ (1 + p).factorization 2 ≤ 1 + p :=
    Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd (1 + p) 2)
  have hlt : (1 + p).factorization 2 < 2 ^ (1 + p).factorization 2 := Nat.lt_two_pow_self
  omega

theorem even_a_fermat_mod_four_eq_one {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha1 : 1 ≤ a)
    (ha_even : Even a) (hd : p ∣ 2 ^ a + 1) : p % 4 = 1 := by
  have ha0 : a ≠ 0 := by omega
  have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_even
  have ha_fac : 1 ≤ a.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two ha0).mp h2a
  have h2k : 2 ^ (a.factorization 2 + 1) ∣ p - 1 := orderOf_two_mod_odd_prime_dvd hp hp2 hd ha1
  have h4 : 2 ^ 2 ∣ 2 ^ (a.factorization 2 + 1) := Nat.pow_dvd_pow 2 (by omega)
  have h4p : 4 ∣ p - 1 := by simpa using h4.trans h2k
  have hpmod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have := hp.two_le
  omega

/-- Odd-exponent Fermat-root `p ≡ 3 (mod 4)` 2-adic valuation bound for multi-prime cores. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V1 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 → p ∣ 2 ^ a + 1 → (1 + p).factorization 2 ≤ V1

/-- Cunningham-chain `p ≡ 3 (mod 4)` 2-adic valuation bound for multi-prime cores. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 → (∃ r ∈ S, p < r ∧ p ∣ r + 1) → (1 + p).factorization 2 ≤ V2

/-- Combines the mod-4 congruence, even-exponent Fermat elimination, and core bound into parent H2. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3.H2 := by
  intro h1 h2 c hc_odd hc_pow hc_card
  have hc225 : 225 ≤ c := c_ge_225 hc_odd hc_pow hc_card
  obtain ⟨V1, hV1⟩ := h1 c hc_odd hc_pow hc_card hc225
  obtain ⟨V2, hV2⟩ := h2 c hc_odd hc_pow hc_card hc225
  set sig := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨max (sig + 1) (max V1 V2), fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSsub hSprime heq p hp
  have h2_dvd_b : 2 ∣ 2 ^ a * c := by
    refine dvd_mul_of_dvd_left ?_ c
    rw [show a = (a - 1) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  obtain ⟨hpp, hp_ndvd⟩ := hSprime p hp
  have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ h2_dvd_b)
  have hpmod : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp_ne2
  have hbal : S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 :=
    two_adic_balance_multi hc_odd ha5 hSprime heq
  by_cases hp4 : p % 4 = 1
  · rw [fac2_add_one_eq_one_of_mod_four_eq_one hp4]
    exact le_trans (by omega : 1 ≤ sig + 1) (le_max_left _ _)
  · have hp43 : p % 4 = 3 := by omega
    rcases prime_supply_trichotomy_multi hc_odd ha5 hSprime heq p hp with hC | hF | hR
    · exact (fac2_add_one_le_of_dvd_sigmaStar hC).trans (le_max_left _ _)
    · rcases Nat.even_or_odd a with ha_even | ha_odd
      · have hcon := even_a_fermat_mod_four_eq_one hpp hp_ne2 (by omega) ha_even hF
        omega
      · exact (hV1 a S ha5 ha_odd hS4 hSsub hSprime heq hbal p hp hp43 hF).trans
          ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hV2 a S ha5 hS4 hSsub hSprime heq hbal p hp hp43 hR).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1
