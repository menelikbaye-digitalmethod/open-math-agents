import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1
import Mathlib

/-!
Cunningham-successor supply decomposition for multi-prime odd powerful cores.

Given a prime p in S with p mod 4 = 3 and a successor r in S with p < r and p dividing r + 1,
the prime r itself must be supplied by one of three sources in the unitary perfect equation:
1. the core factor sigmaStar(c), which immediately bounds p < r <= sigmaStar(c) and closes the case;
2. the Fermat factor 2^a + 1, split by parity of a (with even a forcing r mod 4 = 1 and
   2^(v2(a) + 1) dividing r - 1 via the order of 2 mod r);
3. a further successor t in S forming a length-3 Cunningham chain p < r < t with 2p dividing r + 1
   and 2r dividing t + 1.

Each surviving branch also receives the exact 2-adic valuation sum identity over S and c.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2

theorem two_adic_exact_multi {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha5 : 5 ≤ a)
    (hSprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) = a + 1 := by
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
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.u_eq_mul_sigmaStar hc_odd ha5
  dsimp only at hu
  rw [hu] at heq
  have h12a_ne0 : 1 + 2 ^ a ≠ 0 := by positivity
  have hsig_ne0 : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hS1_ne0 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hS_ne0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hSprime p hp).1.ne_zero)
  have h2b_ne0 : 2 * (2 ^ a * c) ≠ 0 := mul_ne_zero (by decide) hb_ne0
  have h12a_fac2 : (1 + 2 ^ a).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have h2_dvd_2a : 2 ∣ 2 ^ a := by
      rw [show a = (a - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    have h2_dvd_1 : 2 ∣ 1 := (Nat.dvd_add_left h2_dvd_2a).mp hdvd
    omega
  have hlhs : ((1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      ∏ p ∈ S, (1 + p)).factorization 2 =
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul (mul_ne_zero h12a_ne0 hsig_ne0) hS1_ne0, Finsupp.add_apply,
      Nat.factorization_mul h12a_ne0 hsig_ne0, Finsupp.add_apply, h12a_fac2, zero_add,
      Nat.factorization_prod (fun _ _ => by positivity),
      Nat.factorization_prod (fun _ _ => by positivity),
      Finsupp.finset_sum_apply, Finsupp.finset_sum_apply]
  have hS_fac2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hSprime p hp).1.ne_zero), Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨hpp, hp_ndvd⟩ := hSprime p hp
    have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ h2_dvd_b)
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2p
    rcases (Nat.dvd_prime hpp).mp h2p with h1 | h2
    · omega
    · exact hp_ne2 h2.symm
  have hrhs : (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul h2b_ne0 hS_ne0, Finsupp.add_apply, hS_fac2, add_zero,
      Nat.factorization_mul (by decide) hb_ne0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hb_fac2]
    omega
  have hEqFac := congrArg (fun n : ℕ => n.factorization 2) heq
  rw [hlhs, hrhs] at hEqFac
  exact hEqFac

theorem fac2_ge_two_of_mod_four_eq_three {p : ℕ} (hp4 : p % 4 = 3) :
    2 ≤ (1 + p).factorization 2 := by
  have h4 : 2 ^ 2 ∣ 1 + p := by
    show 4 ∣ 1 + p
    omega
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h4

theorem two_mul_dvd_succ_of_odd_primes {p r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2) (hd : p ∣ r + 1) :
    2 * p ∣ r + 1 := by
  have hrmod : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
  have h2r : 2 ∣ r + 1 := by omega
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2p
    rcases (Nat.dvd_prime hp).mp h2p with h1 | h2
    · omega
    · exact hp2 h2.symm
  exact hcop.mul_dvd_of_dvd_of_dvd h2r hd

theorem fac2_le_sigmaStar_of_lt_dvd {c p r : ℕ} (hpr : p < r)
    (hr : r ∈ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).primeFactors) :
    (1 + p).factorization 2 ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hsig_pos : 0 < ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    Finset.prod_pos fun _ _ => by positivity
  have hrle : r ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    Nat.le_of_dvd hsig_pos (Nat.dvd_of_mem_primeFactors hr)
  have hpow_le : 2 ^ (1 + p).factorization 2 ≤ 1 + p :=
    Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd (1 + p) 2)
  have hlt : (1 + p).factorization 2 < 2 ^ (1 + p).factorization 2 := Nat.lt_two_pow_self
  omega

/-- Even-exponent Fermat-anchored Cunningham successor branch: r divides 2^a + 1 with even a,
forcing r mod 4 = 1 and 2^(v2(a) + 1) dividing r - 1 alongside 2p dividing r + 1. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V1 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ q ∈ S, (1 + q).factorization 2) = a + 1 →
      ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1 ∧
          r % 4 = 1 ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1) →
        (1 + p).factorization 2 ≤ V1

/-- Odd-exponent Fermat-anchored Cunningham successor branch: r divides 2^a + 1 with odd a
and 2p dividing r + 1. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ q ∈ S, (1 + q).factorization 2) = a + 1 →
      ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1) →
        (1 + p).factorization 2 ≤ V2

/-- Length-3 Cunningham chain branch inside S: p < r < t in S with 2p dividing r + 1
and 2r dividing t + 1. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V3 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ q ∈ S, (1 + q).factorization 2) = a + 1 →
      ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2 →
        (∃ r ∈ S, ∃ t ∈ S, p < r ∧ r < t ∧ 2 * p ∣ r + 1 ∧ 2 * r ∣ t + 1) →
        (1 + p).factorization 2 ≤ V3

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.H2 := by
  intro h1 h2 h3 c hc_odd hc_pow hc_card hc225
  obtain ⟨V1, hV1⟩ := h1 c hc_odd hc_pow hc_card hc225
  obtain ⟨V2, hV2⟩ := h2 c hc_odd hc_pow hc_card hc225
  obtain ⟨V3, hV3⟩ := h3 c hc_odd hc_pow hc_card hc225
  set sig := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨max sig (max V1 (max V2 V3)), fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSsub hSprime heq _hbal p hp hp43 ⟨r, hrS, hpr_lt, hpr_dvd⟩
  have h2_dvd_b : 2 ∣ 2 ^ a * c := by
    refine dvd_mul_of_dvd_left ?_ c
    rw [show a = (a - 1) + 1 by omega, pow_succ']
    exact dvd_mul_right 2 _
  obtain ⟨hpp, hp_ndvd⟩ := hSprime p hp
  obtain ⟨hrp, hr_ndvd⟩ := hSprime r hrS
  have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ h2_dvd_b)
  have hr_ne2 : r ≠ 2 := fun h => hr_ndvd (h ▸ h2_dvd_b)
  have h2p_dvd : 2 * p ∣ r + 1 := two_mul_dvd_succ_of_odd_primes hpp hp_ne2 hrp hr_ne2 hpr_dvd
  have hexact : (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ q ∈ S, (1 + q).factorization 2) = a + 1 :=
    two_adic_exact_multi hc_odd ha5 hSprime heq
  have hp_fac2 : 2 ≤ (1 + p).factorization 2 := fac2_ge_two_of_mod_four_eq_three hp43
  rcases OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.prime_supply_trichotomy_multi
      hc_odd ha5 hSprime heq r hrS with hCore | hFermat | ⟨t, htS, hrt_lt, hrt_dvd⟩
  · exact (fac2_le_sigmaStar_of_lt_dvd hpr_lt hCore).trans (le_max_left _ _)
  · rcases Nat.even_or_odd a with ha_even | ha_odd
    · have hr4 : r % 4 = 1 :=
        OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.even_a_fermat_mod_four_eq_one
          hrp hr_ne2 (by omega) ha_even hFermat
      have hr_ord : 2 ^ (a.factorization 2 + 1) ∣ r - 1 :=
        OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.orderOf_two_mod_odd_prime_dvd
          hrp hr_ne2 hFermat (by omega)
      exact (hV1 a S ha5 ha_even hS4 hSsub hSprime heq hexact p hp hp43 hp_fac2
        ⟨r, hrS, hpr_lt, h2p_dvd, hFermat, hr4, hr_ord⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hV2 a S ha5 ha_odd hS4 hSsub hSprime heq hexact p hp hp43 hp_fac2
        ⟨r, hrS, hpr_lt, h2p_dvd, hFermat⟩).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · obtain ⟨htp, ht_ndvd⟩ := hSprime t htS
    have ht_ne2 : t ≠ 2 := fun h => ht_ndvd (h ▸ h2_dvd_b)
    have h2r_dvd : 2 * r ∣ t + 1 := two_mul_dvd_succ_of_odd_primes hrp hr_ne2 htp ht_ne2 hrt_dvd
    exact (hV3 a S ha5 hS4 hSsub hSprime heq hexact p hp hp43 hp_fac2
      ⟨r, hrS, t, htS, hpr_lt, hrt_lt, h2p_dvd, h2r_dvd⟩).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2
