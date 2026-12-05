import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Mersenne Exclusion and Cunningham-Seed Dichotomy for Primitive Fermat-Root Primes

Unconditionally proves that a primitive prime divisor `p` of `2 ^ a + 1` (with `2 <= a` and
`orderOf (2 : ZMod p) = 2a`) can never be a Mersenne prime (`ordCompl[2] (p + 1) != 1`), because
`p + 1 = 2 ^ m` forces `2a | m`, yielding the nontrivial factorization
`p = (2 ^ k - 1)(2 ^ k + 1)`. Consequently, every primitive Fermat-root prime `p` in `S` splits
into:
1. `H1`: core-coupled primitive Fermat-root primes where `p + 1` is not coprime to `c` (provably
   bounded by the prime-power exponent of `c`).
2. `H2`: Cunningham-seeded primitive Fermat-root primes where `Nat.Coprime (p + 1) c` and some
   smaller prime `t` in `S` satisfies `2t <= p + 1` and `t | p + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-- A prime `p` with `orderOf (2 : ZMod p) = 2a` (`2 <= a`) cannot satisfy `ordCompl[2] (p + 1) = 1`. -/
theorem primitive_not_mersenne {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hord : orderOf (2 : ZMod p) = 2 * a) : ordCompl[2] (p + 1) ≠ 1 := by
  intro hoc1
  have hfac : 2 ^ (p + 1).factorization 2 * ordCompl[2] (p + 1) = p + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  rw [hoc1, mul_one] at hfac
  set m := (p + 1).factorization 2
  have hpow_m : (2 : ZMod p) ^ m = 1 := by
    have hcast : ((2 ^ m : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := congrArg Nat.cast hfac
    push_cast at hcast
    simpa [ZMod.natCast_self] using hcast
  have hdvd_m : orderOf (2 : ZMod p) ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hpow_m
  rw [hord] at hdvd_m
  obtain ⟨r, hr⟩ := hdvd_m
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hfac
    have := hp.two_le
    omega
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hr
    omega
  set k := a * r
  have hk_ge2 : 2 ≤ k := by
    calc (2 : ℕ) ≤ a := ha
      _ = a * 1 := (mul_one a).symm
      _ ≤ a * r := Nat.mul_le_mul_left a hr_pos
  have hm_eq : m = 2 * k := by rw [hr]; ring
  have hp_eq : p = (2 ^ k - 1) * (2 ^ k + 1) := by
    have hpow2k : 2 ^ m = (2 ^ k) ^ 2 := by rw [hm_eq, mul_comm, pow_mul]
    have hge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    zify [hge1] at hfac ⊢
    have hpow2k_z : ((2 ^ m : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) ^ 2 := by exact_mod_cast hpow2k
    linarith
  have hf1_gt1 : 1 < 2 ^ k - 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge2
    norm_num at h4
    omega
  have hf2_gt1 : 1 < 2 ^ k + 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge2
    norm_num at h4
    omega
  have hd1 : 2 ^ k - 1 ∣ p := ⟨2 ^ k + 1, hp_eq⟩
  rcases (Nat.dvd_prime hp).mp hd1 with h1 | h2
  · omega
  · nlinarith

/-- Every primitive Fermat-root prime `p` in `S` is either core-coupled (`¬ Nat.Coprime (p + 1) c`)
or Cunningham-seeded by a smaller prime `t` in `S` with `2t <= p + 1` and `t | p + 1`. -/
theorem primitive_fermat_dichotomy {a c : ℕ} {S : Finset ℕ} (ha : 2 ≤ a)
    (hSsub : S ⊆ Finset.Icc 3 (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)))
    (hSprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    {p : ℕ} (hpS : p ∈ S) (hord : orderOf (2 : ZMod p) = 2 * a) :
    ¬ Nat.Coprime (p + 1) c ∨
      (Nat.Coprime (p + 1) c ∧ ∃ t ∈ S, 2 * t ≤ p + 1 ∧ t ∣ p + 1) := by
  by_cases hcop : Nat.Coprime (p + 1) c
  · right
    refine ⟨hcop, ?_⟩
    have hpp : p.Prime := (hSprime p hpS).1
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hSsub hpS)).1
    have hp2 : p ≠ 2 := by omega
    have hpmod : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
    have h2_dvd : 2 ∣ p + 1 := by omega
    have hoc1 : ordCompl[2] (p + 1) ≠ 1 := primitive_not_mersenne hpp ha hord
    have hfac : 2 ^ (p + 1).factorization 2 * ordCompl[2] (p + 1) = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    set t := (ordCompl[2] (p + 1)).minFac
    have ht_prime : t.Prime := Nat.minFac_prime hoc1
    have ht_dvd_oc : t ∣ ordCompl[2] (p + 1) := Nat.minFac_dvd (ordCompl[2] (p + 1))
    have ht_dvd_p1 : t ∣ p + 1 := ht_dvd_oc.trans ⟨2 ^ (p + 1).factorization 2, by
      rw [mul_comm, hfac]⟩
    have hndvd2 : ¬ 2 ∣ ordCompl[2] (p + 1) :=
      Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p)
    have ht_ne2 : t ≠ 2 := by
      intro h
      rw [h] at ht_dvd_oc
      exact hndvd2 ht_dvd_oc
    have hcop_2t : Nat.Coprime 2 t :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        ht_ne2 (((Nat.dvd_prime ht_prime).mp h).resolve_left (by norm_num)).symm
    have h2t_dvd : 2 * t ∣ p + 1 := hcop_2t.mul_dvd_of_dvd_of_dvd h2_dvd ht_dvd_p1
    have h2t_le : 2 * t ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h2t_dvd
    have ht_dvd_prod1 : t ∣ ∏ x ∈ S, (1 + x) := by
      have h1p : t ∣ 1 + p := by simpa [add_comm] using ht_dvd_p1
      exact h1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hpS)
    have ht_dvd_rhs : t ∣ (2 * (2 ^ a * c)) * ∏ x ∈ S, x := by
      rw [← heq]
      exact dvd_mul_of_dvd_right ht_dvd_prod1 _
    have ht_ndvd_c : ¬ t ∣ c := by
      intro htc
      have hd : t ∣ Nat.gcd (p + 1) c := Nat.dvd_gcd ht_dvd_p1 htc
      rw [hcop.gcd_eq_one] at hd
      exact ht_prime.ne_one (Nat.dvd_one.mp hd)
    have ht_ndvd_2a : ¬ t ∣ 2 ^ a := by
      intro h
      rcases (Nat.dvd_prime Nat.prime_two).mp (ht_prime.dvd_of_dvd_pow h) with h1 | h2
      · exact ht_prime.ne_one h1
      · exact ht_ne2 h2
    have ht_ndvd_2 : ¬ t ∣ 2 := by
      intro h
      rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
      · exact ht_prime.ne_one h1
      · exact ht_ne2 h2
    have ht_dvd_prodS : t ∣ ∏ x ∈ S, x := by
      rcases ht_prime.dvd_mul.mp ht_dvd_rhs with hleft | hright
      · rcases ht_prime.dvd_mul.mp hleft with h2 | h2ac
        · exact absurd h2 ht_ndvd_2
        · rcases ht_prime.dvd_mul.mp h2ac with h2a | hc
          · exact absurd h2a ht_ndvd_2a
          · exact absurd hc ht_ndvd_c
      · exact hright
    obtain ⟨x, hxS, htx⟩ := (ht_prime.prime.dvd_finsetProd_iff id).mp ht_dvd_prodS
    have hxp : x.Prime := (hSprime x hxS).1
    have htx_eq : t = x := ((Nat.dvd_prime hxp).mp htx).resolve_left ht_prime.ne_one
    exact ⟨t, htx_eq ▸ hxS, h2t_le, ht_dvd_p1⟩
  · exact Or.inl hcop

/-- Core-coupled primitive Fermat-root primes (`H1`): `p + 1` is not coprime to `c`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ M1 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
        2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p ∧ ¬ Nat.Coprime (p + 1) c)).card ≤ M1

/-- Cunningham-seeded primitive Fermat-root primes (`H2`): `p + 1` is coprime to `c` and divisible by some `t` in `S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
        2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p ∧ Nat.Coprime (p + 1) c ∧
        ∃ t ∈ S, 2 * t ≤ p + 1 ∧ t ∣ p + 1)).card ≤ M2

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 c hc_odd hc_pow hc_card hc9 hc25
  obtain ⟨M1, hM1⟩ := h1 c hc_odd hc_pow hc_card hc9 hc25
  obtain ⟨M2, hM2⟩ := h2 c hc_odd hc_pow hc_card hc9 hc25
  refine ⟨M1 + M2, fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSsub hSprime heq hbal
  set D := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
    2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
  set D1 := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
    2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p ∧ ¬ Nat.Coprime (p + 1) c)
  set D2 := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
    2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p ∧ Nat.Coprime (p + 1) c ∧
    ∃ t ∈ S, 2 * t ≤ p + 1 ∧ t ∣ p + 1)
  have hsub : D ⊆ D1 ∪ D2 := by
    intro p hp
    obtain ⟨hpS, hd, hord, h2a, h2ap⟩ := Finset.mem_filter.mp hp
    rcases primitive_fermat_dichotomy (by omega) hSsub hSprime heq hpS hord with hnc | ⟨hcop, hex⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hd, hord, h2a, h2ap, hnc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, hd, hord, h2a, h2ap, hcop, hex⟩)
  calc D.card
      ≤ (D1 ∪ D2).card := Finset.card_le_card hsub
    _ ≤ D1.card + D2.card := Finset.card_union_le D1 D2
    _ ≤ M1 + M2 :=
        add_le_add (hM1 a S ha5 hS4 hSsub hSprime heq hbal)
          (hM2 a S ha5 hS4 hSsub hSprime heq hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
