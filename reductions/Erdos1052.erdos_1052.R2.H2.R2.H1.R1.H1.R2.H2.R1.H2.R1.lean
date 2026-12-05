import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1

/-!
# Saturation at 5 and 3 in singly-even seed pairs

When 5 is outside the fixed core, the seed forces 5 into the simple support.
The unique factor of 5 on the right is then used by the seed, so no simple
shift is divisible by 5. If 3 is also outside the fixed core, the factor 3
from 5 + 1 uses its entire budget. This excludes 3 from the seed and fixed
core divisor-sum product and from every other simple shift.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → 5 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      p % 4 = 1 → r % 4 = 1 → p % 5 ≠ 4 → r % 5 ≠ 4 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      min p r ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → ¬ 5 ∣ c → 3 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      p % 4 = 1 → r % 4 = 1 → p % 5 ≠ 4 → r % 5 ≠ 4 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      5 ∈ S → (2 ^ a + 1).factorization 5 = 1 →
      (∀ q ∈ S, q % 5 ≠ 4) → 5 < p → 5 < r →
      min p r ≤ B

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → ¬ 5 ∣ c → ¬ 3 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      p % 4 = 1 → r % 4 = 1 → p % 5 ≠ 4 → r % 5 ≠ 4 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      5 ∈ S → (2 ^ a + 1).factorization 5 = 1 →
      (∀ q ∈ S, q % 5 ≠ 4) → 5 < p → 5 < r →
      3 ∈ S → ¬ 3 ∣ u → (∀ q ∈ S, q ≠ 5 → q % 3 ≠ 2) →
      min p r ≤ B

lemma support_valuation {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime) (l : ℕ) :
    (∏ q ∈ S, q).factorization l = if l ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S l _

lemma valuation_budget {a c u l : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hu : u ≠ 0) (hl : l.Prime) (hl2 : l ≠ 2) (hlc : ¬ l ∣ c)
    (hp : ∀ q ∈ S, q.Prime)
    (hbal : u * (∏ q ∈ S, (1 + q)) = 2 * (2^a * c) * ∏ q ∈ S, q) :
    u.factorization l + ∑ q ∈ S, (1 + q).factorization l = if l ∈ S then 1 else 0 := by
  have htwo : ¬ l ∣ 2^(a + 1) := fun hd =>
    hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow hd))
  have hshift : (∏ q ∈ S, (1 + q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  have hprod : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hp q hq).ne_zero
  rw [show 2 * (2^a * c) * (∏ q ∈ S, q) = 2^(a + 1) * (c * ∏ q ∈ S, q) by
    rw [pow_succ]; ac_rfl] at hbal
  calc
    _ = (u * (∏ q ∈ S, (1 + q))).factorization l := by
      rw [Nat.factorization_mul hu hshift, Finsupp.add_apply,
        Nat.factorization_prod (fun q (_ : q ∈ S) => (by omega : 1 + q ≠ 0)),
        Finsupp.finsetSum_apply]
    _ = (2^(a + 1) * (c * ∏ q ∈ S, q)).factorization l := by rw [hbal]
    _ = _ := by
      rw [Nat.factorization_mul (Nat.two_pow_pos (a + 1)).ne' (mul_ne_zero hc hprod),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd htwo, zero_add,
        Nat.factorization_mul hc hprod, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hlc, zero_add, support_valuation hp]

lemma seed_dvd {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    2^a + 1 ∣ ∏ q ∈ (2^a * c).primeFactors, (1 + q^(2^a*c).factorization q) := by
  have hb : 2^a * c ≠ 0 := mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨z, hz⟩ := hc; omega
  have hmem : 2 ∈ (2^a * c).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _, hb⟩
  have hval : (2^a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.add_zero]
  simpa only [hval, Nat.add_comm 1 (2^a)] using Finset.dvd_prod_of_mem
    (fun q : ℕ => 1 + q^(2^a*c).factorization q) hmem

lemma five_forced {a c u : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hu : u ≠ 0) (h5c : ¬ 5 ∣ c) (ha : a % 4 = 2)
    (hd : 2^a + 1 ∣ u) (hp : ∀ q ∈ S, q.Prime)
    (hbal : u * (∏ q ∈ S, (1 + q)) = 2 * (2^a * c) * ∏ q ∈ S, q) :
    5 ∈ S ∧ (2^a + 1).factorization 5 = 1 ∧ (∀ q ∈ S, q % 5 ≠ 4) := by
  have h5 : 5 ∣ 2^a + 1 := by
    have he : a = 2 * (2 * (a / 4) + 1) := by omega
    rw [he, pow_mul]
    have ho : Odd (2 * (a / 4) + 1) := ⟨a / 4, rfl⟩
    simpa [show (2 : ℕ)^2 = 4 by decide] using ho.nat_add_dvd_pow_add_pow 4 1
  have hs : 0 < (2^a + 1).factorization 5 :=
    Nat.prime_five.factorization_pos_of_dvd (by positivity) h5
  have hle := (Nat.factorization_le_iff_dvd (by positivity : 2^a + 1 ≠ 0) hu).mpr hd 5
  have hbudget := valuation_budget hc hu Nat.prime_five (by decide) h5c hp hbal
  have hm : 5 ∈ S := by
    by_contra hn
    rw [if_neg hn] at hbudget
    omega
  rw [if_pos hm] at hbudget
  refine ⟨hm, by omega, ?_⟩
  intro q hq hres
  have hqv := Nat.prime_five.factorization_pos_of_dvd (by omega : 1 + q ≠ 0)
    (show 5 ∣ 1 + q by omega)
  have hsum : (1 + q).factorization 5 ≤ ∑ p ∈ S, (1 + p).factorization 5 :=
    Finset.single_le_sum (f := fun p => (1 + p).factorization 5) (fun _ _ => Nat.zero_le _) hq
  omega

lemma three_forced {a c u : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hu : u ≠ 0) (h3c : ¬ 3 ∣ c) (h5 : 5 ∈ S)
    (hp : ∀ q ∈ S, q.Prime)
    (hbal : u * (∏ q ∈ S, (1 + q)) = 2 * (2^a * c) * ∏ q ∈ S, q) :
    3 ∈ S ∧ ¬ 3 ∣ u ∧ (∀ q ∈ S, q ≠ 5 → q % 3 ≠ 2) := by
  have hbudget := valuation_budget hc hu Nat.prime_three (by decide) h3c hp hbal
  rw [← Finset.add_sum_erase S (fun q : ℕ => (1 + q).factorization 3) h5] at hbudget
  have h6 : (1 + (5 : ℕ)).factorization 3 = 1 := by
    have hlo := Nat.prime_three.factorization_pos_of_dvd
      (by decide : 1 + (5 : ℕ) ≠ 0) (by decide : 3 ∣ 1 + (5 : ℕ))
    have hhi : ¬ 2 ≤ (1 + (5 : ℕ)).factorization 3 := fun h =>
      (by decide : ¬ 3 ^ 2 ∣ 1 + (5 : ℕ))
        ((Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mpr h)
    omega
  rw [h6] at hbudget
  have h3 : 3 ∈ S := by
    by_contra hn
    rw [if_neg hn] at hbudget
    omega
  rw [if_pos h3] at hbudget
  refine ⟨h3, ?_, ?_⟩
  · intro hd
    have h := Nat.prime_three.factorization_pos_of_dvd hu hd
    omega
  · intro q hq hq5 hres
    have hqv := Nat.prime_three.factorization_pos_of_dvd (by omega : 1 + q ≠ 0)
      (show 3 ∣ 1 + q by omega)
    have hsum : (1 + q).factorization 3 ≤ ∑ p ∈ S.erase 5, (1 + p).factorization 3 :=
      Finset.single_le_sum (f := fun p => (1 + p).factorization 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hq5, hq⟩)
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 c hc hpow
  by_cases h5c : 5 ∣ c
  · exact h1 c hc hpow h5c
  have constraints {a : ℕ} {S : Finset ℕ} (ha : 5 ≤ a) (ha4 : a % 4 = 2)
      (hp : ∀ q ∈ S, q.Prime) :
      let b := 2^a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      u * (∏ q ∈ S, (1 + q)) = 2*b * (∏ q ∈ S, q) →
      5 ∈ S ∧ (2^a + 1).factorization 5 = 1 ∧ (∀ q ∈ S, q % 5 ≠ 4) ∧ u ≠ 0 := by
    intro b u hbal
    have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by omega
    obtain ⟨hm, hv, hr⟩ := five_forced hc.pos.ne' hu h5c ha4 (seed_dvd (by omega) hc) hp hbal
    exact ⟨hm, hv, hr, hu⟩
  by_cases h3c : 3 ∣ c
  · obtain ⟨B, hB⟩ := h2 c hc hpow h5c h3c
    refine ⟨max 5 B, ?_⟩
    intro a S b u ha ha4 hcard hsub hS hbal p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
      hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp4 hr4 hp5 hr5 hp_half hr_half hres
    by_cases hmin : min p r ≤ 5
    · exact hmin.trans (le_max_left _ _)
    obtain ⟨hm, hv, hshift, _⟩ := constraints ha ha4 (fun q hq => (hS q hq).1) hbal
    exact (hB a S ha ha4 hcard hsub hS hbal p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
      hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp4 hr4 hp5 hr5 hp_half hr_half hres
      hm hv hshift (by omega) (by omega)).trans (le_max_right _ _)
  · obtain ⟨B, hB⟩ := h3 c hc hpow h5c h3c
    refine ⟨max 5 B, ?_⟩
    intro a S b u ha ha4 hcard hsub hS hbal p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
      hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp4 hr4 hp5 hr5 hp_half hr_half hres
    by_cases hmin : min p r ≤ 5
    · exact hmin.trans (le_max_left _ _)
    obtain ⟨hm, hv, hshift, hu⟩ := constraints ha ha4 (fun q hq => (hS q hq).1) hbal
    obtain ⟨hm3, hu3, hshift3⟩ := three_forced hc.pos.ne' hu h3c hm (fun q hq => (hS q hq).1) hbal
    exact (hB a S ha ha4 hcard hsub hS hbal p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
      hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp4 hr4 hp5 hr5 hp_half hr_half hres
      hm hv hshift (by omega) (by omega) hm3 hu3 hshift3).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1_H2_R1
