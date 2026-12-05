import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2

/-!
Cyclotomic order dichotomy for large distinct prime pairs dividing 2^a + 1.
Splits Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1 into co-primitive pairs (order 2a)
versus pairs with at least one imprimitive factor dividing 2^d + 1 for proper d | a.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R4 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1
-- Credit: @tsik2011-dev

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4

-- Both large seed prime factors p, r > c belong to the squarefree support S and are distinct.
private theorem pair_mem_and_ne {c a p r : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 5 ≤ a)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q)
    (hp : p.Prime) (hr : r.Prime) (hdiv : p * r ∣ 2 ^ a + 1)
    (hpc : c < p) (hrc : c < r) :
    p ∈ S ∧ r ∈ S ∧ p ≠ r := by
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S hbal
  have hdiv' : p * r ∣ c * ∏ q ∈ S, q := hdiv.trans ((dvd_mul_right _ _).trans hseed)
  have mem : ∀ {q : ℕ}, q.Prime → q ∣ ∏ t ∈ S, t → q ∈ S := by
    intro q hq hd
    obtain ⟨t, ht, hqt⟩ := (hq.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hq (hS t ht).1).mp hqt) ▸ ht
  have hpcop : p.Coprime c := hp.coprime_iff_not_dvd.mpr fun hd =>
    hpc.not_ge (Nat.le_of_dvd hc.pos hd)
  have hrcop : r.Coprime c := hr.coprime_iff_not_dvd.mpr fun hd =>
    hrc.not_ge (Nat.le_of_dvd hc.pos hd)
  have hpS := mem hp (hpcop.dvd_of_dvd_mul_left ((dvd_mul_right p r).trans hdiv'))
  have hrS := mem hr (hrcop.dvd_of_dvd_mul_left ((dvd_mul_left r p).trans hdiv'))
  have hne : p ≠ r := by
    intro hpeq
    subst hpeq
    have hd2 : p ^ 2 ∣ c * ∏ q ∈ S, q := by simpa only [pow_two] using hdiv'
    have hsq : Squarefree (∏ q ∈ S, q) :=
      Finset.squarefree_prod_of_pairwise_isCoprime
        (fun q hq t ht hqt => Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (hS q hq).1 (hS t ht).1).mpr hqt))
        (fun q hq => (hS q hq).1.squarefree)
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp)
      (by simpa only [pow_two] using (hpcop.pow_left 2).dvd_of_dvd_mul_left hd2)
  exact ⟨hpS, hrS, hne⟩

-- Any odd prime dividing 2^a + 1 is either primitive (order 2a modulo q) or imprimitive (divides 2^d + 1 for a proper divisor d of a with a/d odd).
private theorem seed_prime_order_dichotomy {a q : ℕ} (ha : 1 ≤ a)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdiv : q ∣ 2 ^ a + 1) :
    (2 * a ∣ q - 1 ∧ ∀ d, d ∣ a → d < a → Odd (a / d) → ¬ q ∣ 2 ^ d + 1) ∨
      (∃ d, d ∣ a ∧ 0 < d ∧ d < a ∧ Odd (a / d) ∧ q ∣ 2 ^ d + 1 ∧ 2 * d ∣ q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hz : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have h1neg : (1 : ZMod q) ≠ -1 := by
    intro h
    have h2eq : (2 : ZMod q) = 1 + 1 := by ring
    have hz : ((2 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_ofNat, h2eq]
      exact add_eq_zero_iff_eq_neg.mpr h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have ha_neg : (2 : ZMod q) ^ a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hdiv
    push_cast at hz
    linear_combination hz
  have h2a_one : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, ha_neg]
    norm_num
  let g := orderOf (2 : ZMod q)
  have hg_dvd : g ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr h2a_one
  have hg_ndvd : ¬ g ∣ a := by
    intro h
    have h1 := orderOf_dvd_iff_pow_eq_one.mp h
    exact h1neg (h1.symm.trans ha_neg)
  have hg_even : 2 ∣ g := by
    by_contra h2
    have hodd : Odd g := Nat.not_even_iff_odd.mp (fun he => h2 (even_iff_two_dvd.mp he))
    exact hg_ndvd ((Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hg_dvd)
  obtain ⟨d, hd_eq⟩ := hg_even
  have hd_dvd : d ∣ a := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hd_eq ▸ hg_dvd)
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    subst hd0'
    rw [mul_zero] at hd_eq
    rw [hd_eq] at hg_dvd
    obtain ⟨k, hk⟩ := hg_dvd
    omega
  have hd_le : d ≤ a := Nat.le_of_dvd ha hd_dvd
  have hodd_q : Odd (a / d) := by
    obtain ⟨k, hk⟩ := hd_dvd
    rw [hk, Nat.mul_div_cancel_left k hd_pos]
    by_contra hne
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
    exact hg_ndvd ⟨t, by rw [hk, ht, hd_eq]; ring⟩
  have hy_sq : ((2 : ZMod q) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm d 2, ← hd_eq]
    exact pow_orderOf_eq_one (2 : ZMod q)
  have hy_ne1 : (2 : ZMod q) ^ d ≠ 1 := by
    intro h
    have hgd := orderOf_dvd_iff_pow_eq_one.mpr h
    have hle := Nat.le_of_dvd hd_pos hgd
    omega
  have hd_div : q ∣ 2 ^ d + 1 := by
    have hz : ((2 : ZMod q) ^ d - 1) * ((2 : ZMod q) ^ d + 1) = 0 := by linear_combination hy_sq
    have hadd : (2 : ZMod q) ^ d + 1 = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hy_ne1)
    refine (ZMod.natCast_eq_zero_iff (2 ^ d + 1) q).mp ?_
    push_cast
    exact hadd
  have hord_dvd : 2 * d ∣ q - 1 := hd_eq ▸ ZMod.orderOf_dvd_card_sub_one h20
  rcases eq_or_lt_of_le hd_le with rfl | hd_lt
  · left
    refine ⟨hord_dvd, fun d' hd' hlt hodd' hdvd' => ?_⟩
    have hd'0 : 0 < d' := by
      by_contra hle0
      have hz0 : d' = 0 := by omega
      subst hz0
      simp at hodd'
    have hz' := (ZMod.natCast_eq_zero_iff (2 ^ d' + 1) q).mpr hdvd'
    push_cast at hz'
    have h2d'_one : (2 : ZMod q) ^ (2 * d') = 1 := by
      rw [mul_comm, pow_mul]
      have hneg' : (2 : ZMod q) ^ d' = -1 := by linear_combination hz'
      rw [hneg']
      norm_num
    have hg_d' : 2 * d ∣ 2 * d' := hd_eq ▸ orderOf_dvd_iff_pow_eq_one.mpr h2d'_one
    have hd_d' : d ∣ d' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hg_d'
    exact absurd (Nat.le_of_dvd hd'0 hd_d') (not_le_of_gt hlt)
  · exact Or.inr ⟨d, hd_dvd, hd_pos, hd_lt, hodd_q, hd_div, hord_dvd⟩

-- Case 1: Both large seed primes are primitive modulo 2^a + 1 (multiplicative order 2a, 2a divides p - 1 and r - 1).
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p ∈ S, ∀ r ∈ S, p < r → c < p → p * r ∣ 2 ^ a + 1 →
        2 * a ∣ p - 1 → 2 * a ∣ r - 1 →
        (∀ d, d ∣ a → d < a → Odd (a / d) → ¬ p ∣ 2 ^ d + 1 ∧ ¬ r ∣ 2 ^ d + 1) →
        p ≤ B

-- Case 2: At least one of the two large seed primes is imprimitive (divides 2^d + 1 for a proper divisor d of a with a/d odd).
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p ∈ S, ∀ r ∈ S, p ≠ r → c < p → c < r → p * r ∣ 2 ^ a + 1 →
        (∃ d, d ∣ a ∧ 0 < d ∧ d < a ∧ Odd (a / d) ∧ p ∣ 2 ^ d + 1 ∧ 2 * d ∣ p - 1) →
        min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2.H1 := by
  intro h₁ h₂ c hc hpow
  obtain ⟨B₁, hB₁⟩ := h₁ c hc hpow
  obtain ⟨B₂, hB₂⟩ := h₂ c hc hpow
  refine ⟨max B₁ B₂, ?_⟩
  intro a S b u ha hcard hsub hS hbal p r hp hr hpr hpc hrc
  obtain ⟨hpS, hrS, hne⟩ := pair_mem_and_ne hc ha hS hbal hp hr hpr hpc hrc
  have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hp2 : p ≠ 2 := fun h => (hS p hpS).2 (h ▸ h2b)
  have hr2 : r ≠ 2 := fun h => (hS r hrS).2 (h ▸ h2b)
  have hdp := seed_prime_order_dichotomy (by omega) hp hp2 ((dvd_mul_right p r).trans hpr)
  have hdr := seed_prime_order_dichotomy (by omega) hr hr2 ((dvd_mul_left r p).trans hpr)
  rcases hdp with ⟨hp_ord, hp_prim⟩ | hp_imp
  · rcases hdr with ⟨hr_ord, hr_prim⟩ | hr_imp
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle := hB₁ a S ha hcard hsub hS hbal p hpS r hrS hlt hpc hpr hp_ord hr_ord
          (fun d hd hlt' hodd => ⟨hp_prim d hd hlt' hodd, hr_prim d hd hlt' hodd⟩)
        exact ((min_le_left p r).trans hle).trans (le_max_left _ _)
      · have hle := hB₁ a S ha hcard hsub hS hbal r hrS p hpS hlt hrc (mul_comm p r ▸ hpr)
          hr_ord hp_ord (fun d hd hlt' hodd => ⟨hr_prim d hd hlt' hodd, hp_prim d hd hlt' hodd⟩)
        exact ((min_le_right p r).trans hle).trans (le_max_left _ _)
    · have hle := hB₂ a S ha hcard hsub hS hbal r hrS p hpS hne.symm hrc hpc
        (mul_comm p r ▸ hpr) hr_imp
      rw [min_comm] at hle
      exact hle.trans (le_max_right _ _)
  · exact (hB₂ a S ha hcard hsub hS hbal p hpS r hrS hne hpc hrc hpr hp_imp).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4
