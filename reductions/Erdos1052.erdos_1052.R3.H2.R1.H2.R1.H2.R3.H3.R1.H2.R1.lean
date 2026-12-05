import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# A repeated 11 and 61 in the four-simple-prime support

The four specified simple primes leave a small abundance deficit. If the
exponent of 11 differs from 2, the necessary weight at 17 forces a copy of
5 and prevents that same copy from coming from 23, 37 or 43. The resulting
weight bound is too small. Thus 11 has exponent 2 and supplies 61.
-/

-- Credit: @cfopuser
-- Uses: #71350, #77638

open scoped BigOperators

-- The unitary-product formula is adapted from @adammcarter's Erdos1052.erdos_1052.R1.H2.R1.
namespace OMA.FourOddRepeatProduct

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem normalized_abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ r ∈ n.primeFactors, (1 + ((r : ℚ) ^ n.factorization r)⁻¹) = 2 := by
  have hpos (r : ℕ) (hr : r ∈ n.primeFactors) : 0 < (r : ℚ) ^ n.factorization r := by
    have hrq : 0 < (r : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
    positivity
  have he : (∏ r ∈ n.primeFactors, (1 + ((r : ℚ) ^ n.factorization r)⁻¹)) =
      (∏ r ∈ n.primeFactors, (1 + (r : ℚ) ^ n.factorization r)) /
      ∏ r ∈ n.primeFactors, (r : ℚ) ^ n.factorization r := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    field_simp [(hpos r hr).ne'] <;> ring
  have lhs := congrArg (Nat.cast : ℕ → ℚ) (prod_eq_two_mul hn)
  have rhs := congrArg (Nat.cast : ℕ → ℚ) (prod_primeFactors_pow_self hn.2.ne')
  push_cast at lhs rhs
  rw [he, lhs, rhs]
  field_simp [show (n : ℚ) ≠ 0 by exact_mod_cast hn.2.ne']

end OMA.FourOddRepeatProduct

open scoped BigOperators

namespace OMA.FourSimpleSources

theorem odd_valuation_budget {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hbalance : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n) :
    (∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p) = n.factorization p := by
  have hnone : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hprod (s : Finset ℕ) :
      (∏ q ∈ s, (1 + q ^ n.factorization q)).factorization p =
        ∑ q ∈ s, (1 + q ^ n.factorization q).factorization p := by
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro q s hq ih
      have hq0 : 1 + q ^ n.factorization q ≠ 0 := by positivity
      have hs0 : ∏ r ∈ s, (1 + r ^ n.factorization r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => by positivity
      rw [Finset.prod_insert hq, Finset.sum_insert hq, Nat.factorization_mul hq0 hs0,
        Finsupp.add_apply, ih]
  rw [← hprod, hbalance, Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnone, zero_add]

theorem no_two_simple_sources {n p q r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hbalance : ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) = 2 * n)
    (he : n.factorization p = 1) (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hqd : p ∣ 1 + q ^ n.factorization q) (hrd : p ∣ 1 + r ^ n.factorization r) : q = r := by
  by_contra hne
  have hsmall : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact hq
    · exact hr
  have hsum : ∑ s ∈ ({q, r} : Finset ℕ), (1 + s ^ n.factorization s).factorization p ≤
      ∑ s ∈ n.primeFactors, (1 + s ^ n.factorization s).factorization p :=
    Finset.sum_le_sum_of_subset hsmall
  rw [Finset.sum_pair hne, odd_valuation_budget hn hp hp2 hbalance, he] at hsum
  have hqpos := hp.factorization_pos_of_dvd (by positivity) hqd
  have hrpos := hp.factorization_pos_of_dvd (by positivity) hrd
  omega

theorem odd_source_mem {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hbalance : ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) = 2 * n)
    (hq : q ∈ n.primeFactors) (hd : p ∣ 1 + q ^ n.factorization q) : p ∈ n.primeFactors := by
  have hle : (1 + q ^ n.factorization q).factorization p ≤
      ∑ s ∈ n.primeFactors, (1 + s ^ n.factorization s).factorization p :=
    Finset.single_le_sum (f := fun s => (1 + s ^ n.factorization s).factorization p)
      (fun s _ => Nat.zero_le _) hq
  rw [odd_valuation_budget hn hp hp2 hbalance] at hle
  have hv := hp.factorization_pos_of_dvd (by positivity) hd
  exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hn).mpr (by omega), hn⟩

theorem mem_of_factorization_pos {n p : ℕ} (h : 0 < n.factorization p) : p ∈ n.primeFactors := by
  rw [← Nat.support_factorization]
  exact Finsupp.mem_support_iff.mpr h.ne'

theorem three_dvd_shift {q e : ℕ} (hq : q % 3 = 2) (he : e % 2 = 1) : 3 ∣ 1 + q ^ e := by
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr he
  have hek : e = 2 * k + 1 := by omega
  have hs : q ^ 2 % 3 = 1 := by rw [Nat.pow_mod q 2 3, hq]
  have hb : q ^ (2 * k) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod (q ^ 2) k 3, hs, one_pow]
    decide
  have he' : q ^ e % 3 = 2 := by
    rw [hek, pow_succ, Nat.mul_mod, hb, hq]
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod, he']

theorem even_exponent_of_three_from_five {n q : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hq : q % 3 = 2) (hq5 : q ≠ 5) : n.factorization q % 2 = 0 := by
  by_contra hne
  have he : n.factorization q % 2 = 1 := by omega
  have hqm := mem_of_factorization_pos (show 0 < n.factorization q by omega)
  have h5m := mem_of_factorization_pos (show 0 < n.factorization 5 by omega)
  have h5d : 3 ∣ 1 + 5 ^ n.factorization 5 := by rw [h5]; decide
  exact hq5 (no_two_simple_sources hn (by decide) (by decide) hbalance h3
    hqm h5m (three_dvd_shift hq he) h5d)

theorem square_collision_five {n q : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h5 : n.factorization 5 = 1) (h17 : n.factorization 17 = 2) (hq17 : q ≠ 17)
    (hqd : 5 ∣ 1 + q ^ 2) : n.factorization q ≠ 2 := by
  intro hq
  have h17m := mem_of_factorization_pos (show 0 < n.factorization 17 by omega)
  have hqm := mem_of_factorization_pos (show 0 < n.factorization q by omega)
  have h17d : 5 ∣ 1 + 17 ^ n.factorization 17 := by rw [h17]; decide
  have hqD : 5 ∣ 1 + q ^ n.factorization q := by simpa only [hq] using hqd
  exact hq17 (no_two_simple_sources hn (by decide) (by decide) hbalance h5 hqm h17m hqD h17d)

theorem sixtyone_from_eleven {n : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h11 : n.factorization 11 = 2) (h61 : n.factorization 61 ≠ 1) :
    2 ≤ n.factorization 61 := by
  have h11m := mem_of_factorization_pos (show 0 < n.factorization 11 by omega)
  have h11d : 61 ∣ 1 + 11 ^ n.factorization 11 := by rw [h11]; decide
  have h61m := odd_source_mem hn (by decide) (by decide) hbalance h11m h11d
  have hp := Nat.prime_of_mem_primeFactors h61m
  have hd := Nat.dvd_of_mem_primeFactors h61m
  have hpos := hp.factorization_pos_of_dvd hn hd
  omega

theorem eleven_not_dvd_even_shift {q e : ℕ} (he : e % 2 = 0) : ¬ 11 ∣ 1 + q ^ e := by
  intro hdiv
  obtain ⟨k, hk⟩ := Nat.even_iff.mpr he
  rw [hk, pow_add] at hdiv
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  rw [Nat.add_mod, Nat.mul_mod] at hmod
  have hlt := Nat.mod_lt (q ^ k) (by decide : 0 < 11)
  generalize q ^ k % 11 = r at hmod hlt
  interval_cases r <;> norm_num at hmod

theorem eleven_has_odd_repeated_source {n : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h11 : n.factorization 11 = 2) (h2 : n.factorization 2 % 2 = 0)
    (hsimple : (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) =
      ({3, 5, 7, 13} : Finset ℕ)) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 3 ≤ n.factorization q ∧
      n.factorization q % 2 = 1 ∧ 11 ∣ 1 + q ^ n.factorization q := by
  have hbudget := odd_valuation_budget hn (by decide : Nat.Prime 11) (by decide) hbalance
  obtain ⟨q, hq, hpos⟩ :
      ∃ q ∈ n.primeFactors, 0 < (1 + q ^ n.factorization q).factorization 11 := by
    by_contra! hnone
    have hz : ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 11 = 0 :=
      Finset.sum_eq_zero fun q hq => Nat.eq_zero_of_le_zero (hnone q hq)
    omega
  have hdiv : 11 ∣ 1 + q ^ n.factorization q :=
    ((show Nat.Prime 11 by decide).dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
  have hodd : n.factorization q % 2 = 1 := by
    by_contra h
    exact eleven_not_dvd_even_shift (by omega) hdiv
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hodd
    omega
  have hqone : n.factorization q ≠ 1 := by
    intro he
    have hm : q ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, hq⟩, he⟩
    rw [hsimple] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [he, pow_one] at hdiv
    rcases hm with rfl | rfl | rfl | rfl <;> norm_num at hdiv
  exact ⟨q, hq, hq2, by omega, hodd, hdiv⟩

end OMA.FourSimpleSources

/- The finite odd-square product bound and its dependency lemmas are adapted
   from the accepted contribution PR #71350 by Zenith Rains (@ZenithRains).
   https://github.com/lefttosolve2/open-math-agents/pull/71350 -/

namespace OMA.FourOddRepeat

private theorem squareRatio_ge_one (q : ℕ) : 1 ≤ (1 + (1 : ℚ) / (q : ℚ) ^ 2) := by
  exact le_add_of_nonneg_right (by positivity)

private theorem prod_add_one_mul_sub_sum_le_one {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, (1 + f i)) * (1 - ∑ i ∈ s, f i) ≤ 1 := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i s hi ih hf
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum := Finset.sum_nonneg hfs
    have hpositive : 0 ≤ ∏ j ∈ s, (1 + f j) :=
      Finset.prod_nonneg (fun j hj => by linarith [hfs j hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hstep : (1 + f i) * (1 - (f i + ∑ j ∈ s, f j)) ≤ 1 - ∑ j ∈ s, f j := by
      nlinarith [sq_nonneg (f i), mul_nonneg hfi hsum]
    calc
      _ = (∏ j ∈ s, (1 + f j)) * ((1 + f i) * (1 - (f i + ∑ j ∈ s, f j))) := by ring
      _ ≤ (∏ j ∈ s, (1 + f j)) * (1 - ∑ j ∈ s, f j) :=
        mul_le_mul_of_nonneg_left hstep hpositive
      _ ≤ 1 := ih hfs

private theorem odd_upper_single (i : ℕ) :
    (1 : ℚ) / (401 + 2 * i) ^ 2 ≤
      1 / (800 + 4 * i) - 1 / (800 + 4 * (i + 1)) := by
  have h₁ : (0 : ℚ) < 401 + 2 * (i : ℚ) := by positivity
  have h₂ : (0 : ℚ) < 800 + 4 * (i : ℚ) := by positivity
  have h₃ : (0 : ℚ) < 800 + 4 * ((i : ℚ) + 1) := by positivity
  have hden : (800 + 4 * (i : ℚ)) * (800 + 4 * ((i : ℚ) + 1)) ≤
      4 * (401 + 2 * (i : ℚ)) ^ 2 := by
    have h : (800 + 4 * (i : ℚ)) * (800 + 4 * ((i : ℚ) + 1)) + 4 =
        4 * (401 + 2 * (i : ℚ)) ^ 2 := by ring
    linarith
  calc
    (1 : ℚ) / (401 + 2 * (i : ℚ)) ^ 2 = 4 / (4 * (401 + 2 * (i : ℚ)) ^ 2) := by
      field_simp [ne_of_gt h₁]
    _ ≤ 4 / ((800 + 4 * (i : ℚ)) * (800 + 4 * ((i : ℚ) + 1))) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos h₂ h₃) hden
    _ = 1 / (800 + 4 * (i : ℚ)) - 1 / (800 + 4 * ((i : ℚ) + 1)) := by
      field_simp [ne_of_gt h₂, ne_of_gt h₃]
      ring

private theorem odd_upper_partial (j : ℕ) :
    (∑ i ∈ Finset.range j, (1 : ℚ) / (401 + 2 * i) ^ 2) ≤
      (1 : ℚ) / 800 - 1 / (800 + 4 * (j : ℚ)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h := odd_upper_single j
    rw [Nat.cast_succ]
    linarith

private theorem odd_tail_sum (S : Finset ℕ)
    (hS : ∀ p ∈ S, 401 ≤ p ∧ Odd p) :
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2) ≤ 1 / 800 := by
  let f (p : ℕ) := (p - 401) / 2
  let T := S.image f
  have hp (p : ℕ) (hm : p ∈ S) : p = 401 + 2 * f p := by
    obtain ⟨hl, k, hk⟩ := hS p hm
    dsimp only [f]
    omega
  have hinj : Set.InjOn f ↑S := by
    intro a ha b hb hab
    rw [hp a ha, hp b hb, hab]
  have hcomp :
      (∑ i ∈ T, (1 : ℚ) / (401 + 2 * i) ^ 2) =
        ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hm
    exact congrArg (fun q : ℚ => 1 / q ^ 2) (by exact_mod_cast (hp p hm).symm)
  obtain ⟨j, hT⟩ := Finset.exists_nat_subset_range T
  rw [← hcomp]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT (fun i _ _ => by positivity)).trans ?_
  have hsum := odd_upper_partial j
  have hnonneg : (0 : ℚ) ≤ 1 / (800 + 4 * j) := by positivity
  linarith

private theorem odd_tail_product (S : Finset ℕ) (hS : ∀ p ∈ S, 401 ≤ p ∧ Odd p) :
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ) ^ 2)) ≤ 800 / 799 := by
  have hsum := odd_tail_sum S hS
  have hcap := prod_add_one_mul_sub_sum_le_one S (fun p => (1 : ℚ) / (p : ℚ) ^ 2)
    (fun p _ => by positivity)
  have hnonneg : 0 ≤ ∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ) ^ 2) :=
    Finset.prod_nonneg (fun p _ => zero_le_one.trans (squareRatio_ge_one p))
  have hprod : (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ) ^ 2)) * (799 / 800) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (by linarith : 799 / 800 ≤
      1 - ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2) hnonneg).trans hcap
  linarith

set_option maxRecDepth 16000 in
private theorem smallPrimes_eq :
    ((Finset.Icc 3 400).filter Nat.Prime) = ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ) := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem small_prime_product_bound :
    (∏ p ∈ (Finset.Icc 3 400).filter Nat.Prime, (1 + (1 : ℚ) / (p : ℚ) ^ 2)) * (800 / 799) ≤ 1217 / 1000 := by
  rw [smallPrimes_eq]
  decide +kernel

/-- Elementary finite product bound for arbitrary sets of odd primes, with
a rational interval tail that requires no zeta evaluation. -/
theorem odd_prime_square_product_le (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ) ^ 2)) ≤ 1217 / 1000 := by
  let T := S.filter (fun p => p ≤ 400)
  let U := S.filter (fun p => ¬ p ≤ 400)
  let V := (Finset.Icc 3 400).filter Nat.Prime
  have hT : T ⊆ V := by
    intro p hp
    obtain ⟨hpS, hple⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpprime, hp2⟩ := hS p hpS
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hpprime.two_le; omega, hple⟩, hpprime⟩
  have hU : ∀ p ∈ U, 401 ≤ p ∧ Odd p := by
    intro p hp
    obtain ⟨hpS, hpgt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpprime, hp2⟩ := hS p hpS
    exact ⟨by omega, hpprime.odd_of_ne_two hp2⟩
  have hprodT : (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ) ^ 2)) ≤ ∏ p ∈ V, (1 + (1 : ℚ) / (p : ℚ) ^ 2) := by
    have hdiff : 1 ≤ ∏ p ∈ V \ T, (1 + (1 : ℚ) / (p : ℚ) ^ 2) := by
      have h := Finset.prod_le_prod (s := V \ T) (f := fun _ => (1 : ℚ)) (g := fun p : ℕ => 1 + (1 : ℚ) / (p : ℚ) ^ 2)
        (fun _ _ => zero_le_one) (fun p _ => squareRatio_ge_one p)
      simpa using h
    have hnonneg : 0 ≤ ∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ) ^ 2) :=
      Finset.prod_nonneg (fun p _ => zero_le_one.trans (squareRatio_ge_one p))
    calc
      (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ) ^ 2)) = 1 * ∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ) ^ 2) := (one_mul _).symm
      _ ≤ (∏ p ∈ V \ T, (1 + (1 : ℚ) / (p : ℚ) ^ 2)) * ∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ) ^ 2) :=
        mul_le_mul_of_nonneg_right hdiff hnonneg
      _ = _ := Finset.prod_sdiff hT
  have hprodU := odd_tail_product U hU
  have hsplit : (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ) ^ 2)) * (∏ p ∈ U, (1 + (1 : ℚ) / (p : ℚ) ^ 2)) =
      ∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ) ^ 2) := Finset.prod_filter_mul_prod_filter_not _ _ _
  rw [← hsplit]
  refine (mul_le_mul hprodT hprodU
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (squareRatio_ge_one p)))
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (squareRatio_ge_one p)))).trans
      small_prime_product_bound

end OMA.FourOddRepeat

open scoped BigOperators

namespace OMA.ExactFourAbundance

private theorem correction_prod_mono {S T : Finset ℕ} {w : ℕ → ℚ} (hsub : T ⊆ S)
    (hw : ∀ p ∈ S, 1 ≤ w p) : (∏ p ∈ T, w p) ≤ ∏ p ∈ S, w p := by
  have hdiff : 1 ≤ ∏ p ∈ S \ T, w p := by
    have h := Finset.prod_le_prod (s := S \ T) (f := fun _ => (1 : ℚ)) (g := w)
      (fun _ _ => zero_le_one) (fun p hp => hw p (Finset.mem_sdiff.mp hp).1)
    simpa using h
  have hT : 0 ≤ ∏ p ∈ T, w p := Finset.prod_nonneg (fun p hp => zero_le_one.trans (hw p (hsub hp)))
  calc
    (∏ p ∈ T, w p) = 1 * ∏ p ∈ T, w p := (one_mul _).symm
    _ ≤ (∏ p ∈ S \ T, w p) * (∏ p ∈ T, w p) := mul_le_mul_of_nonneg_right hdiff hT
    _ = _ := Finset.prod_sdiff hsub

/-- Insert every corrected prime into the baseline product, including those absent from the support. -/
theorem corrected_repeat_upper {P C D : Finset ℕ} {e k : ℕ → ℕ}
    (hCap : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (∏ p ∈ T, (1 + 1 / (p : ℚ) ^ 2)) ≤ 1217 / 1000)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ D ∧ 2 ≤ e p)
    (hC : ∀ p ∈ C ∪ D, p.Prime ∧ p ≠ 2)
    (hK : ∀ p ∈ P, p ∈ C → k p ≤ e p) :
    (∏ p ∈ P, (1 + 1 / (p : ℚ) ^ e p)) ≤
      ((1217 / 1000 : ℚ) / ∏ p ∈ C ∪ D, (1 + 1 / (p : ℚ) ^ 2)) *
        ∏ p ∈ C, (1 + 1 / (p : ℚ) ^ k p) := by
  classical
  let F := P \ C
  let I := P ∩ C
  let w (p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ 2
  let wt (p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ e p
  let kc (p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ k p
  have hDisj : Disjoint F (C ∪ D) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_union.mp hq).elim hpC (hP p hpP).2.2.1
  have hBase := hCap (F ∪ (C ∪ D)) (fun p hp => (Finset.mem_union.mp hp).elim
    (fun hpF => ⟨(hP p (Finset.mem_sdiff.mp hpF).1).1, (hP p (Finset.mem_sdiff.mp hpF).1).2.1⟩)
    (hC p))
  change (∏ p ∈ F ∪ (C ∪ D), w p) ≤ _ at hBase
  rw [Finset.prod_union hDisj] at hBase
  have hPos : 0 < ∏ p ∈ C ∪ D, w p := Finset.prod_pos (fun _ _ => by dsimp [w]; positivity)
  have hF : (∏ p ∈ F, w p) ≤ (1217 / 1000 : ℚ) / ∏ p ∈ C ∪ D, w p :=
    (le_div_iff₀ hPos).mpr hBase
  have hmono {p d : ℕ} (hp : p ∈ P) (hd : d ≤ e p) : wt p ≤ 1 + 1 / (p : ℚ) ^ d := by
    have hLo : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hP p hp).1.one_lt.le
    have hP0 : (0 : ℚ) < (p : ℚ) := by linarith
    have hInv : (1 : ℚ) / (p : ℚ) ^ e p ≤ 1 / (p : ℚ) ^ d :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hLo hd)
    dsimp only [wt]
    linarith only [hInv]
  have hFw : (∏ p ∈ F, wt p) ≤ ∏ p ∈ F, w p :=
    Finset.prod_le_prod (fun _ _ => by dsimp [wt]; positivity) (fun p hp => by
      have hpP := (Finset.mem_sdiff.mp hp).1
      exact hmono hpP (hP p hpP).2.2.2)
  have hIc : (∏ p ∈ I, wt p) ≤ ∏ p ∈ C, kc p := by
    have h := Finset.prod_le_prod (f := wt) (g := kc) (s := I)
      (fun _ _ => by dsimp [wt]; positivity) (fun p hp => by
        obtain ⟨hpP, hpC⟩ := Finset.mem_inter.mp hp
        exact hmono hpP (hK p hpP hpC))
    exact h.trans (correction_prod_mono Finset.inter_subset_right (fun _ _ =>
      le_add_of_nonneg_right (by positivity)))
  have hDiff : P \ I = F := by
    ext p
    simp only [F, I, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hSplit := Finset.prod_sdiff (f := wt) (show I ⊆ P from Finset.inter_subset_left)
  rw [hDiff] at hSplit
  change (∏ p ∈ P, wt p) ≤ ((1217 / 1000 : ℚ) / ∏ p ∈ C ∪ D, w p) * ∏ p ∈ C, kc p
  rw [← hSplit]
  exact mul_le_mul (hFw.trans hF) hIc (Finset.prod_nonneg (fun _ _ => by dsimp [wt]; positivity)) (by positivity)

theorem eleven_exponent_two {P : Finset ℕ} {e : ℕ → ℕ} {a : ℕ}
    (hCap : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (∏ p ∈ T, (1 + 1 / (p : ℚ) ^ 2)) ≤ 1217 / 1000)
    (ha : 10 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13} : Finset ℕ) ∧ 2 ≤ e p)
    (hBalance : (1 + 1 / (2 : ℚ)^a) * (896 / 455 : ℚ) *
      (∏ p ∈ P, (1 + 1 / (p : ℚ) ^ e p)) = 2)
    (h11 : Even (e 11)) (h17 : Even (e 17)) (h23 : Even (e 23))
    (hCollision : e 17 = 2 → e 23 ≠ 2 ∧ e 37 ≠ 2 ∧ e 43 ≠ 2) : e 11 = 2 := by
  let D : Finset ℕ := {3,5,7,13}
  let W : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ) ^ e p)
  have hA : (1 : ℚ) + 1 / (2 : ℚ)^a ≤ 1025 / 1024 := by
    have hInv : (1 : ℚ) / (2 : ℚ)^a ≤ 1 / (2 : ℚ)^10 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
    calc
      _ ≤ 1 + 1 / (2 : ℚ)^10 := by linarith only [hInv]
      _ = _ := by norm_num
  have hWpos : 0 ≤ W := Finset.prod_nonneg (fun _ _ => by positivity)
  have hB : (2 : ℚ) ≤ (1025 / 1024 : ℚ) * (896 / 455 : ℚ) * W :=
    hBalance.symm.le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (by norm_num)) hWpos)
  have hNeed : (1040 / 1025 : ℚ) ≤ W := by linarith only [hB]
  by_contra h11Ne
  by_cases h17Eq : e 17 = 2
  · let C : Finset ℕ := {11,23,37,43}
    let k (p : ℕ) : ℕ := if p = 11 ∨ p = 23 then 4 else 3
    have hC : ∀ p ∈ C ∪ D, p.Prime ∧ p ≠ 2 := by decide +kernel
    have hK (p : ℕ) (hp : p ∈ P) (hc : p ∈ C) : k p ≤ e p := by
      have h2 := (hP p hp).2.2.2
      obtain ⟨h23Ne,h37Ne,h43Ne⟩ := hCollision h17Eq
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · have := Nat.even_iff.mp h11
        simpa [k] using (show 4 ≤ e 11 by omega)
      · have := Nat.even_iff.mp h23
        simpa [k] using (show 4 ≤ e 23 by omega)
      · simpa [k] using (show 3 ≤ e 37 by omega)
      · simpa [k] using (show 3 ≤ e 43 by omega)
    have hle := corrected_repeat_upper (P := P) (C := C) (D := D) (e := e) (k := k) hCap hP hC hK
    have hnum : ((1217 / 1000 : ℚ) / ∏ p ∈ C ∪ D, (1 + 1 / (p : ℚ)^2)) *
        (∏ p ∈ C, (1 + 1 / (p : ℚ)^k p)) < (1040 / 1025 : ℚ) := by decide +kernel
    exact (not_lt_of_ge hNeed) (hle.trans_lt hnum)
  · let C : Finset ℕ := {11,17}
    let k (_ : ℕ) : ℕ := 4
    have hC : ∀ p ∈ C ∪ D, p.Prime ∧ p ≠ 2 := by decide +kernel
    have hK (p : ℕ) (hp : p ∈ P) (hc : p ∈ C) : k p ≤ e p := by
      have h2 := (hP p hp).2.2.2
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · have := Nat.even_iff.mp h11
        exact (show 4 ≤ e 11 by omega)
      · have := Nat.even_iff.mp h17
        exact (show 4 ≤ e 17 by omega)
    have hle := corrected_repeat_upper (P := P) (C := C) (D := D) (e := e) (k := k) hCap hP hC hK
    have hnum : ((1217 / 1000 : ℚ) / ∏ p ∈ C ∪ D, (1 + 1 / (p : ℚ)^2)) *
        (∏ p ∈ C, (1 + 1 / (p : ℚ)^k p)) < (1040 / 1025 : ℚ) := by decide +kernel
    exact (not_lt_of_ge hNeed) (hle.trans_lt hnum)

end OMA.ExactFourAbundance

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card → 10 ≤ padicValNat 2 n → 16 ∣ n →
    4 ≤ (n.primeFactors.erase 2).card →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n) →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) ≠ ({3, 5, 7, 13} : Finset ℕ) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card → 10 ≤ padicValNat 2 n → 16 ∣ n →
    4 ≤ (n.primeFactors.erase 2).card →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∃ p ∈ n.primeFactors.erase 2, p ^ 2 ∣ n) →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ) →
    padicValNat 2 n % 2 = 0 → n.factorization 11 = 2 → 2 ≤ n.factorization 61 →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ 3 ≤ n.factorization q ∧
      n.factorization q % 2 = 1 ∧ 11 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

open OMA.FourSimpleSources
open OMA.ExactFourAbundance
open OMA.FourOddRepeat (odd_prime_square_product_le)
open OMA.FourOddRepeatProduct (prod_eq_two_mul normalized_abundance)

set_option maxHeartbeats 1000000 in
private theorem four_simple_roster {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h16 : 16 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (hs : (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) =
      ({3, 5, 7, 13} : Finset ℕ)) :
    padicValNat 2 n % 2 = 0 ∧ n.factorization 11 = 2 ∧ 2 ≤ n.factorization 61 ∧
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 3 ≤ n.factorization q ∧
      n.factorization q % 2 = 1 ∧ 11 ∣ 1 + q ^ n.factorization q := by
  let D : Finset ℕ := {3, 5, 7, 13}
  let P := n.primeFactors.erase 2 \ D
  let w (p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ n.factorization p
  have hN := hn.2.ne'
  have hbal := prod_eq_two_mul hn
  have hD (p : ℕ) (hp : p ∈ D) : p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 := by
    have ht : p ∈ ({3, 5, 7, 13} : Finset ℕ) := hp
    rw [← hs] at ht
    exact Finset.mem_filter.mp ht
  have hDsub : D ⊆ n.primeFactors.erase 2 := fun p hp => (hD p hp).1
  have h3 := (hD 3 (by decide)).2
  have h5 := (hD 5 (by decide)).2
  have h7 := (hD 7 (by decide)).2
  have h13 := (hD 13 (by decide)).2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by decide : 2 ∣ 16).trans h16, hN⟩
  have h2e := Nat.factorization_def n Nat.prime_two
  have h2 := even_exponent_of_three_from_five hN hbal h3 h5
    (q := 2) (by decide) (by decide)
  have he11 := even_exponent_of_three_from_five hN hbal h3 h5
    (q := 11) (by decide) (by decide)
  have he17 := even_exponent_of_three_from_five hN hbal h3 h5
    (q := 17) (by decide) (by decide)
  have he23 := even_exponent_of_three_from_five hN hbal h3 h5
    (q := 23) (by decide) (by decide)
  have hC (h17 : n.factorization 17 = 2) :
      n.factorization 23 ≠ 2 ∧ n.factorization 37 ≠ 2 ∧ n.factorization 43 ≠ 2 := by
    exact ⟨square_collision_five hN hbal h5 h17 (by decide) (by decide),
      square_collision_five hN hbal h5 h17 (by decide) (by decide),
      square_collision_five hN hbal h5 h17 (by decide) (by decide)⟩
  have hP (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ p ≠ 2 ∧ p ∉ D ∧ 2 ≤ n.factorization p := by
    obtain ⟨hpOdd, hpD⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hpOdd
    have hprime := Nat.prime_of_mem_primeFactors hpm
    have hpPos := hprime.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hpm)
    have hp1 : n.factorization p ≠ 1 := by
      intro he
      have hm : p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) :=
        Finset.mem_filter.mpr ⟨hpOdd, he⟩
      rw [hs] at hm
      exact hpD hm
    exact ⟨hprime, hp2, hpD, by omega⟩
  have hNorm : (∏ p ∈ n.primeFactors, w p) = 2 := by
    simpa only [w, one_div] using normalized_abundance hn
  have hnot : 2 ∉ n.primeFactors.erase 2 := fun h => (Finset.mem_erase.mp h).1 rfl
  have hTwo : w 2 * (∏ p ∈ n.primeFactors.erase 2, w p) = 2 := by
    rw [← Finset.prod_insert hnot, Finset.insert_erase h2mem]
    exact hNorm
  have hSplit := Finset.prod_sdiff (f := w) hDsub
  have hDprod : (∏ p ∈ D, w p) = 896 / 455 := by
    norm_num [D, w, h3, h5, h7, h13, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]
  have hForm : (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (896 / 455 : ℚ) *
      (∏ p ∈ P, (1 + 1 / (p : ℚ) ^ n.factorization p)) = 2 := by
    rw [← hSplit, mul_comm (∏ p ∈ P, w p) (∏ p ∈ D, w p), hDprod, ← mul_assoc] at hTwo
    have hcast : ((2 : ℕ) : ℚ) = 2 := by norm_num
    simpa only [w, h2e, hcast] using hTwo
  have hEleven := eleven_exponent_two odd_prime_square_product_le ha hP hForm
    (Nat.even_iff.mpr he11) (Nat.even_iff.mpr he17) (Nat.even_iff.mpr he23) hC
  have h61 : n.factorization 61 ≠ 1 := by
    intro e
    have hm := mem_of_factorization_pos (show 0 < n.factorization 61 by omega)
    have hD61 : (61 : ℕ) ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, hm⟩, e⟩
    rw [hs] at hD61
    exact (by decide : (61 : ℕ) ∉ D) hD61
  exact ⟨h2e ▸ h2, hEleven, sixtyone_from_eleven hN hbal hEleven h61,
    eleven_has_odd_repeated_source hN hbal hEleven h2 hs⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 9 (max A B), ?_⟩
  intro n hn h5 ha h16 h4 hnsq hex
  by_cases h10 : 10 ≤ padicValNat 2 n
  · by_cases hs : (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) =
        ({3, 5, 7, 13} : Finset ℕ)
    · obtain ⟨hEven, h11, h61, hSource⟩ := four_simple_roster hn h16 h10 hs
      exact (hB n hn h5 h10 h16 h4 hnsq hex hs hEven h11 h61 hSource).trans
        ((le_max_right A B).trans (le_max_right 9 (max A B)))
    · exact (hA n hn h5 h10 h16 h4 hnsq hex hs).trans
        ((le_max_left A B).trans (le_max_right 9 (max A B)))
  · exact (show padicValNat 2 n ≤ 9 by omega).trans (le_max_left 9 _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R1_H2_R1
