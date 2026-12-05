import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! Bounds for repeated prime factors in the large Fermat index case. -/

open scoped BigOperators

namespace Erdos1052Tail

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22
  (sum_inv_gt_25005)

theorem reciprocal_sum_le_of_lower_bound {S : Finset ℕ} {B : ℕ}
    (hB : 0 < B) (hS : ∀ w ∈ S, B ≤ w) :
    ∑ w ∈ S, (1 / (w : ℚ)) ≤ (S.card : ℚ) / B := by
  calc
    ∑ w ∈ S, (1 / (w : ℚ)) ≤ ∑ _w ∈ S, (1 / (B : ℚ)) := by
      refine Finset.sum_le_sum fun w hw => ?_
      exact one_div_le_one_div_of_le (by exact_mod_cast hB) (by exact_mod_cast hS w hw)
    _ = (S.card : ℚ) / B := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem exists_distinct_le_of_thick {S : Finset ℕ} {z B Z : ℕ}
    (hz : z ∈ S) (hcard : S.card ≤ 44) (hZ : 0 < Z) (hzZ : Z ≤ z)
    (hthick : 5001 / 5000 < ∏ w ∈ S, (1 + 5 / (w : ℚ)))
    (hcut : 1 / (Z : ℚ) + 43 / ((B : ℚ) + 1) ≤ 1 / 25005) :
    ∃ w ∈ S, w ≠ z ∧ w ≤ B := by
  by_contra hnone
  have hlarge : ∀ w ∈ S.erase z, B + 1 ≤ w := by
    intro w hw
    have ⟨hwz, hwS⟩ := Finset.mem_erase.mp hw
    by_contra hwB
    exact hnone ⟨w, hwS, hwz, by omega⟩
  have hc := Finset.card_erase_of_mem hz
  have hcq : ((S.erase z).card : ℚ) ≤ 43 := by
    exact_mod_cast (show (S.erase z).card ≤ 43 by omega)
  have htail := reciprocal_sum_le_of_lower_bound (by omega : 0 < B + 1) hlarge
  have htail' : ∑ w ∈ S.erase z, (1 / (w : ℚ)) ≤ 43 / ((B : ℚ) + 1) := by
    push_cast at htail
    exact htail.trans (div_le_div_of_nonneg_right hcq (by positivity))
  have hz' : 1 / (z : ℚ) ≤ 1 / (Z : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hZ) (by exact_mod_cast hzZ)
  have hsum := sum_inv_gt_25005 hthick
  rw [← Finset.sum_erase_add _ _ hz] at hsum
  linarith

theorem seed_lower_bound {k z : ℕ} (hk : 19 ≤ k) (hz : 1 < z)
    (hdvd : 2 ^ (k + 2) ∣ z - 1) : 2097153 ≤ z := by
  have hpow : 2 ^ 21 ≤ (2 : ℕ) ^ (k + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hle := Nat.le_of_dvd (show 0 < z - 1 by omega) hdvd
  change 2097152 ≤ (2 : ℕ) ^ (k + 2) at hpow
  omega

theorem exists_distinct_le_of_k_ge_19 {S : Finset ℕ} {k z : ℕ}
    (hk : 19 ≤ k) (hz : z ∈ S) (hzp : z.Prime)
    (hdvd : 2 ^ (k + 2) ∣ z - 1) (hcard : S.card ≤ 44)
    (hthick : 5001 / 5000 < ∏ w ∈ S, (1 + 5 / (w : ℚ))) :
    ∃ w ∈ S, w ≠ z ∧ w ≤ 1088189 := by
  exact exists_distinct_le_of_thick hz hcard (by decide)
    (seed_lower_bound hk hzp.one_lt hdvd) hthick (by norm_num)


theorem seed_lower_bound_of_mod_three {k z : ℕ} (hk : 19 ≤ k) (hz : z.Prime)
    (hz3 : z % 3 = 2) (hdvd : 2 ^ (k + 2) ∣ z - 1) : 10485761 ≤ z := by
  have hpow : (2 : ℕ) ^ 21 ∣ 2 ^ (k + 2) :=
    pow_dvd_pow _ (by omega)
  obtain ⟨b, hb⟩ := hpow.trans hdvd
  change z - 1 = 2097152 * b at hb
  have hz2 := hz.two_le
  by_contra hbound
  have hbsmall : b ≤ 4 := by omega
  have htwo : b = 2 := by omega
  have hzval : z = 4194305 := by omega
  rw [hzval] at hz
  norm_num at hz

theorem exists_distinct_le_of_seed_mod_three {S : Finset ℕ} {k z : ℕ}
    (hk : 19 ≤ k) (hz : z ∈ S) (hzp : z.Prime) (hz3 : z % 3 = 2)
    (hdvd : 2 ^ (k + 2) ∣ z - 1) (hcard : S.card ≤ 44)
    (hthick : 5001 / 5000 < ∏ w ∈ S, (1 + 5 / (w : ℚ))) :
    ∃ w ∈ S, w ≠ z ∧ w ≤ 1077785 := by
  exact exists_distinct_le_of_thick hz hcard (by decide)
    (seed_lower_bound_of_mod_three hk hzp hz3 hdvd) hthick (by norm_num)

theorem seed_congruence {a k t w : ℕ} (ha : a = 2 ^ k * t)
    (hp : w.Prime) (hw2 : w ≠ 2) (hseed : w ∣ 2 ^ a + 1) :
    2 ^ (k + 1) ∣ w - 1 := by
  have hwdiv : w ∣ (2 ^ t) ^ (2 ^ k) + 1 := by
    rw [← pow_mul, mul_comm t, ← ha]
    exact hseed
  obtain ⟨b, hb⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hw2 hwdiv
  exact ⟨b, by rw [hb, Nat.add_sub_cancel, mul_comm]⟩

theorem seed_congruence_strong {a k t w : ℕ} (hk : 2 ≤ k) (ha : a = 2 ^ k * t)
    (hp : w.Prime) (hw2 : w ≠ 2) (hseed : w ∣ 2 ^ a + 1) :
    2 ^ (k + 2) ∣ w - 1 := by
  have hdiv : (8 : ℕ) ∣ 2 ^ (k + 1) :=
    pow_dvd_pow _ (show 3 ≤ k + 1 by omega)
  obtain ⟨b, hb⟩ := hdiv.trans (seed_congruence ha hp hw2 hseed)
  have hwmod : w % 8 = 1 := by
    have h := hp.two_le
    omega
  let : Fact w.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hw2).mpr (Or.inl hwmod)
  have hsq : r ^ 2 = (2 : ZMod w) := by simpa [pow_two] using hr.symm
  have hmod : (2 : ZMod w) ^ a + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ a + 1) w).mpr hseed
  have hnew : w ∣ (r.val ^ t) ^ (2 ^ (k + 1)) + 1 := by
    have hr' : (r ^ t) ^ 2 = (2 : ZMod w) ^ t := by
      rw [← pow_mul, mul_comm t 2, pow_mul, hsq]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_pow, ZMod.natCast_val, ZMod.cast_id]
    rw [pow_succ', pow_mul, hr', ← pow_mul, mul_comm t, ← ha]
    exact hmod
  obtain ⟨c, hc⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hw2 hnew
  exact ⟨c, by rw [hc, Nat.add_sub_cancel, mul_comm]⟩

theorem not_seed_of_small_of_k_ge_17 {a k t w : ℕ} (hk : 17 ≤ k)
    (ha : a = 2 ^ k * t) (hp : w.Prime) (hw2 : w ≠ 2)
    (hsmall : w ≤ 1100219) : ¬ w ∣ 2 ^ a + 1 := by
  intro hseed
  have hpow : (2 : ℕ) ^ 19 ∣ 2 ^ (k + 2) := pow_dvd_pow _ (by omega)
  obtain ⟨b, hb⟩ := hpow.trans (seed_congruence_strong (by omega) ha hp hw2 hseed)
  change w - 1 = 524288 * b at hb
  have hp2 := hp.two_le
  have h : w = 524289 ∨ w = 1048577 := by omega
  rcases h with rfl | rfl <;> norm_num at hp

theorem exists_small_nonseed_repeated_of_k_ge_19 {n k t z : ℕ} {S : Finset ℕ}
    (hk : 19 ≤ k) (ha : padicValNat 2 n = 2 ^ k * t) (hz : z ∈ S)
    (hz3 : z % 3 = 2) (hdvd : 2 ^ (k + 2) ∣ z - 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcard : S.card ≤ 44)
    (hthick : 5001 / 5000 < ∏ w ∈ S, (1 + 5 / (w : ℚ))) :
    ∃ w ∈ S, w ≠ z ∧ w ≤ 1077785 ∧ w.Prime ∧ w ^ 2 ∣ n ∧
      ¬ w ∣ 2 ^ padicValNat 2 n + 1 := by
  obtain ⟨w, hw, hwz, hwle⟩ := exists_distinct_le_of_seed_mod_three
    hk hz ((hS z).mp hz).1 hz3 hdvd hcard hthick
  obtain ⟨hwp, hw2, hwn⟩ := (hS w).mp hw
  exact ⟨w, hw, hwz, hwle, hwp, hwn,
    not_seed_of_small_of_k_ge_17 (by omega) ha hwp hw2 (by omega)⟩

end Erdos1052Tail


namespace OMA.Erdos1052HighSeed
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem seed_dyadic_dvd {q a k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hk : 2 ≤ k) (ha : 2 ^ k ∣ a) (hd : q ∣ 2 ^ a + 1) :
    2 ^ (k + 2) ∣ q - 1 := by
  obtain ⟨t, ht⟩ := ha
  exact Erdos1052Tail.seed_congruence_strong hk ht hq hq2 hd

theorem seed_card_mul_le {a k : ℕ} (ha : 0 < a) (hk : 2 ≤ k) (hdiv : 2 ^ k ∣ a) :
    (2 ^ a + 1).primeFactors.card * (k + 2) ≤ a := by
  let B := ((2 : ℕ) ^ a + 1).primeFactors
  change B.card * (k + 2) ≤ a
  by_cases hb : B.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hb]
    simp
  have hlower : (2 ^ (k + 2) : ℕ) ^ B.card < ∏ q ∈ B, q := by
    rw [← Finset.prod_const]
    apply Finset.prod_lt_prod_of_nonempty (fun _ _ => by positivity) _ hb
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have h2 : q ≠ 2 := (even_two.pow_of_ne_zero ha.ne').add_one.ne_two_of_dvd_nat hqd
    obtain ⟨u, hu⟩ := seed_dyadic_dvd hp h2 hk hdiv hqd
    have hpos : 0 < u := by
      by_contra! hzero
      rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hu
      have := hp.two_le
      omega
    have hm := Nat.mul_le_mul_left (2 ^ (k + 2)) (show 1 ≤ u by omega)
    rw [mul_one, ← hu] at hm
    have hpositive : 0 < (2 : ℕ) ^ (k + 2) := by positivity
    omega
  have hupper : ∏ q ∈ B, q ≤ 2 ^ a + 1 :=
    Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have hle : (2 : ℕ) ^ ((k + 2) * B.card) ≤ 2 ^ a := by
    rw [pow_mul]
    omega
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hle
  rwa [mul_comm]

theorem dyadic_supply_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hn2 : 2 ∣ n) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      padicValNat 2 n + 1 := by
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have h2M := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn2, hn0⟩
  have hf := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hf
  have ha : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn0 hn2
  have hz : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨v, hv⟩ := dvd_pow_self 2 ha.ne'
    obtain ⟨w, hw⟩ := h
    omega
  rw [← Finset.sum_erase_add _ _ h2M, hz, add_zero, Nat.factorization_def _ Nat.prime_two] at hf
  omega

theorem seed_component_budget {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hk : 2 ≤ k) (hdiv : 2 ^ k ∣ padicValNat 2 n) :
    let X := (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1)
    let w := ∑ p ∈ X, (1 + p ^ n.factorization p).factorization 2
    padicValNat 2 n + 1 ≤ w + padicValNat 2 n / (k + 2) := by
  classical
  let a := padicValNat 2 n
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hn2 : 2 ∣ n := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    rw [Nat.factorization_def _ Nat.prime_two] at hz
    omega
  have hb := dyadic_supply_balance hn hn2
  let Y := (n.primeFactors.erase 2).filter (fun p => p ∣ 2 ^ a + 1)
  have hpoint : ∀ p ∈ Y, (1 + p ^ n.factorization p).factorization 2 = 1 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp', hpd⟩
    rcases Finset.mem_erase.mp hp' with ⟨hp2, hpM⟩
    have h4 : 4 ∣ p - 1 :=
      (Nat.pow_dvd_pow 2 (show 2 ≤ k + 2 by omega)).trans
        (seed_dyadic_dvd (Nat.prime_of_mem_primeFactors hpM) hp2 hk hdiv hpd)
    have hmod : p % 4 = 1 := by
      obtain ⟨u, hu⟩ := h4
      have := (Nat.prime_of_mem_primeFactors hpM).pos
      omega
    have hpow : p ^ n.factorization p % 4 = 1 := by
      simp [Nat.pow_mod, hmod]
    have h4nd : ¬ 4 ∣ 1 + p ^ n.factorization p := by omega
    have h2d : 2 ∣ 1 + p ^ n.factorization p := by omega
    have hlo := (Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + p ^ n.factorization p)
      (by positivity) (k := 1)).mp (by simpa using h2d)
    have hhi : ¬ 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro hh
      exact h4nd ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hh)
    omega
  have hY : Y ⊆ (2 ^ a + 1).primeFactors := by
    intro p hp
    obtain ⟨hp', hpd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp'),
      hpd, by positivity⟩
  have hyb : Y.card ≤ a / (k + 2) := by
    apply (Finset.card_le_card hY).trans
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (seed_card_mul_le ha hk hdiv)
  have hsum : ∑ p ∈ Y, (1 + p ^ n.factorization p).factorization 2 = Y.card := by
    calc
      _ = ∑ _p ∈ Y, (1 : ℕ) := Finset.sum_congr rfl hpoint
      _ = Y.card := by simp
  have hsplit :
      (∑ p ∈ Y, (1 + p ^ n.factorization p).factorization 2) +
        (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ a + 1),
          (1 + p ^ n.factorization p).factorization 2) = a + 1 := by
    exact (Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2)
      (fun p => p ∣ 2 ^ a + 1) (fun p => (1 + p ^ n.factorization p).factorization 2)).trans hb
  rw [hsum] at hsplit
  change a + 1 ≤
    (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ a + 1),
      (1 + p ^ n.factorization p).factorization 2) + a / (k + 2)
  omega

end OMA.Erdos1052HighSeed

namespace OMA.Erdos1052HighSeed

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem odd_supply {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hn2 : 2 ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hseed : ¬ q ∣ 2 ^ padicValNat 2 n + 1) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization q) =
      n.factorization q := by
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have h2M := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn2, hn0⟩
  have hfact := congrArg (fun m : ℕ => m.factorization q) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn0] at hfact
  have hnot2 : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hz : (1 + 2 ^ n.factorization 2).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    simpa [Nat.factorization_def _ Nat.prime_two, add_comm] using hseed
  rw [← Finset.sum_erase_add _ _ h2M, hz] at hfact
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot2, zero_add, add_zero]
    using hfact

end OMA.Erdos1052HighSeed

-- Reduction of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.
-- Credit: @Rexarrior
-- For k >= 19, the thick kernel has a bounded repeated prime outside 2^a+1.
-- Its entire valuation in n is supplied by odd components. Seed components
-- also consume at most a/21 of the 2-adic contribution to the balance.
-- The small-companion argument is from the formal-tail analysis.
-- The odd-supply proof follows the F9 sibling, PR #48090.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1

open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    (∃ k t z : ℕ, 10 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    ¬ 524288 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    (∃ k t z : ℕ, 10 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    524288 ∣ padicValNat 2 n →
    (∃ w ∈ S, w ≤ 1077785 ∧ ¬ w ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization w) =
        n.factorization w) →
    padicValNat 2 n + 1 ≤
      (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1),
        (1 + p ^ n.factorization p).factorization 2) + padicValNat 2 n / 21 →
    padicValNat 2 n ≤ A

open OMA.Erdos1052HighSeed

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  rintro ⟨A₁, low⟩ ⟨A₂, high⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsq S hS hSsize hAdm h4 h3 h5 h7 h19 hResid h16 h64 h31 hWhite
    h223 h607 ha48 hThick hc2 hc44 hFloor hMin h1024 hF
  by_cases hd : 524288 ∣ padicValNat 2 n
  · obtain ⟨k, t, z, hk, ht, ha, hz, hz3, hzF, hzd⟩ := hF
    have hpow : (2 : ℕ) ^ 19 ∣ 2 ^ k := by
      have hcop : Nat.Coprime (2 ^ 19) t := ht.coprime_two_left.pow_left _
      exact hcop.dvd_of_dvd_mul_right (ha ▸ hd)
    have hk19 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpow
    obtain ⟨w, hw, -, hwle, hwp, -, hwseed⟩ :=
      Erdos1052Tail.exists_small_nonseed_repeated_of_k_ge_19 hk19 ha hz hz3 hzd hS hc44 hThick
    have hapos : 0 < padicValNat 2 n := (by decide : 0 < 48).trans_le ha48
    have hn2 : 2 ∣ n := by
      by_contra hnd
      have hf := Nat.factorization_eq_zero_of_not_dvd hnd
      rw [Nat.factorization_def _ Nat.prime_two] at hf
      exact hapos.ne' hf
    have hodd := odd_supply hn hn2 hwp ((hS w).mp hw).2.1 hwseed
    have hpow19 : (2 : ℕ) ^ 19 ∣ padicValNat 2 n := hd
    have hb := seed_component_budget hn hapos (by decide : 2 ≤ 19) hpow19
    have hbound := high n hn hsq S hS hSsize hAdm h4 h3 h5 h7 h19 hResid h16 h64 h31
      hWhite h223 h607 ha48 hThick hc2 hc44 hFloor hMin h1024
      ⟨k, t, z, hk, ht, ha, hz, hz3, hzF, hzd⟩ hd ⟨w, hw, hwle, hwseed, hodd⟩ hb
    exact hbound.trans (le_max_right _ _)
  · exact (low n hn hsq S hS hSsize hAdm h4 h3 h5 h7 h19 hResid h16 h64 h31
      hWhite h223 h607 ha48 hThick hc2 hc44 hFloor hMin h1024 hF hd).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
