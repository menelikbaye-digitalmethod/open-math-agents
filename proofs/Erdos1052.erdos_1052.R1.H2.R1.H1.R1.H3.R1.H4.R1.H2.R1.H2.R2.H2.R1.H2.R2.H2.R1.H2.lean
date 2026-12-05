import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
The simple odd primes form descending paths. Their terminal weights are bounded by
grouping the terminals according to the odd part of their successor.
-/

open Finset
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (fiber_bound mersenne_bound kernel_balance one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen)

namespace Erdos1052FixedCore

private def core : Finset ℕ := {7, 17, 184417, 169553}

private def weight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

-- adapted from `FreiMass.smooth_recip` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H4.R2.H3.lean
private theorem smoothReciprocalSum (U S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hU : ∀ u ∈ U, ∀ p, p.Prime → p ∣ u → p ∈ S) :
    ∑ u ∈ U, (1 : ℚ) / u ≤ ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) := by
  classical
  let f (n : ℕ) := (1 : ℝ) / n
  have hf : f 1 = 1 := by norm_num [f]
  have hm {a b : ℕ} (_ : a.Coprime b) : f (a * b) = f a * f b := by simp [f, mul_comm]
  have geometric {p : ℕ} (hp : p.Prime) :
      HasSum (fun n : ℕ => f (p ^ n)) ((p : ℝ) / (p - 1)) := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have h0 : (0 : ℝ) < p := by linarith
    have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (1 : ℝ) / p)
      (by rw [div_lt_iff₀ h0]; linarith : (1 : ℝ) / p < 1)
    convert hg using 1
    · funext n
      simp [f]
    · field_simp [h0.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
  have euler := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf (@hm)
    (fun {p} hp => (geometric hp).summable.norm) S
  have hsum : (∑' u : Nat.factoredNumbers S, f u) =
      ∏ p ∈ S, (p : ℝ) / (p - 1) := by
    rw [euler.2.tsum_eq, Finset.filter_true_of_mem hS]
    exact Finset.prod_congr rfl (fun p hp => (geometric (hS p hp)).tsum_eq)
  let embed (u : U) : Nat.factoredNumbers S :=
    ⟨u.val, Nat.mem_factoredNumbers'.mpr (hU _ u.property)⟩
  have hinj : Function.Injective embed := fun _ _ h =>
    Subtype.ext (congrArg (fun t : Nat.factoredNumbers S => (t : ℕ)) h)
  have h := euler.2.summable.sum_le_tsum (s := U.attach.image embed)
    (fun (u : Nat.factoredNumbers S) _ => by dsimp [f]; positivity)
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h), hsum] at h
  change ∑ u ∈ U.attach, f u.val ≤ _ at h
  rw [Finset.sum_attach] at h
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact h

private theorem one_sub_sum_le_prod (U : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ u ∈ U, 0 ≤ x u ∧ x u ≤ 1) :
    1 - ∑ u ∈ U, x u ≤ ∏ u ∈ U, (1 - x u) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a U)
    have hU : ∀ u ∈ U, 0 ≤ x u ∧ x u ≤ 1 :=
      fun u hu => hx u (Finset.mem_insert_of_mem hu)
    have hs : 0 ≤ ∑ u ∈ U, x u := Finset.sum_nonneg fun u hu => (hU u hu).1
    calc
      _ ≤ (1 - x a) * (1 - ∑ u ∈ U, x u) := by
        nlinarith [mul_nonneg hxa.1 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hU) (sub_nonneg.mpr hxa.2)


private def oddPart (q : ℕ) : ℕ := (q + 1) / 2 ^ (q + 1).factorization 2

-- adapted from `nleaf_bound` in Erdos1052.erdos_1052.R1.H2.R1.lean
private theorem mixedLeafBound (hcore : ∀ p ∈ core, p.Prime) (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ oddPart q ≠ 1 ∧
      ∀ p, p.Prime → p ≠ 2 → p ∣ q + 1 → p ∈ core) :
    ∏ q ∈ L, weight q ≤ 7 / 4 := by
  classical
  let U := insert 7 (L.image oddPart)
  have h7U : 7 ∈ U := Finset.mem_insert_self _ _
  have hU (u : ℕ) (hu : u ∈ U) :
      1 < u ∧ ∀ p, p.Prime → p ∣ u → p ∈ core := by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · refine ⟨by decide, fun p hp hd => ?_⟩
      have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hd
      simp [hp7, core]
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
      have h0 : q + 1 ≠ 0 := Nat.succ_ne_zero q
      have hpos : 0 < oddPart q := Nat.ordCompl_pos 2 h0
      have hne := (hL q hq).2.1
      refine ⟨by omega, fun p hp hd => (hL q hq).2.2 p hp ?_ ?_⟩
      · rintro rfl
        exact Nat.not_dvd_ordCompl Nat.prime_two h0 hd
      · exact hd.trans (Nat.ordCompl_dvd (q + 1) 2)
  have hmin (u : ℕ) (hu : u ∈ U) : 7 ≤ u := by
    have h := hU u hu
    have hp := h.2 u.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd u)
    have hp7 : 7 ≤ u.minFac := by
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
      omega
    exact hp7.trans (Nat.minFac_le (by omega))
  have h1U : 1 ∉ U := fun h => (by decide : ¬ 7 ≤ (1 : ℕ)) (hmin 1 h)
  have hfull :=
    smoothReciprocalSum (insert 1 U) core hcore (by
      intro u hu p hp hd
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact (hp.not_dvd_one hd).elim
      · exact (hU u hu).2 p hp hd)
  rw [Finset.sum_insert h1U, ← Finset.sum_erase_add U (fun u => (1 : ℚ) / u) h7U]
    at hfull
  have htail : ∑ u ∈ U.erase 7, (2 : ℚ) / u ≤ 1 / 5 := by
    have hdouble : ∑ u ∈ U.erase 7, (2 : ℚ) / u =
        2 * ∑ u ∈ U.erase 7, (1 : ℚ) / u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [hdouble]
    norm_num [core, Finset.prod_insert] at hfull
    simp only [one_div]
    linarith only [hfull]
  have hsmall (u : ℕ) (hu : u ∈ U.erase 7) :
      0 ≤ (2 : ℚ) / u ∧ (2 : ℚ) / u ≤ 1 := by
    have h : (7 : ℚ) ≤ u := by exact_mod_cast hmin u (Finset.mem_of_mem_erase hu)
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have hprod := one_sub_sum_le_prod (U.erase 7) (fun u => (2 : ℚ) / u) hsmall
  have hprodLower : (4 : ℚ) / 5 ≤ ∏ u ∈ U.erase 7, (1 - (2 : ℚ) / u) := by
    linarith only [hprod, htail]
  have hprodUpper : ∏ u ∈ U.erase 7, (u : ℚ) / ((u : ℚ) - 2) ≤ 5 / 4 := by
    have hterm (u : ℕ) (hu : u ∈ U.erase 7) :
        (u : ℚ) / ((u : ℚ) - 2) = (1 - (2 : ℚ) / u)⁻¹ := by
      have h : (7 : ℚ) ≤ u := by exact_mod_cast hmin u (Finset.mem_of_mem_erase hu)
      field_simp [show (u : ℚ) ≠ 0 by linarith, show (u : ℚ) - 2 ≠ 0 by linarith]
    rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
    simpa only [one_div, inv_div, inv_inv] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4 / 5) hprodLower)
  -- adapted from `fiber_bound` in Erdos1052.erdos_1052.R1.H2.R1.lean
  have hfiber : ∏ q ∈ L, weight q ≤ ∏ u ∈ U, (u : ℚ) / ((u : ℚ) - 2) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := oddPart) (t := U)
      (fun q hq => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))]
    refine Finset.prod_le_prod (fun u _ => Finset.prod_nonneg fun q hq => ?_)
      (fun u hu => fiber_bound ((by decide : 3 ≤ 7).trans (hmin u hu)) _ fun q hq => ?_)
    · have he := (hL q (Finset.mem_filter.mp hq).1).1
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      exact div_nonneg (by positivity) (sub_nonneg.mpr hq1)
    · obtain ⟨hqL, hqpart⟩ := Finset.mem_filter.mp hq
      refine ⟨(q + 1).factorization 2,
        Nat.prime_two.factorization_pos_of_dvd (by omega) (hL q hqL).1, ?_⟩
      have h := (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm
      change q + 1 = 2 ^ (q + 1).factorization 2 * oddPart q at h
      rwa [hqpart] at h
  refine hfiber.trans ?_
  rw [← Finset.mul_prod_erase U _ h7U]
  rw [show ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 2) = 7 / 5 by norm_num]
  calc
    _ ≤ (7 / 5 : ℚ) * (5 / 4) := mul_le_mul_of_nonneg_left hprodUpper (by norm_num)
    _ = 7 / 4 := by norm_num

-- adapted from `mersenne_bound` in Erdos1052.erdos_1052.R1.H2.R1.lean
private theorem terminalWeightBound (hcore : ∀ p ∈ core, p.Prime) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧
      ∀ p, p.Prime → p ≠ 2 → p ∣ q + 1 → p ∈ core) :
    ∏ q ∈ L, weight q ≤ 77 / 40 := by
  classical
  let nontrivial := L.filter (fun q => oddPart q ≠ 1)
  let mersenne := L.filter (fun q => ¬ oddPart q ≠ 1)
  have hnontrivial : ∏ q ∈ nontrivial, weight q ≤ 7 / 4 := by
    refine mixedLeafBound hcore nontrivial (fun q hq => ?_)
    obtain ⟨hqL, hu⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, h2, _, _, hdiv⟩ := hL q hqL
    exact ⟨even_iff_two_dvd.mp (hp.odd_of_ne_two h2).add_one, hu, hdiv⟩
  have hmersenne : ∏ q ∈ mersenne, weight q ≤ 11 / 10 := by
    let β (q : ℕ) := if q = 3 ∨ q = 7 then 1 else weight q
    have hβ (q : ℕ) (hq : q ∈ mersenne) : β q = weight q := by
      have h := hL q (Finset.mem_filter.mp hq).1
      exact if_neg (not_or.mpr ⟨h.2.2.1, h.2.2.2.1⟩)
    rw [Finset.prod_congr rfl (fun q hq => (hβ q hq).symm)]
    refine (mersenne_bound β mersenne (fun q hq => (hL q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => ?_) (fun q hq => ?_) (by norm_num [β, weight])).trans ?_
    · refine ⟨(q + 1).factorization 2, ?_⟩
      have hu : oddPart q = 1 := not_not.mp (Finset.mem_filter.mp hq).2
      have h := (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm
      change q + 1 = 2 ^ (q + 1).factorization 2 * oddPart q at h
      simpa only [hu, mul_one] using h
    · rw [hβ q hq]
      have hq2 : (2 : ℚ) ≤ q := by
        exact_mod_cast (hL q (Finset.mem_filter.mp hq).1).1.two_le
      exact ⟨div_pos (by linarith) (by linarith), le_rfl⟩
    · norm_num [β, weight]
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => oddPart q ≠ 1)]
  have hpos : 0 ≤ ∏ q ∈ mersenne, weight q := by
    refine Finset.prod_nonneg fun q hq => ?_
    have hq2 : (2 : ℚ) ≤ q := by
      exact_mod_cast (hL q (Finset.mem_filter.mp hq).1).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  calc
    _ ≤ (7 / 4 : ℚ) * (11 / 10) := mul_le_mul hnontrivial hmersenne hpos (by norm_num)
    _ = _ := by norm_num


private theorem repeatedWeightBound (n : ℕ) (he : ∀ p ∈ core, 2 ≤ n.factorization p) :
    ((∏ p ∈ core, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      ((∏ p ∈ core, p ^ n.factorization p : ℕ) : ℚ) ≤ 103 / 100 := by
  push_cast
  rw [← Finset.prod_div_distrib]
  calc
    _ ≤ ∏ p ∈ core, (1 + 1 / (p : ℚ) ^ 2) := by
      refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
      have hp2 : (2 : ℚ) ≤ p := by
        have h : 2 ≤ p := by
          simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
          omega
        exact_mod_cast h
      have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p :=
        pow_le_pow_right₀ (by linarith) (he p hp)
      have hpos : 0 < (p : ℚ) ^ n.factorization p := pow_pos (by linarith) _
      rw [add_div, div_self hpos.ne']
      simpa only [add_comm] using add_le_add_left
        (one_div_le_one_div_of_le (by positivity) hpow) 1
    _ ≤ _ := by norm_num [core, Finset.prod_insert]

end Erdos1052FixedCore

open Erdos1052FixedCore

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H2 := by
  refine ⟨9, ?_⟩
  intro n hn S hS hcard2 hnl h3 ha2 ha125 hsimp hmod hz hpc hsup ha8 h17 h17a hno hex he17
    h18913 h184417 f18913 h7 h193 hor heven hdiv hSeq he7
  exfalso
  classical
  have hcore : S = core := hSeq
  clear hSeq
  subst S
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbinary : 10 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have htwo : 2 ∣ n :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have hprime (p : ℕ) (hp : p ∈ core) : p.Prime := ((hS p).mp hp).1
  have hsimple (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpcore : p ∉ core) :
      n.factorization p = 1 := by
    obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpr.factorization_pos_of_dvd hn0 hpd
    by_contra h
    exact hpcore ((hS p).mpr
      ⟨hpr, hp2, (hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  have hfilter : (n.primeFactors.erase 2).filter (fun p => p ∈ core) = core := by
    ext p
    constructor
    · exact fun hp => (Finset.mem_filter.mp hp).2
    · intro hp
      obtain ⟨hpr, hp2, hpd⟩ := (hS p).mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpr, (dvd_pow_self p two_ne_zero).trans hpd, hn0⟩⟩, hp⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ core)
  let K := ∏ p ∈ core, p ^ n.factorization p
  let K' := ∏ p ∈ core, (1 + p ^ n.factorization p)
  -- adapted from `kernel_balance` in Erdos1052.erdos_1052.R1.H2.R1.lean
  have hbalance := kernel_balance hn htwo hsimple
  rw [hfilter] at hbalance
  have heq : (2 ^ n.factorization 2 + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (n.factorization 2 + 1) * K * ∏ p ∈ P, p := by
    simpa only [add_comm (2 ^ n.factorization 2) 1] using hbalance
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := by
    have hm := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hm),
      Finset.ne_of_mem_erase hm⟩
  have hK0 : 0 < K := Finset.prod_pos fun p hp => pow_pos (hprime p hp).pos _
  have hK (c : ℕ) (hc : c.Prime) (hcd : c ∣ K) : c ∈ core := by
    obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hcd
    have he := (Nat.prime_dvd_prime_iff_eq hc (hprime p hp)).mp (hc.dvd_of_dvd_pow hd)
    exact he ▸ hp
  -- adapted from `master_gen` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
  -- adapted from `one_add_le_B` in Erdos1052.erdos_1052.R1.H2.R1.lean
  obtain ⟨L, hLP, hL, habundance⟩ := master_gen hP hK hK0 heq weight
    (fun p hp => ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have hterminal : ∏ p ∈ L, weight p ≤ 77 / 40 := by
    refine terminalWeightBound hprime L fun p hp => ?_
    have hpP := hLP hp
    obtain ⟨hpr, hp2⟩ := hP p hpP
    refine ⟨hpr, hp2, ?_, ?_, hL p hp⟩
    · rintro rfl
      exact h3 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1))
    · rintro rfl
      exact (Finset.mem_filter.mp hpP).2 (by simp [core])
  have hrepeated : (K' : ℚ) / K ≤ 103 / 100 :=
    repeatedWeightBound n fun p hp =>
      ((hprime p hp).pow_dvd_iff_le_factorization hn0).mp ((hS p).mp hp).2.2
  have hbinaryWeight : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have hpow : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 :=
      pow_le_pow_right₀ (by norm_num) hbinary
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2 ^ (10 : ℕ)) hpow
    norm_num at h ⊢
    linarith only [h]
  have hratio0 : 0 ≤ (K' : ℚ) / K :=
    div_nonneg (Nat.cast_nonneg K') (Nat.cast_nonneg K)
  have hweight0 : 0 ≤ ∏ p ∈ L, weight p := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP p (hLP hp)).1.two_le
    exact div_nonneg (add_nonneg (Nat.cast_nonneg p) zero_le_one)
      (sub_nonneg.mpr ((by norm_num : (1 : ℚ) ≤ 2).trans hp2))
  have hbound := habundance.trans
    (mul_le_mul (mul_le_mul hbinaryWeight hrepeated hratio0 (by norm_num))
      hterminal hweight0 (by norm_num))
  norm_num at hbound
