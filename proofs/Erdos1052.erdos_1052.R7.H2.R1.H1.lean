import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R7.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R7.H2.R1
-- Credit: @Timochouk
-- The product-formula lemmas below (mem_udiv ... prod_one_add_inv_eq_two, card_primeFactors_le)
-- are copied from the merged reduction Erdos1052.erdos_1052.R9 (credit there), which is not in the
-- import chain of this step.
-- Write a = v_2(n).  From omega(n) <= a + 2 and omega(n) >= 5, a >= 3.  Since 3 does not divide n:
-- a is even (else 3 | 1 + 2^a | 2n), and every odd prime power m = q^e exactly dividing n is
-- 1 mod 3 (else 3 | 1 + m | 2n), hence 1 mod 6 and >= 7.  Then
-- (1 + 2^-a) * prod (1 + 1/m) = 2, the m are distinct, at most a + 1 of them, and the largest of c
-- such numbers is >= 6 c + 7, so the product is at most F (a + 1) = prod_{i <= a} (1 + 1/(6 i + 7)).
-- For a = 4, 6, 8 and 10 <= a <= 48 one checks (1 + 2^-a) * F (a + 1) < 2, so a >= 50.

namespace OMA.Timo1052R7

open Finset

lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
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

lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
  ring

lemma factorization_of_mem_udiv {n d : ℕ}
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

lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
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

lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

lemma sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

/-- Balance equation: `∏ (1 + p ^ e) = 2 * n`. -/
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

/-- Normalized product identity: `∏ (1 + (p ^ e)⁻¹) = 2`. -/
theorem prod_one_add_inv_eq_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) = 2 := by
  have hpos : 0 < n := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hR : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hS : ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℝ) = 2 * n := by
    exact_mod_cast prod_eq_two_mul h
  have hterm : ∀ p ∈ n.primeFactors,
      (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹) =
      ((1 + p ^ n.factorization p : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) := by
    intro p hp
    have hpp : (0 : ℝ) < ((p ^ n.factorization p : ℕ) : ℝ) := by
      exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    push_cast
    field_simp [ne_of_gt hpp]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, hS, hR]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  field_simp [hnR]


theorem card_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (fun p => p ≠ 2)) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h2⟩)
  calc n.primeFactors.card
      ≤ (insert 2 (n.primeFactors.filter (fun p => p ≠ 2))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := Finset.card_insert_le _ _
    _ ≤ padicValNat 2 n + 2 := by omega


/-- `F c = ∏_{i < c} (1 + 1/(6 i + 7))`. -/
noncomputable def F (c : ℕ) : ℝ := ∏ i ∈ range c, (1 + 1 / ((6 * i + 7 : ℕ) : ℝ))

lemma prod_le_F (S : Finset ℕ) (hS : ∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ S, (1 + 1 / (p : ℝ)) ≤ F S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [F]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ p ∈ s, 7 ≤ p ∧ p % 6 = 1 := fun p hp => hS p (mem_insert_of_mem hp)
    obtain ⟨ha7, ha6⟩ := hS a (mem_insert_self a s)
    have hcard : s.card ≤ (a - 7) / 6 := by
      have := card_le_card_of_injOn (fun p => (p - 7) / 6) (t := range ((a - 7) / 6))
        (fun p hp => by
          obtain ⟨h7, h6⟩ := hs p hp
          have := hlt p hp
          simp only [coe_range, Set.mem_Iio]
          omega)
        (fun p hp q hq h => by
          simp only at h
          obtain ⟨h7, h6⟩ := hs p hp
          obtain ⟨h7', h6'⟩ := hs q hq
          omega)
      simpa using this
    rw [prod_insert ha, card_insert_of_notMem ha, F, prod_range_succ, mul_comm]
    have hstep : (1 : ℝ) + 1 / (a : ℝ) ≤ 1 + 1 / ((6 * s.card + 7 : ℕ) : ℝ) := by
      have : ((6 * s.card + 7 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega)
      have : 1 / (a : ℝ) ≤ 1 / ((6 * s.card + 7 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) this
      linarith
    have hP : 0 ≤ ∏ p ∈ s, (1 + 1 / (p : ℝ)) := prod_nonneg fun p _ => by positivity
    calc (∏ p ∈ s, (1 + 1 / (p : ℝ))) * (1 + 1 / (a : ℝ))
        ≤ F s.card * (1 + 1 / ((6 * s.card + 7 : ℕ) : ℝ)) :=
          mul_le_mul (ih hs) hstep (by positivity) (by unfold F; positivity)
      _ = (∏ i ∈ range s.card, (1 + 1 / ((6 * i + 7 : ℕ) : ℝ))) *
            (1 + 1 / ((6 * s.card + 7 : ℕ) : ℝ)) := rfl

lemma F_mono : Monotone F := by
  apply monotone_nat_of_le_succ
  intro c
  rw [F, F, prod_range_succ]
  have hP : 0 ≤ ∏ i ∈ range c, (1 + 1 / ((6 * i + 7 : ℕ) : ℝ)) := prod_nonneg fun i _ => by positivity
  have : (1 : ℝ) ≤ 1 + 1 / ((6 * c + 7 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ 1 / ((6 * c + 7 : ℕ) : ℝ) := by positivity
    linarith
  nlinarith

theorem bound_lemma (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (h6 : 4 ≤ padicValNat 2 n) (hev : Even (padicValNat 2 n))
    (hq : ∀ q ∈ n.primeFactors.erase 2, 7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1) :
    50 ≤ padicValNat 2 n := by
  by_contra hlt
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn0⟩
  have hprod := prod_one_add_inv_eq_two hn
  rw [← Finset.mul_prod_erase _ _ h2mem, hfa] at hprod
  set a := padicValNat 2 n with ha
  -- the odd prime powers
  have hinj : Set.InjOn (fun q => q ^ n.factorization q) (n.primeFactors.erase 2 : Set ℕ) := by
    intro q hq' q' hq'' h
    simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hq' hq''
    have hp := Nat.prime_of_mem_primeFactors hq'.1
    have hp' := Nat.prime_of_mem_primeFactors hq''.1
    have he : n.factorization q ≠ 0 :=
      (hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq'.1)).ne'
    have hdq : q ∣ q' ^ n.factorization q' := by
      simp only at h
      rw [← h]
      exact dvd_pow_self q he
    exact (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hdq)
  have hT : ∏ q ∈ n.primeFactors.erase 2, (1 + ((q ^ n.factorization q : ℕ) : ℝ)⁻¹) =
      ∏ m ∈ (n.primeFactors.erase 2).image (fun q => q ^ n.factorization q),
        (1 + 1 / (m : ℝ)) := by
    rw [prod_image hinj]
    simp only [one_div]
  have hcard : ((n.primeFactors.erase 2).image (fun q => q ^ n.factorization q)).card ≤ a + 1 := by
    rw [card_image_of_injOn hinj, card_erase_of_mem h2mem]
    have := card_primeFactors_le hn
    omega
  have hbound := prod_le_F ((n.primeFactors.erase 2).image (fun q => q ^ n.factorization q))
    (fun m hm => by
      obtain ⟨q, hq', rfl⟩ := mem_image.mp hm
      exact hq q hq')
  have hFm := F_mono hcard
  have hx : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ)⁻¹ := by positivity
  have key : 2 ≤ (1 + ((2 ^ a : ℕ) : ℝ)⁻¹) * F (a + 1) := by
    rw [← hprod, hT]
    apply mul_le_mul_of_nonneg_left (hbound.trans hFm) (by linarith)
  obtain ⟨k, hk⟩ := hev
  rcases (show a = 4 ∨ a = 6 ∨ a = 8 ∨ 10 ≤ a by omega) with h | h | h | h
  · rw [h] at key
    norm_num [F, prod_range_succ] at key
  · rw [h] at key
    norm_num [F, prod_range_succ] at key
  · rw [h] at key
    norm_num [F, prod_range_succ] at key
  · have h49 : F (a + 1) ≤ F 49 := F_mono (by omega)
    have hF49 : F 49 < 19925 / 10000 := by norm_num [F, prod_range_succ]
    have h1024 : ((2 ^ a : ℕ) : ℝ)⁻¹ ≤ 1 / 1024 := by
      have h2 : (2 ^ 10 : ℕ) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
      have h2' : (1024 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast h2
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2'
    have hFpos : 0 ≤ F (a + 1) := by unfold F; positivity
    nlinarith

theorem main_lemma (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ≤ n.primeFactors.card)
    (h3 : ¬ 3 ∣ n) : 50 ≤ padicValNat 2 n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hcard := card_primeFactors_le hn
  have hbal := prod_eq_two_mul hn
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hfac : ∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q := by
    intro q hq h
    have h1 : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hbal]
      exact dvd_prod_of_mem _ hq
    have h2 : 3 ∣ 2 * n := h.trans h1
    exact h3 ((Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 3 2)).mp h2)
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn0⟩
  -- a is even
  have hev : Even (padicValNat 2 n) := by
    rcases Nat.even_or_odd (padicValNat 2 n) with h | ⟨k, hk⟩
    · exact h
    · exfalso
      apply hfac 2 h2mem
      rw [hfa, hk, pow_succ, pow_mul]
      have : (2 ^ 2) ^ k % 3 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      omega
  have hq : ∀ q ∈ n.primeFactors.erase 2,
      7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1 := by
    intro q hq'
    obtain ⟨hq2, hqm⟩ := mem_erase.mp hq'
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact h3 (Nat.dvd_of_mem_primeFactors hqm)
    have hq5 : 5 ≤ q := by
      have := hqp.two_le
      rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with h | h | h | h
      · exact absurd h hq2
      · exact absurd h hq3
      · exact absurd (h ▸ hqp) (by norm_num)
      · exact h
    have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
    have hq3' : q % 3 ≠ 0 := by
      intro h0
      rcases (Nat.dvd_prime hqp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have he : n.factorization q ≠ 0 :=
      (hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqm)).ne'
    have hmod2 : q ^ n.factorization q % 2 = 1 := by
      simp [Nat.pow_mod, hqodd]
    have hmod3 : q ^ n.factorization q % 3 = 1 := by
      have hnd := hfac q hqm
      rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h | h
      · simp [Nat.pow_mod, h]
      · rcases Nat.even_or_odd (n.factorization q) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, pow_mul, Nat.pow_mod, Nat.pow_mod q, h]
          norm_num
        · exfalso
          apply hnd
          have : q ^ n.factorization q % 3 = 2 := by
            rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod q, h]
            norm_num
          omega
    have hge : 5 ≤ q ^ n.factorization q :=
      le_trans hq5 (Nat.le_self_pow he q)
    omega
  have h4 : 4 ≤ padicValNat 2 n := by
    obtain ⟨k, hk⟩ := hev
    omega
  exact bound_lemma n hn h3 h4 hev hq

end OMA.Timo1052R7

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R1.H1 :=
  OMA.Timo1052R7.main_lemma

-- Re-run after the reduction merged upstream.
