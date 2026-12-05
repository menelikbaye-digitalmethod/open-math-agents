import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H2_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2.H3.R1.H2.R1.H2.R41.H1: Frei's lemma on unitary perfect numbers prime to 3.
-- Credit: @journeyseeker29-dotcom (Nk/Dk majorization and the lemma frei). The lemmas mem_udiv through
-- prod_eq_two_mul (the balance equation) are copied from the merged
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R41.H2.lean, which reproduces them from weed1231's merged
-- proof and the merged reduction Erdos1052.erdos_1052.R1 by adammcarter.
-- Idea: odd prime powers q of n are distinct, = 1 mod 6, so the j-th smallest is >= 7 + 6j; with
-- k <= a + 1 of them, prod (1 + 1/q) <= prod_{i<a+1} (8+6i)/(7+6i) < 2^(a+1)/(2^a+1) for 1 <= a <= 48.

namespace OMA.JsFrei

-- Membership in the set of all unitary divisors of n (n itself included).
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

-- Balance equation: for a unitary perfect n the product of (1 + p^e) over p^e || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


/-- Numerators and denominators of `∏_{i<k} (1 + 1 / (7 + 6 i))`. -/
def Nk (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (8 + 6 * i)
def Dk (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (7 + 6 * i)

lemma Dk_pos (k : ℕ) : 0 < Dk k := Finset.prod_pos fun i _ => by omega

-- A set of numbers `≡ 1 (mod 6)`, all `≥ 7` and `< m`, has at most `(m - 7) / 6` elements.
lemma card_le_of_mod6 (s : Finset ℕ) (m : ℕ) (hs : ∀ x ∈ s, x % 6 = 1 ∧ 7 ≤ x ∧ x < m)
    (hm : m % 6 = 1) (hm7 : 7 ≤ m) : 7 + 6 * s.card ≤ m := by
  have hsub : s ⊆ (Finset.range ((m - 7) / 6)).image (fun i => 7 + 6 * i) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hs x hx
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨(x - 7) / 6, by omega, by omega⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hc
  omega

-- Majorization: the `j`-th smallest element is at least `7 + 6 j`, and `1 + 1/x` decreases.
lemma major (s : Finset ℕ) : (∀ x ∈ s, x % 6 = 1 ∧ 7 ≤ x) →
    (∏ x ∈ s, (1 + x)) * Dk s.card ≤ Nk s.card * ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp [Nk, Dk]
  | insert m s hlt ih =>
    intro hs
    have hms : m ∉ s := fun h => lt_irrefl m (hlt m h)
    have hm := hs m (Finset.mem_insert_self m s)
    have hs' : ∀ x ∈ s, x % 6 = 1 ∧ 7 ≤ x := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have ih' := ih hs'
    have hcard := card_le_of_mod6 s m
      (fun x hx => ⟨(hs' x hx).1, (hs' x hx).2, hlt x hx⟩) hm.1 hm.2
    rw [Finset.prod_insert hms, Finset.prod_insert hms, Finset.card_insert_of_notMem hms]
    simp only [Nk, Dk, Finset.prod_range_succ] at ih' ⊢
    have key : (1 + m) * (7 + 6 * s.card) ≤ (8 + 6 * s.card) * m := by nlinarith
    calc (1 + m) * (∏ x ∈ s, (1 + x)) *
          ((∏ i ∈ Finset.range s.card, (7 + 6 * i)) * (7 + 6 * s.card))
        = ((∏ x ∈ s, (1 + x)) * ∏ i ∈ Finset.range s.card, (7 + 6 * i)) *
            ((1 + m) * (7 + 6 * s.card)) := by ring
      _ ≤ ((∏ i ∈ Finset.range s.card, (8 + 6 * i)) * ∏ x ∈ s, x) *
            ((8 + 6 * s.card) * m) := Nat.mul_le_mul ih' key
      _ = _ := by ring

lemma mono (k j : ℕ) (h : k ≤ j) : Nk k * Dk j ≤ Nk j * Dk k := by
  induction j, h using Nat.le_induction with
  | base => exact le_refl _
  | succ j _ ih =>
    have e1 : Nk (j + 1) = Nk j * (8 + 6 * j) := by simp [Nk, Finset.prod_range_succ]
    have e2 : Dk (j + 1) = Dk j * (7 + 6 * j) := by simp [Dk, Finset.prod_range_succ]
    rw [e1, e2]
    calc Nk k * (Dk j * (7 + 6 * j)) = (Nk k * Dk j) * (7 + 6 * j) := by ring
      _ ≤ (Nk j * Dk k) * (8 + 6 * j) := Nat.mul_le_mul ih (by omega)
      _ = _ := by ring

lemma finite_check (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 48) :
    Nk (a + 1) * (1 + 2 ^ a) < 2 ^ (a + 1) * Dk (a + 1) := by
  interval_cases a <;> simp [Nk, Dk, Finset.prod_range_succ]

-- Frei: a unitary perfect number prime to 3 has an even 2-adic exponent a ≥ 50, and all its odd
-- prime powers are ≡ 1 (mod 3).
theorem frei (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbal := prod_eq_two_mul hn
  have hpa : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hpa]
  have h3' : ∀ m, 3 ∣ 2 * m → 3 ∣ n → False := fun _ _ h => h3 h
  have hdvd3 : ∀ x, x ∣ 2 * n → 3 ∣ x → False := by
    intro x hx h3x
    exact h3 ((Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 2)) (h3x.trans hx))
  -- odd prime powers: odd, ≡ 1 (mod 3), hence ≡ 1 (mod 6) and ≥ 7
  have hq : ∀ p ∈ n.primeFactors, p ≠ 2 →
      p ^ n.factorization p % 2 = 1 ∧ p ^ n.factorization p % 3 = 1 := by
    intro p hp hp2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    refine ⟨Nat.odd_iff.mp hodd, ?_⟩
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpn
    have hne0 : (p ^ n.factorization p) % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ p := (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp this).symm
    have hne2 : (p ^ n.factorization p) % 3 ≠ 2 := by
      intro h2
      have hd : 1 + p ^ n.factorization p ∣ 2 * n := by
        rw [← hbal]; exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
      exact hdvd3 _ hd (by omega)
    omega
  have hq67 : ∀ p ∈ n.primeFactors, p ≠ 2 →
      p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p := by
    intro p hp hp2
    obtain ⟨h2, h3⟩ := hq p hp hp2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he : n.factorization p ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)).ne'
    have hge : p ≤ p ^ n.factorization p := Nat.le_self_pow he p
    have := hpp.two_le
    omega
  -- the odd part, as a set of values
  set O := n.primeFactors.erase 2 with hO
  have hOmem : ∀ p ∈ O, p ∈ n.primeFactors ∧ p ≠ 2 := fun p hp =>
    ⟨Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
  have hinj : ∀ x ∈ O, ∀ y ∈ O, x ^ n.factorization x = y ^ n.factorization y → x = y := by
    intro x hx y hy hxy
    have hxp := Nat.prime_of_mem_primeFactors (hOmem x hx).1
    have hyp := Nat.prime_of_mem_primeFactors (hOmem y hy).1
    have he : n.factorization x ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hxp hn0 (Nat.dvd_of_mem_primeFactors (hOmem x hx).1)).ne'
    have hd : x ∣ y ^ n.factorization y := hxy ▸ dvd_pow_self x he
    exact (Nat.prime_dvd_prime_iff_eq hxp hyp).mp (hxp.dvd_of_dvd_pow hd)
  set X := ∏ p ∈ O, (1 + p ^ n.factorization p) with hX
  set Y := ∏ p ∈ O, p ^ n.factorization p with hY
  set k := O.card with hk
  have hmaj : X * Dk k ≤ Nk k * Y := by
    have h := major (O.image fun p => p ^ n.factorization p) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact hq67 p (hOmem p hp).1 (hOmem p hp).2)
    rw [Finset.prod_image hinj, Finset.prod_image hinj, Finset.card_image_of_injOn hinj] at h
    exact h
  have hYodd : Y % 2 = 1 := by
    rw [hY, Finset.prod_nat_mod, Finset.prod_congr rfl (fun p hp => (hq p (hOmem p hp).1 (hOmem p hp).2).1)]
    simp
  have hYpos : 0 < Y := by omega
  have h2k : 2 ^ k ∣ X := by
    have : ∏ p ∈ O, 2 ∣ X := Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by
      have := (hq p (hOmem p hp).1 (hOmem p hp).2).1
      exact Nat.dvd_of_mod_eq_zero (by omega))
    simpa [Finset.prod_const] using this
  have hn_eq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have := Nat.factorization_prod_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this.symm
  have hcop : Nat.Coprime (2 ^ k) Y :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  by_cases h2 : 2 ∈ n.primeFactors
  · -- a ≥ 1
    obtain ⟨a, ha⟩ : ∃ a, a = n.factorization 2 := ⟨_, rfl⟩
    rw [← ha]
    have hbal' : (1 + 2 ^ a) * X = 2 ^ (a + 1) * Y := by
      have e1 := Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) h2
      have e2 := Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) h2
      rw [← hO, ← ha] at e1 e2
      rw [pow_succ, show (1 + 2 ^ a) * X = 2 * n from by rw [← hbal, ← e1]]
      rw [hn_eq, ← e2]; ring
    have hka : k ≤ a + 1 := by
      have hXd : X ∣ 2 ^ (a + 1) * Y := ⟨1 + 2 ^ a, by rw [← hbal']; ring⟩
      have := hcop.dvd_of_dvd_mul_right (h2k.trans hXd)
      exact (pow_dvd_pow_iff two_ne_zero (by simp)).mp this
    have heven : Even a := by
      by_contra hodd
      obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hodd
      have hd : 1 + 2 ^ a ∣ 2 * n := by
        rw [← hbal, ha]; exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2
      apply hdvd3 _ hd
      have h4 : 4 ^ b % 3 = 1 := by rw [Nat.pow_mod]; simp
      have : 2 ^ a = 2 * 4 ^ b := by rw [hb, pow_succ, pow_mul]; norm_num; ring
      omega
    refine ⟨heven, ?_, fun p hp hp2 => (hq p hp hp2).2⟩
    by_contra hlt
    push_neg at hlt
    have ha1 : 1 ≤ a := ha ▸ (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0
      (Nat.dvd_of_mem_primeFactors h2))
    have ha48 : a ≤ 48 := by
      obtain ⟨c, hc⟩ := heven
      omega
    have hchain : (2 ^ (a + 1) * Dk (a + 1)) * (Y * Dk k) ≤
        (Nk (a + 1) * (1 + 2 ^ a)) * (Y * Dk k) := by
      calc (2 ^ (a + 1) * Dk (a + 1)) * (Y * Dk k)
          = (2 ^ (a + 1) * Y) * Dk k * Dk (a + 1) := by ring
        _ = (1 + 2 ^ a) * (X * Dk k) * Dk (a + 1) := by rw [← hbal']; ring
        _ ≤ (1 + 2 ^ a) * (Nk k * Y) * Dk (a + 1) := by gcongr
        _ = (1 + 2 ^ a) * Y * (Nk k * Dk (a + 1)) := by ring
        _ ≤ (1 + 2 ^ a) * Y * (Nk (a + 1) * Dk k) := Nat.mul_le_mul_left _ (mono k (a + 1) hka)
        _ = _ := by ring
    have hle := Nat.le_of_mul_le_mul_right hchain (Nat.mul_pos hYpos (Dk_pos k))
    have := finite_check a ha1 ha48
    omega
  · -- n odd: impossible
    exfalso
    have hOeq : O = n.primeFactors := Finset.erase_eq_of_notMem h2
    have hbal0 : X = 2 * Y := by
      rw [hX, hY, hOeq, hbal]
      exact congrArg (2 * ·) hn_eq
    have hk1 : k ≤ 1 := by
      have hXd : X ∣ 2 ^ 1 * Y := by rw [hbal0, pow_one]
      have := hcop.dvd_of_dvd_mul_right (h2k.trans hXd)
      exact (pow_dvd_pow_iff two_ne_zero (by simp)).mp this
    have h := hmaj
    rw [hbal0] at h
    have h' : (2 * Dk k) * Y ≤ Nk k * Y := by nlinarith
    have h'' := Nat.le_of_mul_le_mul_right h' hYpos
    interval_cases k <;> simp [Nk, Dk] at h''

end OMA.JsFrei

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H2_R41.H1 := by
  intro n hn h3
  exact OMA.JsFrei.frei n hn h3
