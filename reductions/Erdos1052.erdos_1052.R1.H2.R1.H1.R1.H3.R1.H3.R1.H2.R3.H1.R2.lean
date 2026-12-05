import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3
import Mathlib

/-!
# Prime divisors of the odd exponent with two repeated primes

A prime divisor of the odd exponent congruent to 2 modulo 3 either equals
the other repeated prime or gives a nontrivial exact order there.
This yields three cases and a bound for the smaller repeated prime.
-/

-- Credit: @cfopuser

namespace OMA.TwoRepeatOrder

theorem ramified_linear {q r : ℕ} (hr : r.Prime) (hrs : r ∣ 1 + q ^ r) :
    r ∣ 1 + q ∧ orderOf (-(q : ZMod r)) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have h := (ZMod.natCast_eq_natCast_iff' (1 + q ^ r) 0 r).mpr
    (by simpa using Nat.mod_eq_zero_of_dvd hrs)
  push_cast at h
  rw [ZMod.pow_card] at h
  have hlin : r ∣ 1 + q := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hcast : ((1 + q : ℕ) : ZMod r) = ((0 : ℕ) : ZMod r) := by
      push_cast
      exact h
    simpa using (ZMod.natCast_eq_natCast_iff' (1 + q) 0 r).mp hcast
  refine ⟨hlin, orderOf_eq_one_iff.mpr ?_⟩
  rw [eq_neg_of_add_eq_zero_right h, neg_neg]

theorem mod_three_eq_one_of_prime_factors {m : ℕ} (hm : 0 < m)
    (h : ∀ l : ℕ, l.Prime → l ∣ m → l % 3 = 1) :
    m % 3 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · simp [hm1]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨k, hk⟩ := hpd
    have hkpos : 0 < k := by
      by_contra! hk0
      have he : k = 0 := by omega
      simp [he] at hk
      omega
    have hkle := Nat.mul_le_mul_right k hp.two_le
    have hklt : k < m := by omega
    have hkm : k ∣ m := by rw [hk]; exact dvd_mul_left k p
    have hpmod := h p hp ⟨k, hk⟩
    have hkmod := ih k hklt hkpos (fun l hl hlk => h l hl (hlk.trans hkm))
    rw [hk, Nat.mul_mod, hpmod, hkmod]

theorem mod_six_eq_one_of_prime_factors {m : ℕ} (hm : Odd m)
    (h : ∀ l : ℕ, l.Prime → l ∣ m → l % 3 = 1) :
    m % 6 = 1 := by
  have hm3 := mod_three_eq_one_of_prime_factors hm.pos h
  obtain ⟨k, hk⟩ := hm
  omega

section

variable {q r e : ℕ}
variable (horder : ∀ d j : ℕ, d.Prime → d % 3 = 2 → d ^ (j + 1) ∣ e →
  r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j + 1) ∧ d ^ (j + 1) ∣ r - 1))

include horder in
theorem nonramified_factor {d : ℕ} (hd : d.Prime) (hdmod : d % 3 = 2) (hde : d ∣ e) (hne : d ≠ r) :
    orderOf (-(q : ZMod r)) = d ∧ d ∣ r - 1 ∧ ¬ d ^ 2 ∣ e := by
  have hone := (horder d 0 hd hdmod (by simpa only [zero_add, pow_one] using hde)).resolve_left hne.symm
  simp only [zero_add, pow_one] at hone
  refine ⟨hone.1, hone.2, ?_⟩
  intro hs
  have htwo := (horder d 1 hd hdmod hs).resolve_left hne.symm
  have hpow : d ^ 2 = d := htwo.1.symm.trans hone.1
  nlinarith [hd.two_le]

variable (hram : r % 3 = 2 → r ∣ e → r ∣ 1 + q ^ r)

include horder hram in
theorem residue_two_prime_unique (hr : r.Prime) {d d' : ℕ}
    (hd : d.Prime) (hdmod : d % 3 = 2) (hde : d ∣ e)
    (hd' : d'.Prime) (hd'mod : d' % 3 = 2) (hd'e : d' ∣ e) : d = d' := by
  have ram : ∀ f : ℕ, f.Prime → f % 3 = 2 → f ∣ e → r % 3 = 2 → r ∣ e → f = r := by
    intro f hf hfmod hfe hrmod hre
    by_contra hfr
    have hOne := (ramified_linear hr (hram hrmod hre)).2
    have hOrd := (nonramified_factor horder hf hfmod hfe hfr).1
    have := hf.two_le
    omega
  by_cases hdR : d = r
  · subst d
    exact (ram d' hd' hd'mod hd'e hdmod hde).symm
  by_cases hd'R : d' = r
  · subst d'
    exact ram d hd hdmod hde hd'mod hd'e
  exact (nonramified_factor horder hd hdmod hde hdR).1.symm.trans
    (nonramified_factor horder hd' hd'mod hd'e hd'R).1

include horder hram in
theorem other_prime_factor_mod_three (hr : r.Prime) (h3 : ¬ 3 ∣ e)
    {d l : ℕ} (hd : d.Prime) (hdmod : d % 3 = 2) (hde : d ∣ e)
    (hl : l.Prime) (hle : l ∣ e) (hlne : l ≠ d) : l % 3 = 1 := by
  have h0 : l % 3 ≠ 0 := fun h =>
    h3 ((Nat.dvd_iff_mod_eq_zero.mpr h : 3 ∣ l).trans hle)
  have h2 : l % 3 ≠ 2 := fun h =>
    hlne (residue_two_prime_unique horder hram hr hl h hle hd hdmod hde)
  omega

include horder hram in
theorem exponent_mod_three_of_residue_two_factor (hr : r.Prime) (he0 : e ≠ 0) (h3 : ¬ 3 ∣ e)
    {d : ℕ} (hd : d.Prime) (hdmod : d % 3 = 2) (hde : d ∣ e) :
    e % 3 = (2 ^ e.factorization d) % 3 := by
  let m := e / d ^ e.factorization d
  have hes : d ^ e.factorization d * m = e := Nat.ordProj_mul_ordCompl_eq_self e d
  have hmPos : 0 < m := Nat.ordCompl_pos d he0
  have hmD : ¬ d ∣ m := Nat.not_dvd_ordCompl hd he0
  have hmE : m ∣ e := ⟨d ^ e.factorization d, by rw [mul_comm]; exact hes.symm⟩
  have hmfactors (l : ℕ) (hl : l.Prime) (hlm : l ∣ m) : l % 3 = 1 := by
    have hne : l ≠ d := fun heq => hmD (heq ▸ hlm)
    exact other_prime_factor_mod_three horder hram hr h3 hd hdmod hde hl (hlm.trans hmE) hne
  have hm3 := mod_three_eq_one_of_prime_factors hmPos hmfactors
  calc
    e % 3 = (d ^ e.factorization d * m) % 3 := congrArg (fun x : ℕ => x % 3) hes.symm
    _ = ((d ^ e.factorization d % 3) * (m % 3)) % 3 := Nat.mul_mod _ _ _
    _ = (2 ^ e.factorization d) % 3 := by
      rw [hm3, mul_one, Nat.mod_mod, Nat.pow_mod d, hdmod]

include horder hram in
theorem nonramified_exponent_mod_six (hr : r.Prime) (he : Odd e) (h3 : ¬ 3 ∣ e)
    {d : ℕ} (hd : d.Prime) (hdmod : d % 3 = 2) (hde : d ∣ e) (hne : d ≠ r) :
    e % 6 = 5 := by
  have hvpos := hd.factorization_pos_of_dvd he.pos.ne' hde
  have hno := (nonramified_factor horder hd hdmod hde hne).2.2
  have hvle : ¬ 2 ≤ e.factorization d := fun h => hno ((hd.pow_dvd_iff_le_factorization he.pos.ne').mpr h)
  have hv : e.factorization d = 1 := by omega
  have hm := exponent_mod_three_of_residue_two_factor horder hram hr he.pos.ne' h3 hd hdmod hde
  rw [hv] at hm
  norm_num at hm
  obtain ⟨k, hk⟩ := he
  omega

include horder in
theorem exponent_prime_mod_three_or_ramified_of_two_power (h3 : ¬ 3 ∣ e) (he : Odd e)
    {k : ℕ} (hrpow : r - 1 = 2 ^ k) {d : ℕ} (hd : d.Prime) (hde : d ∣ e) :
    d % 3 = 1 ∨ d = r := by
  by_cases hne : d = r
  · exact Or.inr hne
  left
  have hd0 : d % 3 ≠ 0 := fun h =>
    h3 ((Nat.dvd_iff_mod_eq_zero.mpr h : 3 ∣ d).trans hde)
  have hd2 : d % 3 ≠ 2 := by
    intro h
    have hdiv := (nonramified_factor horder hd h hde hne).2.1
    rw [hrpow] at hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow hdiv)
    rw [heq] at hde
    obtain ⟨i, hi⟩ := he
    omega
  omega

end

end OMA.TwoRepeatOrder

open scoped BigOperators

namespace OMA.TwoRepeatWeights

theorem correction_ge_one {z : ℕ} (hz : 4 < z) : 1 ≤ (((z : ℚ) + 1) / ((z : ℚ) - 2 - 2)) := by
  have hz' : (4 : ℚ) < (z : ℚ) := by exact_mod_cast hz
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

theorem correction_antitone {x y : ℕ} (hx : 4 < x) (hxy : x ≤ y) : (((y : ℚ) + 1) / ((y : ℚ) - 2 - 2)) ≤ (((x : ℚ) + 1) / ((x : ℚ) - 2 - 2)) := by
  have hx' : (4 : ℚ) < (x : ℚ) := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ (y : ℚ) := by exact_mod_cast hxy
  have he (u : ℚ) (h : 4 < u) : (u + 1) / (u - 2 - 2) = 1 + 5 / (u - 2 - 2) := by
    field_simp [show u - 2 - 2 ≠ 0 by linarith]
    ring
  rw [he _ (hx'.trans_le hxy'), he _ hx']
  have hd : (5 : ℚ) / ((y : ℚ) - 2 - 2) ≤ 5 / ((x : ℚ) - 2 - 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith

theorem pair_admissible {q r : ℕ} (hqr : q ≠ r) (hq : 128 ≤ q) (hr : 128 ≤ r)
    (hprod : (((q : ℚ) + 1) / ((q : ℚ) - 2 - 2)) * (((r : ℚ) + 1) / ((r : ℚ) - 2 - 2)) ≤ 2101 / 2097) : (let S : Finset ℕ := {q, r};
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) := by
  have hc : ({q, r} : Finset ℕ).card = 2 := by simp [hqr]
  constructor
  · intro z hz
    rw [hc]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  · rw [hc, Finset.prod_pair hqr]
    exact hprod

theorem nonadmissible_min_le {q r : ℕ} (hqr : q ≠ r) (h : ¬ (let S : Finset ℕ := {q, r};
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) :
    min q r ≤ 5248 := by
  by_contra! hMin
  have hq : 5249 ≤ q := (show 5249 ≤ min q r by omega).trans (min_le_left _ _)
  have hr : 5249 ≤ r := (show 5249 ≤ min q r by omega).trans (min_le_right _ _)
  apply h (pair_admissible hqr (by omega) (by omega) ?_)
  calc
    (((q : ℚ) + 1) / ((q : ℚ) - 2 - 2)) * (((r : ℚ) + 1) / ((r : ℚ) - 2 - 2)) ≤ (((5249 : ℚ) + 1) / ((5249 : ℚ) - 2 - 2)) * (((5249 : ℚ) + 1) / ((5249 : ℚ) - 2 - 2)) :=
      mul_le_mul (correction_antitone (by decide) hq) (correction_antitone (by decide) hr)
        (zero_le_one.trans (correction_ge_one (by omega))) (by norm_num)
    _ ≤ _ := by norm_num

private theorem prime_le_5237 {p : ℕ} (hp : p.Prime) (hle : p ≤ 5248) : p ≤ 5237 := by
  by_contra! h
  interval_cases p <;> norm_num at hp

theorem nonadmissible_prime_min_le {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (h : ¬ (let S : Finset ℕ := {q, r};
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) : min q r ≤ 5237 := by
  have hp : (min q r).Prime := by
    by_cases hle : q ≤ r
    · simpa only [min_eq_left hle] using hq
    · simpa only [min_eq_right (le_of_not_ge hle)] using hr
  exact prime_le_5237 hp (nonadmissible_min_le hqr h)

private theorem prime_ge_2633 {p : ℕ} (hp : p.Prime) (hlo : 2621 < p) : 2633 ≤ p := by
  by_contra! h
  interval_cases p <;> norm_num at hp

private theorem pair_order_bound {q r : ℕ} (hq : 2633 ≤ q) (hr : 890891 ≤ r) :
    (((q : ℚ) + 1) / ((q : ℚ) - 2 - 2)) * (((r : ℚ) + 1) / ((r : ℚ) - 2 - 2)) ≤ 2101 / 2097 := by
  calc
    _ ≤ (((2633 : ℚ) + 1) / ((2633 : ℚ) - 2 - 2)) * (((890891 : ℚ) + 1) / ((890891 : ℚ) - 2 - 2)) :=
      mul_le_mul (correction_antitone (by decide) hq) (correction_antitone (by decide) hr)
        (zero_le_one.trans (correction_ge_one (by omega))) (by norm_num)
    _ ≤ _ := by norm_num

theorem nonadmissible_prime_max_le {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (h : ¬ (let S : Finset ℕ := {q, r};
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) (hmin : 2621 < min q r) : max q r ≤ 890890 := by
  have hq' := prime_ge_2633 hq (hmin.trans_le (min_le_left _ _))
  have hr' := prime_ge_2633 hr (hmin.trans_le (min_le_right _ _))
  by_contra! hMax
  apply h (pair_admissible hqr (by omega) (by omega) ?_)
  by_cases hle : q ≤ r
  · rw [max_eq_right hle] at hMax
    exact pair_order_bound hq' (by omega)
  · rw [mul_comm]
    rw [max_eq_left (le_of_not_ge hle)] at hMax
    exact pair_order_bound hr' (by omega)

theorem nonadmissible_two_prime_cutoffs {S : Finset ℕ} {q r : ℕ} (hS : S = {q, r})
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (h : ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) :
    min q r ≤ 5237 ∧ (2621 < min q r → max q r ≤ 890890) := by
  subst S
  exact ⟨nonadmissible_prime_min_le hq hr hqr h, nonadmissible_prime_max_le hq hr hqr h⟩

end OMA.TwoRepeatWeights

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R2

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 2 →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q r, q ∈ n.primeFactors ∧ S = {q, r} ∧ q ≠ r ∧
      let e := n.factorization q
      let a := padicValNat 2 n
      q % 3 = 2 ∧ e % 2 = 1 ∧ q % 9 ≠ 8 ∧ e % 3 ≠ 0 ∧ 5 ≤ e ∧
      (q ≤ 5237 ∨ r ≤ 5237) ∧
      (2621 < min q r → max q r ≤ 890890) ∧
      (e % 6 = 5 → r % 3 = 2 ∧ r ∣ 1 + q ^ e) ∧
      (∀ d, d.Prime → d ∣ e → d % 3 = 2 → r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ a + 1 ∧ c ∈ S) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c ∈ S) ∧
      (a % 8 = 4 → 17 ∈ S) ∧ (a % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ e) % 9 = 3) ∧
      e % 6 = 1 ∧ ∀ d, d.Prime → d ∣ e → d % 3 = 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 2 →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q r, q ∈ n.primeFactors ∧ S = {q, r} ∧ q ≠ r ∧
      let e := n.factorization q
      let a := padicValNat 2 n
      q % 3 = 2 ∧ e % 2 = 1 ∧ q % 9 ≠ 8 ∧ e % 3 ≠ 0 ∧ 5 ≤ e ∧
      (q ≤ 5237 ∨ r ≤ 5237) ∧
      (2621 < min q r → max q r ≤ 890890) ∧
      (e % 6 = 5 → r % 3 = 2 ∧ r ∣ 1 + q ^ e) ∧
      (∀ d, d.Prime → d ∣ e → d % 3 = 2 → r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ a + 1 ∧ c ∈ S) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c ∈ S) ∧
      (a % 8 = 4 → 17 ∈ S) ∧ (a % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ e) % 9 = 3) ∧
      r % 3 = 2 ∧ n.factorization r % 2 = 0 ∧ r ∣ e ∧ r ∣ 1 + q ∧
      6 * r ∣ 1 + q ∧ 6 * r - 1 ≤ q ∧ r ≤ 5237 ∧ (e % 3 = (2 ^ e.factorization r) % 3) ∧
      ∀ d, d.Prime → d ∣ e → d % 3 = 1 ∨ d = r) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 2 →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q r, q ∈ n.primeFactors ∧ S = {q, r} ∧ q ≠ r ∧
      let e := n.factorization q
      let a := padicValNat 2 n
      q % 3 = 2 ∧ e % 2 = 1 ∧ q % 9 ≠ 8 ∧ e % 3 ≠ 0 ∧ 5 ≤ e ∧
      (q ≤ 5237 ∨ r ≤ 5237) ∧
      (2621 < min q r → max q r ≤ 890890) ∧
      (e % 6 = 5 → r % 3 = 2 ∧ r ∣ 1 + q ^ e) ∧
      (∀ d, d.Prime → d ∣ e → d % 3 = 2 → r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ a + 1 ∧ c ∈ S) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c ∈ S) ∧
      (a % 8 = 4 → 17 ∈ S) ∧ (a % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ e) % 9 = 3) ∧
      e % 6 = 5 ∧ r % 3 = 2 ∧ n.factorization r % 2 = 0 ∧
      r ∉ ({5, 17, 257, 65537} : Finset ℕ) ∧
      ∃ d, d.Prime ∧ d ≠ r ∧ d % 3 = 2 ∧ d ∣ e ∧ ¬ d ^ 2 ∣ e ∧
        orderOf (-(q : ZMod r)) = d ∧ d ∣ r - 1 ∧
        ∀ l, l.Prime → l ∣ e → l ≠ d → l % 3 = 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

open OMA.TwoRepeatOrder
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (q_ne_two)

private theorem six_mul_dvd_of_linear_source {q r : ℕ} (hq : Odd q) (hq3 : q % 3 = 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2) (hdiv : r ∣ 1 + q) :
    6 * r ∣ 1 + q := by
  have h6 : 6 ∣ 1 + q := by
    have hq2 := Nat.odd_iff.mp hq
    omega
  have hcop : Nat.Coprime 6 r := ((hr.coprime_iff_not_dvd).2 (by
    intro h
    rcases hr.dvd_mul.mp (show r ∣ 2 * 3 from h) with h2 | h3
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2)
    · have hre := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h3
      norm_num [hre] at hr3)).symm
  exact hcop.mul_dvd_of_dvd_of_dvd h6 hdiv

private theorem nonramified_partner_not_fermat {q r e d : ℕ}
    (horder : ∀ d j : ℕ, d.Prime → d % 3 = 2 → d ^ (j + 1) ∣ e →
      r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j + 1) ∧ d ^ (j + 1) ∣ r - 1))
    (he3 : ¬ 3 ∣ e) (he : Odd e) (hd : d.Prime) (hd3 : d % 3 = 2)
    (hde : d ∣ e) (hdne : d ≠ r) : r ∉ ({5, 17, 257, 65537} : Finset ℕ) := by
  have hn (k : ℕ) (hp : r - 1 = 2 ^ k) : False := by
    rcases exponent_prime_mod_three_or_ramified_of_two_power horder he3 he hp hd hde with h | h
    · omega
    · exact hdne h
  intro hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h
  · exact hn 2 (by rw [h]; decide)
  · exact hn 4 (by rw [h]; decide)
  · exact hn 8 (by rw [h]; decide)
  · exact hn 16 (by rw [h]; decide)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  rintro n hn S hS hsize hbad h3 ha
    ⟨q, hq, hq3, he, hq9, he3, h5, hx, hy, hu, hc, hf, h17, h65537, hpar, horder⟩ hsrc
  let e := n.factorization q
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq2 := q_ne_two ha he
  have hqS : q ∈ S := (hS q).2 ⟨hqp, hq2,
    (hqp.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩
  have herase : (S.erase q).card = 1 := by rw [Finset.card_erase_of_mem hqS, hsize]
  obtain ⟨r, hrerase⟩ := Finset.card_eq_one.mp herase
  have hrData := Finset.mem_erase.mp (show r ∈ S.erase q by rw [hrerase]; simp)
  have hrne : r ≠ q := hrData.1
  have hrS : r ∈ S := hrData.2
  have hpair : S = {q, r} := by rw [← hrerase, Finset.insert_erase hqS]
  have hrp := ((hS r).1 hrS).1
  have hr2 := ((hS r).1 hrS).2.1
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hrp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans ((hS r).1 hrS).2.2, hn.2.ne'⟩
  have hpartner (s : ℕ) (hs : s ∈ S) (hne : s ≠ q) : s = r := by
    have h : s ∈ S.erase q := Finset.mem_erase.mpr ⟨hne, hs⟩
    rw [hrerase, Finset.mem_singleton] at h
    exact h
  have hx' (hm : e % 6 = 5) : r % 3 = 2 ∧ r ∣ 1 + q ^ e := by
    obtain ⟨s, hs, hsq, hs3, hsd⟩ := hx hm
    simpa only [hpartner s hs hsq] using (show s % 3 = 2 ∧ s ∣ 1 + q ^ e from ⟨hs3, hsd⟩)
  have hy' (d : ℕ) (hd : d.Prime) (hde : d ∣ e) (hd3 : d % 3 = 2) :
      r % 3 = 2 ∧ r ∣ 1 + q ^ d := by
    obtain ⟨s, hs, hsq, hs3, hsd⟩ := hy d hd hde hd3
    simpa only [hpartner s hs hsq] using (show s % 3 = 2 ∧ s ∣ 1 + q ^ d from ⟨hs3, hsd⟩)
  have hram (hm : r % 3 = 2) (hdv : r ∣ e) : r ∣ 1 + q ^ r := (hy' r hrp hdv hm).2
  have horder' := horder r hrS hrne
  have hrEven (hm : r % 3 = 2) : n.factorization r % 2 = 0 := by
    have hnot : n.factorization r % 2 ≠ 1 := fun h => hrne (hu r hrpf hm h)
    omega
  have hc' : ∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ c ∈ S := by
    obtain ⟨c, hcp, hc3, hcd, hcq | hcm⟩ := hc
    · exact ⟨c, hcp, hc3, hcd, hcq.symm ▸ hqS⟩
    · exact ⟨c, hcp, hc3, hcd, hcm⟩
  have hf' (c : ℕ) (hcp : c.Prime) (hc3 : c % 3 = 2)
      (hcd : c ∣ 2 ^ padicValNat 2 n + 1) : c ∈ S := by
    rcases hf c hcp hc3 hcd with hcq | hcm
    · exact hcq.symm ▸ hqS
    · exact hcm
  have hmin := OMA.TwoRepeatWeights.nonadmissible_two_prime_cutoffs hpair hqp hrp hrne.symm hbad
  have hsmall : q ≤ 5237 ∨ r ≤ 5237 := by
    by_cases hqr : q ≤ r
    · exact Or.inl (by simpa only [min_eq_left hqr] using hmin.1)
    · exact Or.inr (by simpa only [min_eq_right (le_of_not_ge hqr)] using hmin.1)
  have hod : Odd e := Nat.odd_iff.mpr he
  have he3' : ¬ 3 ∣ e := fun h => he3 (Nat.mod_eq_zero_of_dvd h)
  by_cases hex : ∃ d, d.Prime ∧ d % 3 = 2 ∧ d ∣ e
  · obtain ⟨d, hd, hd3, hde⟩ := hex
    have hr3 := (hy' d hd hde hd3).1
    have hother (l : ℕ) (hl : l.Prime) (hle : l ∣ e) (hlne : l ≠ d) : l % 3 = 1 :=
      other_prime_factor_mod_three horder' hram hrp he3' hd hd3 hde hl hle hlne
    by_cases hdr : d = r
    · subst d
      have hlin := (ramified_linear hrp (hram hr3 hde)).1
      have h6 := six_mul_dvd_of_linear_source (hqp.eq_two_or_odd'.resolve_left hq2)
        hq3 hrp hr2 hr3 hlin
      have hbound := Nat.le_of_dvd (by omega : 0 < 1 + q) h6
      have hrlo := hrp.two_le
      have hrSmall : r ≤ 5237 := by omega
      have heMod := exponent_mod_three_of_residue_two_factor horder' hram hrp hod.pos.ne' he3' hd hd3 hde
      have hall (l : ℕ) (hl : l.Prime) (hle : l ∣ e) : l % 3 = 1 ∨ l = r := by
        by_cases h : l = r
        · exact Or.inr h
        · exact Or.inl (hother l hl hle h)
      apply (hB n hn S hS hsize hbad h3 ha ?_ hsrc).trans
        ((le_max_left B C).trans (le_max_right A (max B C)))
      exact ⟨q, r, hq, hpair, hrne.symm, hq3, he, hq9, he3, h5, hsmall, hmin.2, hx', hy', hu,
        hc', hf', h17, h65537, hpar, hr3, hrEven hr3, hde, hlin, h6, by omega, hrSmall, heMod, hall⟩
    · obtain ⟨ho, hdrdiv, hnSq⟩ := nonramified_factor horder' hd hd3 hde hdr
      have he6 := nonramified_exponent_mod_six horder' hram hrp hod he3' hd hd3 hde hdr
      have hnoF := nonramified_partner_not_fermat horder' he3' hod hd hd3 hde hdr
      apply (hC n hn S hS hsize hbad h3 ha ?_ hsrc).trans
        ((le_max_right B C).trans (le_max_right A (max B C)))
      exact ⟨q, r, hq, hpair, hrne.symm, hq3, he, hq9, he3, h5, hsmall, hmin.2, hx', hy', hu,
        hc', hf', h17, h65537, hpar, he6, hr3, hrEven hr3, hnoF,
        d, hd, hdr, hd3, hde, hnSq, ho, hdrdiv, hother⟩
  · have hall (l : ℕ) (hl : l.Prime) (hle : l ∣ e) : l % 3 = 1 := by
      have hnot0 : l % 3 ≠ 0 := fun h => he3' ((Nat.dvd_iff_mod_eq_zero.2 h).trans hle)
      have hnot2 : l % 3 ≠ 2 := fun h => hex ⟨l, hl, h, hle⟩
      omega
    have he6 := mod_six_eq_one_of_prime_factors hod hall
    apply (hA n hn S hS hsize hbad h3 ha ?_ hsrc).trans (le_max_left A (max B C))
    exact ⟨q, r, hq, hpair, hrne.symm, hq3, he, hq9, he3, h5, hsmall, hmin.2, hx', hy', hu,
      hc', hf', h17, h65537, hpar, he6, hall⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R2
