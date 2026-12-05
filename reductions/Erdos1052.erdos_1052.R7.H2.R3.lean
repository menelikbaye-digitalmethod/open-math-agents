import OMAReductions.R_Erdos1052_erdos_1052_R7
import Mathlib

/-!
# Structural Parity-and-Squarefree Trichotomy for Unitary Perfect Numbers (`ω(n) ≥ 5`)

Reduces `Erdos1052.erdos_1052.R7.H2` (finiteness of unitary perfect numbers with at least five
distinct prime factors) by establishing unconditionally:

1. **Unitary divisor product identity, exact 2-adic conservation, and odd-part factorization**:
   every unitary perfect `n` satisfies `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`,
   `2 ∣ n`, `∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1`,
   `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`, and `1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2`.
   When `5 ≤ n.primeFactors.card`, this forces `4 ≤ (n.primeFactors.erase 2).card` and `3 ≤ n.factorization 2`.
2. **Unconditional finiteness for bounded `v_2(n)`**:
   via Egyptian-fraction finiteness for `∏ q ∈ T, (1 + 1 / q) = 2`, any uniform upper bound
   `n.factorization 2 ≤ A` on a family of unitary perfect numbers implies finiteness of that family.
3. **Squarefree and repeated-prime exponent-parity trichotomy on the odd part `m = n / 2 ^ v_2(n)`**:
   - `H1` (odd-squarefree regime): `Squarefree m`, forcing `Squarefree (1 + 2 ^ a)`, `4 ≤ a`,
     `n.factorization p = 1` for all odd `p ∣ n`, and `(1 + 2 ^ a) * ∏ (1 + p) = 2 ^ (a + 1) * ∏ p`.
   - `H2` (even-power repeated odd primes): `¬ Squarefree m` and every repeated odd prime `p`
     (`2 ≤ v_p(n)`) has `Even (v_p(n))`, forcing `(1 + p ^ v_p(n)) % 8 = 2`, `v_2(1 + p ^ v_p(n)) = 1`,
     and an odd cofactor `(1 + p ^ v_p(n)) / 2 ≥ 5` dividing `m` and coprime to `p`.
   - `H3` (odd-cube repeated odd prime): some odd prime `q ∣ n` has odd exponent `e ≥ 3`,
     forcing `1 + q ∣ 1 + q ^ e ∣ 2 * n` together with an odd algebraic cofactor
     `C = (1 + q ^ e) / (1 + q) > 1` dividing `m` and coprime to `q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R7_H2_R3

open Finset
open scoped BigOperators

/-- Odd-squarefree unitary perfect numbers with at least five distinct prime factors:
`v_2(n) ≥ 4`, `1 + 2 ^ v_2(n)` is squarefree and divides the odd part `n / 2 ^ v_2(n)`,
every odd prime divides `n` to the first power, and `v_2(n)` is uniformly bounded. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card →
    4 ≤ n.factorization 2 →
    4 ≤ (n.primeFactors.erase 2).card →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    Squarefree (n / 2 ^ n.factorization 2) →
    Squarefree (1 + 2 ^ n.factorization 2) →
    1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1) →
    (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p) =
      2 ^ (n.factorization 2 + 1) * ∏ p ∈ n.primeFactors.erase 2, p →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p).factorization 2 = n.factorization 2 + 1 →
    n.factorization 2 ≤ A₁

/-- Non-squarefree odd-part unitary perfect numbers whose repeated odd primes all have even
exponents: every repeated odd prime `p` has `(1 + p ^ e) % 8 = 2`, `v_2(1 + p ^ e) = 1`, and an
odd divisor `(1 + p ^ e) / 2 ≥ 5` of the odd part coprime to `p`, with `v_2(n)` uniformly bounded. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card →
    3 ≤ n.factorization 2 →
    4 ≤ (n.primeFactors.erase 2).card →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    ¬ Squarefree (n / 2 ^ n.factorization 2) →
    1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 →
    (∃ q ∈ n.primeFactors.erase 2, 2 ≤ n.factorization q ∧ Even (n.factorization q)) →
    (∀ p ∈ n.primeFactors.erase 2, 2 ≤ n.factorization p →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2 ∧
      (1 + p ^ n.factorization p).factorization 2 = 1 ∧
      5 ≤ (1 + p ^ n.factorization p) / 2 ∧
      Odd ((1 + p ^ n.factorization p) / 2) ∧
      (1 + p ^ n.factorization p) / 2 ∣ n / 2 ^ n.factorization 2 ∧
      Nat.Coprime ((1 + p ^ n.factorization p) / 2) p) →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 →
    n.factorization 2 ≤ A₂

/-- Non-squarefree odd-part unitary perfect numbers possessing an odd prime `q` with odd exponent
`e ≥ 3`: forces `1 + q ∣ 1 + q ^ e ∣ 2 * n` and a nontrivial odd cofactor `(1 + q ^ e) / (1 + q)`
dividing the odd part and coprime to `q`, with `v_2(n)` uniformly bounded. -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ≤ n.primeFactors.card →
    3 ≤ n.factorization 2 →
    4 ≤ (n.primeFactors.erase 2).card →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    ¬ Squarefree (n / 2 ^ n.factorization 2) →
    1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 →
    (∃ q ∈ n.primeFactors.erase 2,
      3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      1 + q ∣ 1 + q ^ n.factorization q ∧
      1 + q ∣ 2 * n ∧
      1 < (1 + q ^ n.factorization q) / (1 + q) ∧
      Odd ((1 + q ^ n.factorization q) / (1 + q)) ∧
      (1 + q ^ n.factorization q) / (1 + q) ∣ n / 2 ^ n.factorization 2 ∧
      Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q) →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 →
    n.factorization 2 ≤ A₃

/- ### Section 1: Unitary divisor product identity and exact 2-adic conservation -/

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
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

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

lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

lemma prod_unitary_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := hn
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

lemma two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∣ n := by
  have hprod := prod_unitary_eq_two_mul hn
  have hpos := hn.2
  by_contra h2
  have hnot2 : 2 ∉ n.primeFactors := fun hm => h2 (Nat.dvd_of_mem_primeFactors hm)
  have hcard : n.primeFactors.card ≤ 1 := by
    have hfac := congrArg (fun m => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd h2, add_zero] at hfac
    have hle : ∑ _p ∈ n.primeFactors, 1 ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun he => hnot2 (he ▸ hp)
      obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
    simpa [hfac] using hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hpe : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hn1 : n = 1 := by
      have hself := prod_primeFactors_pow_self hpos.ne'
      rw [hpe, Finset.prod_empty] at hself
      exact hself.symm
    rw [hpe, Finset.prod_empty, hn1] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpe : p ^ n.factorization p = n := by
      have hself := prod_primeFactors_pow_self hpos.ne'
      rw [hp, Finset.prod_singleton] at hself
      exact hself
    rw [hp, Finset.prod_singleton, hpe] at hprod
    have hge2 : 2 ≤ n := by
      have hpm : p ∈ n.primeFactors := by rw [hp]; simp
      have := (Nat.prime_of_mem_primeFactors hpm).two_le
      have := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hpm)
      omega
    omega

lemma sum_v2_odd_eq_a_add_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  have h2dvd := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have ha1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp h2dvd
  have h2pow_even : Even (2 ^ n.factorization 2) := even_two.pow_of_ne_zero (by omega)
  have hnot2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨k, hk⟩ := h2pow_even
    omega
  have hv2_zero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot2
  have hprod := prod_unitary_eq_two_mul hn
  have hfac := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase _ (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem,
    hv2_zero, zero_add] at hfac
  omega

lemma card_odd_le_a_add_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hsum := sum_v2_odd_eq_a_add_one hn
  have hle : ∑ _p ∈ n.primeFactors.erase 2, 1 ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  simpa [hsum] using hle

/- ### Section 2: Odd-part factorization, divisibility, and squarefreeness -/

lemma two_pow_v2_dvd (n : ℕ) : 2 ^ n.factorization 2 ∣ n :=
  Nat.ordProj_dvd n 2

lemma oddPart_mul_self (n : ℕ) :
    2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
  Nat.mul_div_cancel' (two_pow_v2_dvd n)

lemma oddPart_eq_prod {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n) :
    n / 2 ^ n.factorization 2 = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩
  have hself := prod_primeFactors_pow_self hn
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem] at hself
  have hmul : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) =
      2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    rw [oddPart_mul_self, hself]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

lemma oddPart_ne_zero {n : ℕ} (hn : n ≠ 0) : n / 2 ^ n.factorization 2 ≠ 0 := by
  have hdvd := two_pow_v2_dvd n
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (by positivity)).ne'

lemma factorization_oddPart {n : ℕ} (p : ℕ) :
    (n / 2 ^ n.factorization 2).factorization p = if p = 2 then 0 else n.factorization p := by
  rw [Nat.factorization_div (two_pow_v2_dvd n), Finsupp.tsub_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_apply]
  by_cases hp : p = 2
  · subst hp; simp
  · rw [if_neg (Ne.symm hp), if_neg hp]; simp

lemma odd_dvd_oddPart_of_dvd_two_mul {n d : ℕ} (hd : d ∣ 2 * n) (hodd : Odd d) :
    d ∣ n / 2 ^ n.factorization 2 := by
  have hmul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, oddPart_mul_self]
  rw [hmul] at hd
  have hcop : Nat.Coprime d (2 ^ (n.factorization 2 + 1)) :=
    (Nat.coprime_two_right.mpr hodd).pow_right _
  exact hcop.dvd_of_dvd_mul_left hd

lemma one_add_two_pow_dvd_oddPart {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 := by
  have h2dvd := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have ha1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp h2dvd
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← prod_unitary_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h2mem
  have hodd : Odd (1 + 2 ^ n.factorization 2) := by
    have h2e : Even (2 ^ n.factorization 2) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨k, hk⟩ := h2e
    exact ⟨k, by omega⟩
  exact odd_dvd_oddPart_of_dvd_two_mul hdvd hodd

lemma oddPart_unitary_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hprod := prod_unitary_eq_two_mul hn
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hprod
  rw [hprod, pow_succ', mul_assoc, oddPart_mul_self]

lemma squarefree_oddPart_iff {n : ℕ} (hn : n ≠ 0) :
    Squarefree (n / 2 ^ n.factorization 2) ↔
      ∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 := by
  set m := n / 2 ^ n.factorization 2
  have hm0 : m ≠ 0 := oddPart_ne_zero hn
  constructor
  · intro hsq p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hge1 : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm))
    by_contra hne1
    have hge2 : 2 ≤ m.factorization p := by
      rw [factorization_oddPart, if_neg hp2]
      omega
    have hdvd : p * p ∣ m := by
      rw [← sq]
      exact (hpp.pow_dvd_iff_le_factorization hm0).mpr hge2
    have hu : IsUnit p := hsq p hdvd
    rw [Nat.isUnit_iff] at hu
    exact hpp.ne_one hu
  · intro hall d hdvd
    rw [Nat.isUnit_iff]
    by_contra hd1
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hm0 (zero_dvd_iff.mp (by simpa using hdvd))
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    have hpp_dvd : p ^ 2 ∣ m := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul hpd hpd) hdvd
    have hge2 : 2 ≤ m.factorization p :=
      (hpp.pow_dvd_iff_le_factorization hm0).mp hpp_dvd
    rw [factorization_oddPart] at hge2
    by_cases hp2 : p = 2
    · rw [if_pos hp2] at hge2; omega
    · rw [if_neg hp2] at hge2
      have hpm : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, (hpp.dvd_iff_one_le_factorization hn).mpr (by omega), hn⟩
      have he1 := hall p (Finset.mem_erase.mpr ⟨hp2, hpm⟩)
      omega

lemma four_le_v2_of_squarefree_oddPart {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcard5 : 5 ≤ n.primeFactors.card)
    (hsq : Squarefree (n / 2 ^ n.factorization 2)) :
    4 ≤ n.factorization 2 := by
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hcard_eq : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h2mem
  have hodd_le := card_odd_le_a_add_one hn
  have ha3 : 3 ≤ n.factorization 2 := by omega
  by_contra hlt
  have ha_eq : n.factorization 2 = 3 := by omega
  have hdvd9 : 3 * 3 ∣ n / 2 ^ n.factorization 2 := by
    have h1 := one_add_two_pow_dvd_oddPart hn
    have h9 : 1 + 2 ^ n.factorization 2 = 3 * 3 := by rw [ha_eq]; norm_num
    rwa [h9] at h1
  have hu3 : IsUnit (3 : ℕ) := hsq 3 hdvd9
  rw [Nat.isUnit_iff] at hu3
  omega

/- ### Section 3: Even-exponent and odd-exponent algebraic cofactors -/

lemma coprime_one_add_pow_self {p e : ℕ} (he : 1 ≤ e) :
    Nat.Coprime (1 + p ^ e) p := by
  refine Nat.coprime_of_dvd fun r hr h1 h2 => ?_
  have hrp : r ∣ p ^ e := dvd_trans h2 (dvd_pow_self p (by omega))
  have hr1 : r ∣ 1 := (Nat.dvd_add_left hrp).mp h1
  exact hr.not_dvd_one hr1

lemma one_add_even_pow_mod_eight {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hsq : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self t
    omega
  have hpow : ∀ k : ℕ, (2 * t + 1) ^ (2 * k) % 8 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma even_pow_cofactor_props {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors.erase 2) (hge2 : 2 ≤ n.factorization p)
    (hev : Even (n.factorization p)) :
    (1 + p ^ n.factorization p) % 8 = 2 ∧
    (1 + p ^ n.factorization p).factorization 2 = 1 ∧
    5 ≤ (1 + p ^ n.factorization p) / 2 ∧
    Odd ((1 + p ^ n.factorization p) / 2) ∧
    (1 + p ^ n.factorization p) / 2 ∣ n / 2 ^ n.factorization 2 ∧
    Nat.Coprime ((1 + p ^ n.factorization p) / 2) p := by
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  have hmod8 : (1 + p ^ n.factorization p) % 8 = 2 :=
    one_add_even_pow_mod_eight (hpp.odd_of_ne_two hp2) hev
  set k := (1 + p ^ n.factorization p) / 2
  have hk_eq : 1 + p ^ n.factorization p = 2 * k := by omega
  have hk_odd : Odd k := ⟨k / 2, by omega⟩
  have hk_ne0 : k ≠ 0 := by omega
  have hk_not2 : ¬ 2 ∣ k := by omega
  have hv2 : (1 + p ^ n.factorization p).factorization 2 = 1 := by
    rw [hk_eq, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hk_ne0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hk_not2, add_zero]
  have hge9 : 9 ≤ p ^ n.factorization p := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) hge2
  have hk_ge5 : 5 ≤ k := by omega
  have hdvd_prod : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_unitary_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hpm
  have hk_dvd_1 : k ∣ 1 + p ^ n.factorization p := ⟨2, by omega⟩
  have hk_dvd_odd : k ∣ n / 2 ^ n.factorization 2 :=
    odd_dvd_oddPart_of_dvd_two_mul (dvd_trans hk_dvd_1 hdvd_prod) hk_odd
  have hk_cop : Nat.Coprime k p :=
    (coprime_one_add_pow_self (by omega)).coprime_dvd_left hk_dvd_1
  exact ⟨hmod8, hv2, hk_ge5, hk_odd, hk_dvd_odd, hk_cop⟩

lemma odd_pow_cofactor_exists {q : ℕ} (hq : Odd q) :
    ∀ k : ℕ, ∃ c : ℕ, 1 + q ^ (2 * k + 1) = (1 + q) * c ∧ Odd c := by
  intro k
  induction k with
  | zero =>
    exact ⟨1, by simp, ⟨0, rfl⟩⟩
  | succ j ih =>
    obtain ⟨c, hc_eq, hc_odd⟩ := ih
    obtain ⟨t, ht⟩ := hq
    obtain ⟨s, hs⟩ := hc_odd
    have hq1 : 1 ≤ q := by omega
    have hc1 : 1 ≤ c := by omega
    have hq_sq : q ^ 2 ≥ q := by nlinarith
    have hq_le : q ≤ q ^ 2 * c := by nlinarith
    have hle : q - 1 ≤ q ^ 2 * c := by omega
    refine ⟨q ^ 2 * c - (q - 1), ?_, ?_⟩
    · have h1 : (1 + q) * (q ^ 2 * c - (q - 1)) + (1 + q) * (q - 1) = (1 + q) * (q ^ 2 * c) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h2 : (1 + q) * (q - 1) + 1 = q ^ 2 := by
        zify [hq1]
        ring
      have h3 : (1 + q) * (q ^ 2 * c) = q ^ 2 * (1 + q ^ (2 * j + 1)) := by
        rw [hc_eq]; ring
      have h4 : q ^ 2 * (1 + q ^ (2 * j + 1)) =
          (1 + q ^ (2 * (j + 1) + 1)) + (1 + q) * (q - 1) := by
        have hpow : q ^ (2 * (j + 1) + 1) = q ^ 2 * q ^ (2 * j + 1) := by
          rw [show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by omega, pow_add]
        rw [hpow]
        have : q ^ 2 * (1 + q ^ (2 * j + 1)) = q ^ 2 + q ^ 2 * q ^ (2 * j + 1) := by ring
        rw [this]
        omega
      omega
    · have hq2_odd : Odd (q ^ 2) := ⟨2 * t ^ 2 + 2 * t, by rw [ht]; ring⟩
      obtain ⟨u, hu⟩ := hq2_odd.mul ⟨s, hs⟩
      refine ⟨u - t, ?_⟩
      omega

lemma odd_pow_cofactor_props {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors.erase 2) (hge3 : 3 ≤ n.factorization q)
    (hodd_e : Odd (n.factorization q)) :
    1 + q ∣ 1 + q ^ n.factorization q ∧
    1 + q ∣ 2 * n ∧
    1 < (1 + q ^ n.factorization q) / (1 + q) ∧
    Odd ((1 + q ^ n.factorization q) / (1 + q)) ∧
    (1 + q ^ n.factorization q) / (1 + q) ∣ n / 2 ^ n.factorization 2 ∧
    Nat.Coprime ((1 + q ^ n.factorization q) / (1 + q)) q := by
  have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
  have hqm : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  obtain ⟨k, hk⟩ := hodd_e
  obtain ⟨c, hc_eq, hc_odd⟩ := odd_pow_cofactor_exists (hqp.odd_of_ne_two hq2) k
  rw [← hk] at hc_eq
  have hdvd_self : 1 + q ∣ 1 + q ^ n.factorization q := ⟨c, hc_eq⟩
  have hdiv_eq : (1 + q ^ n.factorization q) / (1 + q) = c := by
    rw [hc_eq, Nat.mul_div_cancel_left c (by omega)]
  have hdvd_prod : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← prod_unitary_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hqm
  have hdvd_2n : 1 + q ∣ 2 * n := dvd_trans hdvd_self hdvd_prod
  have hq_lt : q < q ^ n.factorization q := by
    have hq3_le : q ^ 3 ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) hge3
    have hq_sq : 9 ≤ q * q := by nlinarith
    have hq_cube : q ^ 3 = q * (q * q) := by ring
    nlinarith
  have hc_gt1 : 1 < c := by
    by_contra hle1
    have hc_le1 : c ≤ 1 := by omega
    have : (1 + q) * c ≤ (1 + q) * 1 := Nat.mul_le_mul_left (1 + q) hc_le1
    omega
  have hc_dvd_1 : c ∣ 1 + q ^ n.factorization q := ⟨1 + q, by rw [hc_eq, mul_comm]⟩
  have hc_dvd_odd : c ∣ n / 2 ^ n.factorization 2 :=
    odd_dvd_oddPart_of_dvd_two_mul (dvd_trans hc_dvd_1 hdvd_prod) hc_odd
  have hc_cop : Nat.Coprime c q :=
    (coprime_one_add_pow_self (by omega)).coprime_dvd_left hc_dvd_1
  rw [hdiv_eq]
  exact ⟨hdvd_self, hdvd_2n, hc_gt1, hc_odd, hc_dvd_odd, hc_cop⟩

/- ### Section 4: Unconditional finiteness for bounded `v_2(n)` -/

lemma finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => ?_)
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q _ => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

lemma finite_of_primeFactors_card (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  have hfin := (finite_finsets_prod_one_add_inv k 2).image (fun T : Finset ℕ => ∏ q ∈ T, q)
  refine hfin.subset ?_
  rintro n ⟨hn, hcard⟩
  have hpos := hn.2
  have hprod := prod_unitary_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  set f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hinj : Set.InjOn f (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpe : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
    have hdvd : p ∣ q ^ n.factorization q := by
      change p ∣ f q
      rw [← hpq]
      exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hdvd)
  refine ⟨n.primeFactors.image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  · rw [Finset.prod_image (fun p hp q hq h => hinj hp hq h)]
    have hreal : (∏ p ∈ n.primeFactors, (1 + (f p : ℝ))) =
        2 * (∏ p ∈ n.primeFactors, (f p : ℝ)) := by
      have hcast : ((∏ p ∈ n.primeFactors, (1 + f p) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
        exact_mod_cast hprod
      rw [Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat] at hcast
      conv_rhs at hcast => rw [← hself, Nat.cast_prod]
      simpa [f] using hcast
    have hden : (∏ p ∈ n.primeFactors, (f p : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by
        exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hdiv : (∏ p ∈ n.primeFactors, (1 + (f p : ℝ)⁻¹)) *
        (∏ p ∈ n.primeFactors, (f p : ℝ)) = ∏ p ∈ n.primeFactors, (1 + (f p : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hfp : (f p : ℝ) ≠ 0 := by
        exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hfp]
      ring
    exact mul_right_cancel₀ hden (hdiv.trans hreal)
  · dsimp only
    rw [Finset.prod_image (fun p hp q hq h => hinj hp hq h)]
    exact hself

lemma finite_of_v2_le (B : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 ≤ B}.Finite := by
  have hfin : (⋃ k ∈ Finset.range (B + 3),
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_of_primeFactors_card k
  refine hfin.subset ?_
  rintro n ⟨hn, hle⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hcard_eq : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h2mem
  have hodd := card_odd_le_a_add_one hn
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨n.primeFactors.card, by omega, hn, rfl⟩

/- ### Section 5: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R7.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine (finite_of_v2_le (max A1 (max A2 A3))).subset ?_
  rintro n ⟨hn, hcard5⟩
  refine ⟨hn, ?_⟩
  have h2dvd := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hcard_eq : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h2mem
  have hodd_ge4 : 4 ≤ (n.primeFactors.erase 2).card := by omega
  have hodd_le := card_odd_le_a_add_one hn
  have ha3 : 3 ≤ n.factorization 2 := by omega
  have hdvd_odd := one_add_two_pow_dvd_oddPart hn
  have hv2_sum := sum_v2_odd_eq_a_add_one hn
  by_cases hsq : Squarefree (n / 2 ^ n.factorization 2)
  · have ha4 := four_le_v2_of_squarefree_oddPart hn hcard5 hsq
    have hsq_2a : Squarefree (1 + 2 ^ n.factorization 2) :=
      hsq.squarefree_of_dvd hdvd_odd
    have hall1 := (squarefree_oddPart_iff hn.2.ne').mp hsq
    have hprod_sq :
        (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p) =
          2 ^ (n.factorization 2 + 1) * ∏ p ∈ n.primeFactors.erase 2, p := by
      have h1 := oddPart_unitary_eq hn
      rw [oddPart_eq_prod hn.2.ne' h2dvd] at h1
      have hL : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors.erase 2, (1 + p) :=
        Finset.prod_congr rfl fun p hp => by rw [hall1 p hp, pow_one]
      have hR : ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
          ∏ p ∈ n.primeFactors.erase 2, p :=
        Finset.prod_congr rfl fun p hp => by rw [hall1 p hp, pow_one]
      rw [hL, hR] at h1
      exact h1
    have hv2_sq :
        ∑ p ∈ n.primeFactors.erase 2, (1 + p).factorization 2 = n.factorization 2 + 1 := by
      have hS : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
          ∑ p ∈ n.primeFactors.erase 2, (1 + p).factorization 2 :=
        Finset.sum_congr rfl fun p hp => by rw [hall1 p hp, pow_one]
      rw [← hS]
      exact hv2_sum
    exact (hA1 n hn hcard5 ha4 hodd_ge4 hodd_le hsq hsq_2a hdvd_odd hall1 hprod_sq hv2_sq).trans
      (le_max_left A1 (max A2 A3))
  · have hex_rep : ∃ q ∈ n.primeFactors.erase 2, 2 ≤ n.factorization q := by
      have hnot := mt (squarefree_oddPart_iff hn.2.ne').mpr hsq
      push Not at hnot
      obtain ⟨q, hq, hne1⟩ := hnot
      have hq1 : 1 ≤ n.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact (Finset.mem_erase.mp hq).2))
      exact ⟨q, hq, by omega⟩
    by_cases hodd_rep : ∃ q ∈ n.primeFactors.erase 2, 3 ≤ n.factorization q ∧ Odd (n.factorization q)
    · obtain ⟨q, hq, hge3, hodd_e⟩ := hodd_rep
      obtain ⟨hd1, hd2, hgt1, hc_odd, hc_dvd, hc_cop⟩ := odd_pow_cofactor_props hn hq hge3 hodd_e
      have h3 := hA3 n hn hcard5 ha3 hodd_ge4 hodd_le hsq hdvd_odd
        ⟨q, hq, hge3, hodd_e, hd1, hd2, hgt1, hc_odd, hc_dvd, hc_cop⟩ hv2_sum
      exact h3.trans (le_trans (le_max_right A2 A3) (le_max_right A1 (max A2 A3)))
    · have hall_even : ∀ p ∈ n.primeFactors.erase 2, 2 ≤ n.factorization p →
          Even (n.factorization p) := by
        intro p hp hge2
        by_contra hnot_ev
        have hodd_p : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hnot_ev
        have hge3 : 3 ≤ n.factorization p := by
          obtain ⟨k, hk⟩ := hodd_p
          omega
        exact hodd_rep ⟨p, hp, hge3, hodd_p⟩
      obtain ⟨q, hq, hq2⟩ := hex_rep
      have hex_ev : ∃ q ∈ n.primeFactors.erase 2, 2 ≤ n.factorization q ∧ Even (n.factorization q) :=
        ⟨q, hq, hq2, hall_even q hq hq2⟩
      have hall_props : ∀ p ∈ n.primeFactors.erase 2, 2 ≤ n.factorization p →
          Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2 ∧
          (1 + p ^ n.factorization p).factorization 2 = 1 ∧
          5 ≤ (1 + p ^ n.factorization p) / 2 ∧
          Odd ((1 + p ^ n.factorization p) / 2) ∧
          (1 + p ^ n.factorization p) / 2 ∣ n / 2 ^ n.factorization 2 ∧
          Nat.Coprime ((1 + p ^ n.factorization p) / 2) p := by
        intro p hp hge2
        have hev := hall_even p hp hge2
        obtain ⟨h8, hv2, h5, hodd, hdvd, hcop⟩ := even_pow_cofactor_props hn hp hge2 hev
        exact ⟨hev, h8, hv2, h5, hodd, hdvd, hcop⟩
      have h2 := hA2 n hn hcard5 ha3 hodd_ge4 hodd_le hsq hdvd_odd hex_ev hall_props hv2_sum
      exact h2.trans (le_trans (le_max_left A2 A3) (le_max_right A1 (max A2 A3)))

end OMA.R_Erdos1052_erdos_1052_R7_H2_R3
