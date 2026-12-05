import OMAReductions.R_Erdos1052_erdos_1052_R10
import Mathlib

/-!
# 3-Adic and 2-Adic-Parity Trichotomy with Sharp Prime-Count Floors (`R10.H2.R1`)

Reduces `Erdos1052.erdos_1052.R10.H2` (finiteness of unitary perfect numbers with
`5 ≤ padicValNat 2 n`) by establishing unconditionally:

1. **Unitary divisor product identity, exact 2-adic conservation, and Fermat-seed divisibility**:
   every unitary perfect `n` has `2 ∣ n`, `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`,
   `∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = padicValNat 2 n + 1`,
   `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`, and
   `1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n`.
2. **Unconditional prime-count floor `4 ≤ ω_odd(n)` for `5 ≤ v_2(n)`**:
   via the distinct-odd-prime product inequality `(33/32) * (4/3) * (6/5) * (8/7) = 66/35 < 2`,
   every unitary perfect `n` with `5 ≤ padicValNat 2 n` has at least `4` odd prime factors
   (at least `5` distinct prime factors in total).
3. **Unconditional Frei 3-coprime rigidity and sharp `6 ≤ ω_odd(n)` floor**:
   when `¬ 3 ∣ n` and `5 ≤ padicValNat 2 n`, we prove `Even (padicValNat 2 n)`, `6 ≤ padicValNat 2 n`,
   `p ^ n.factorization p % 6 = 1` and `7 ≤ p ^ n.factorization p` for every odd prime `p ∣ n`,
   even exponents for all `p ≡ 2 (mod 3)`, `p ≡ 1 (mod 6)` for all simple odd primes, and
   `6 ≤ (n.primeFactors.erase 2).card` via `(65/64) * (8/7)^5 = 33280/16807 < 2`.
4. **Unconditional finiteness for bounded `padicValNat 2 n`**:
   via Egyptian-fraction finiteness for `∏ q ∈ T, (1 + 1 / q) = 2`, reducing finiteness of each
   branch to a uniform upper bound `padicValNat 2 n ≤ A`.

This partitions `{n | IsUnitaryPerfect n ∧ 5 ≤ padicValNat 2 n}` into three disjoint regimes:
- `H1`: Frei's 3-coprime regime (`¬ 3 ∣ n`, carrying `Even v_2`, `6 ≤ v_2`, `6 ≤ ω_odd`, and mod-6 rigidity).
- `H2`: Even-`v_2` 3-divisible regime (`3 ∣ n`, `Even v_2`, `6 ≤ v_2`, `4 ≤ ω_odd`, `Coprime (1 + 2^a) 6`).
- `H3`: Odd-`v_2` 3-divisible regime (`3 ∣ n`, `Odd v_2`, `5 ≤ v_2`, `4 ≤ ω_odd`, `3 ∣ 1 + 2^a`,
  and odd cofactor `(1 + 2^a) / 3 ≥ 11` dividing `n / 2^a`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R10_H2_R2

open Finset
open scoped BigOperators

/-- Frei's 3-coprime regime: `¬ 3 ∣ n` forces even `v_2(n) ≥ 6`, at least `6` distinct odd prime
factors, `p ^ v_p(n) ≡ 1 (mod 6)` and `≥ 7` for all odd `p ∣ n`, even exponents for `p ≡ 2 (mod 3)`,
and `p ≡ 1 (mod 6)` for all simple odd primes. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 3 ∣ n →
    Even (padicValNat 2 n) →
    6 ≤ padicValNat 2 n →
    6 ≤ (n.primeFactors.erase 2).card →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n →
    Nat.Coprime (1 + 2 ^ padicValNat 2 n) 6 →
    (∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p) →
    (∀ p ∈ n.primeFactors.erase 2, p % 3 = 2 →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2) →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 6 = 1) →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A₁

/-- Even-`v_2` 3-divisible regime: `3 ∣ n` with even `v_2(n) ≥ 6`, `4 ≤ ω_odd(n) ≤ v_2(n) + 1`,
`1 + 2 ^ v_2(n)` coprime to `6` and dividing the odd part `n / 2 ^ v_2(n)`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ∣ n →
    Even (padicValNat 2 n) →
    6 ≤ padicValNat 2 n →
    4 ≤ (n.primeFactors.erase 2).card →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n →
    ¬ 3 ∣ 1 + 2 ^ padicValNat 2 n →
    Nat.Coprime (1 + 2 ^ padicValNat 2 n) 6 →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A₂

/-- Odd-`v_2` 3-divisible regime: odd `v_2(n) ≥ 5` forces `3 ∣ 1 + 2 ^ v_2(n) ∣ n / 2 ^ v_2(n)`,
`4 ≤ ω_odd(n) ≤ v_2(n) + 1`, and an odd cofactor `(1 + 2 ^ v_2(n)) / 3 ≥ 11` dividing
`n / 2 ^ v_2(n)`. -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ∣ n →
    Odd (padicValNat 2 n) →
    5 ≤ padicValNat 2 n →
    4 ≤ (n.primeFactors.erase 2).card →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    3 ∣ 1 + 2 ^ padicValNat 2 n →
    11 ≤ (1 + 2 ^ padicValNat 2 n) / 3 →
    Odd ((1 + 2 ^ padicValNat 2 n) / 3) →
    (1 + 2 ^ padicValNat 2 n) / 3 ∣ n / 2 ^ padicValNat 2 n →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A₃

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

lemma oddPart_mul_self (n : ℕ) :
    2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)

lemma oddPart_eq_prod {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n) :
    n / 2 ^ n.factorization 2 = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩
  have hself := prod_primeFactors_pow_self hn
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem] at hself
  have hmul : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) =
      2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    rw [oddPart_mul_self, hself]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

lemma oddPart_unitary_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 * (2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
  have h2dvd := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hprod := prod_unitary_eq_two_mul hn
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hprod
  rw [hprod, ← oddPart_eq_prod hn.2.ne' h2dvd, oddPart_mul_self]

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
  have hmul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, oddPart_mul_self]
  rw [hmul] at hdvd
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    (Nat.coprime_two_right.mpr hodd).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd

/- ### Section 2: Sharp prime-count floors via exact product bounds -/

lemma pow_ratio_le {q b : ℕ} (hb : b ≤ q) : (1 + q) * b ≤ (1 + b) * q := by
  nlinarith

lemma four_le_card_odd_of_five_le_v2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha5 : 5 ≤ n.factorization 2) :
    4 ≤ (n.primeFactors.erase 2).card := by
  set S := n.primeFactors.erase 2
  set a := n.factorization 2
  have heq : (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) =
      2 * (2 ^ a * ∏ p ∈ S, p ^ n.factorization p) := oddPart_unitary_eq hn
  have h2a_ge : 32 ≤ 2 ^ a := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha5
  have h2a_ratio : (1 + 2 ^ a) * 32 ≤ 33 * 2 ^ a := by omega
  have hodd_prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ 3 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    have hpe : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm))
    exact ⟨hpp, hp2, hp3, hpe⟩
  have hpow_ge : ∀ p ∈ S, p ≤ p ^ n.factorization p := fun p hp =>
    Nat.le_self_pow (by have := (hodd_prime p hp).2.2.2; omega) p
  by_contra hlt
  have hle3 : S.card ≤ 3 := by omega
  interval_cases hc : S.card
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hc
    rw [hSe, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one] at heq
    omega
  · obtain ⟨p1, hp1_eq⟩ := Finset.card_eq_one.mp hc
    have hp1_mem : p1 ∈ S := by rw [hp1_eq]; simp
    have hp1_3 : 3 ≤ p1 ^ n.factorization p1 :=
      le_trans (hodd_prime p1 hp1_mem).2.2.1 (hpow_ge p1 hp1_mem)
    have h1 := pow_ratio_le hp1_3
    rw [hp1_eq, Finset.prod_singleton, Finset.prod_singleton] at heq
    have hmul := Nat.mul_le_mul h2a_ratio h1
    have hpos : 0 < 2 ^ a * p1 ^ n.factorization p1 := by positivity
    have hL : (1 + 2 ^ a) * 32 * ((1 + p1 ^ n.factorization p1) * 3) =
        192 * (2 ^ a * p1 ^ n.factorization p1) := by linear_combination 96 * heq
    have hR : 33 * 2 ^ a * ((1 + 3) * p1 ^ n.factorization p1) =
        132 * (2 ^ a * p1 ^ n.factorization p1) := by ring
    rw [hL, hR] at hmul
    nlinarith
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p1 := S.min' hne
    have hp1_mem : p1 ∈ S := Finset.min'_mem S hne
    have hS1_card : (S.erase p1).card = 1 := by
      rw [Finset.card_erase_of_mem hp1_mem, hc]
    obtain ⟨p2, hp2_eq⟩ := Finset.card_eq_one.mp hS1_card
    have hp2_S1 : p2 ∈ S.erase p1 := by rw [hp2_eq]; simp
    have hp2_mem : p2 ∈ S := (Finset.mem_erase.mp hp2_S1).2
    have hp2_ne : p2 ≠ p1 := (Finset.mem_erase.mp hp2_S1).1
    have hp1_lt_p2 : p1 < p2 := lt_of_le_of_ne (Finset.min'_le S p2 hp2_mem) hp2_ne.symm
    obtain ⟨hp1p, hp1_2, hp1_3, _⟩ := hodd_prime p1 hp1_mem
    obtain ⟨hp2p, hp2_2, _, _⟩ := hodd_prime p2 hp2_mem
    have hp1_odd : Odd p1 := hp1p.odd_of_ne_two hp1_2
    have hp2_odd : Odd p2 := hp2p.odd_of_ne_two hp2_2
    have hp2_5 : 5 ≤ p2 := by obtain ⟨u, hu⟩ := hp1_odd; obtain ⟨v, hv⟩ := hp2_odd; omega
    have h1 := pow_ratio_le (le_trans hp1_3 (hpow_ge p1 hp1_mem))
    have h2 := pow_ratio_le (le_trans hp2_5 (hpow_ge p2 hp2_mem))
    rw [← Finset.mul_prod_erase S (fun p => 1 + p ^ n.factorization p) hp1_mem,
      ← Finset.mul_prod_erase S (fun p => p ^ n.factorization p) hp1_mem,
      hp2_eq, Finset.prod_singleton, Finset.prod_singleton] at heq
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul h2a_ratio h1) h2
    set P := 2 ^ a * p1 ^ n.factorization p1 * p2 ^ n.factorization p2
    have hpos : 0 < P := by
      have : 0 < p1 ^ n.factorization p1 := by positivity
      have : 0 < p2 ^ n.factorization p2 := by positivity
      positivity
    have heq' : (1 + 2 ^ a) * ((1 + p1 ^ n.factorization p1) * (1 + p2 ^ n.factorization p2)) =
        2 * P := by simpa [P, mul_assoc] using heq
    have hL : ((1 + 2 ^ a) * 32) * ((1 + p1 ^ n.factorization p1) * 3) *
        ((1 + p2 ^ n.factorization p2) * 5) = 960 * P := by linear_combination 480 * heq'
    have hR : (33 * 2 ^ a) * ((1 + 3) * p1 ^ n.factorization p1) *
        ((1 + 5) * p2 ^ n.factorization p2) = 792 * P := by dsimp only [P]; ring
    rw [hL, hR] at hmul
    nlinarith
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p1 := S.min' hne
    have hp1_mem : p1 ∈ S := Finset.min'_mem S hne
    set S1 := S.erase p1
    have hS1_card : S1.card = 2 := by
      rw [Finset.card_erase_of_mem hp1_mem, hc]
    have hne1 : S1.Nonempty := Finset.card_pos.mp (by omega)
    set p2 := S1.min' hne1
    have hp2_S1 : p2 ∈ S1 := Finset.min'_mem S1 hne1
    have hp2_mem : p2 ∈ S := (Finset.mem_erase.mp hp2_S1).2
    have hp2_ne1 : p2 ≠ p1 := (Finset.mem_erase.mp hp2_S1).1
    have hp1_lt_p2 : p1 < p2 := lt_of_le_of_ne (Finset.min'_le S p2 hp2_mem) hp2_ne1.symm
    have hS2_card : (S1.erase p2).card = 1 := by
      have := Finset.card_erase_add_one hp2_S1
      omega
    obtain ⟨p3, hp3_eq⟩ := Finset.card_eq_one.mp hS2_card
    have hp3_S2 : p3 ∈ S1.erase p2 := by rw [hp3_eq]; simp
    have hp3_S1 : p3 ∈ S1 := (Finset.mem_erase.mp hp3_S2).2
    have hp3_ne2 : p3 ≠ p2 := (Finset.mem_erase.mp hp3_S2).1
    have hp3_mem : p3 ∈ S := (Finset.mem_erase.mp hp3_S1).2
    have hp2_lt_p3 : p2 < p3 := lt_of_le_of_ne (Finset.min'_le S1 p3 hp3_S1) hp3_ne2.symm
    obtain ⟨hp1p, hp1_2, hp1_3, _⟩ := hodd_prime p1 hp1_mem
    obtain ⟨hp2p, hp2_2, _, _⟩ := hodd_prime p2 hp2_mem
    obtain ⟨hp3p, hp3_2, _, _⟩ := hodd_prime p3 hp3_mem
    have hp1_odd : Odd p1 := hp1p.odd_of_ne_two hp1_2
    have hp2_odd : Odd p2 := hp2p.odd_of_ne_two hp2_2
    have hp3_odd : Odd p3 := hp3p.odd_of_ne_two hp3_2
    have hp2_5 : 5 ≤ p2 := by obtain ⟨u, hu⟩ := hp1_odd; obtain ⟨v, hv⟩ := hp2_odd; omega
    have hp3_7 : 7 ≤ p3 := by obtain ⟨u, hu⟩ := hp2_odd; obtain ⟨v, hv⟩ := hp3_odd; omega
    have h1 := pow_ratio_le (le_trans hp1_3 (hpow_ge p1 hp1_mem))
    have h2 := pow_ratio_le (le_trans hp2_5 (hpow_ge p2 hp2_mem))
    have h3 := pow_ratio_le (le_trans hp3_7 (hpow_ge p3 hp3_mem))
    rw [← Finset.mul_prod_erase S (fun p => 1 + p ^ n.factorization p) hp1_mem,
      ← Finset.mul_prod_erase S (fun p => p ^ n.factorization p) hp1_mem] at heq
    change (1 + 2 ^ a) * ((1 + p1 ^ n.factorization p1) *
      ∏ p ∈ S1, (1 + p ^ n.factorization p)) =
      2 * (2 ^ a * (p1 ^ n.factorization p1 * ∏ p ∈ S1, p ^ n.factorization p)) at heq
    rw [← Finset.mul_prod_erase S1 (fun p => 1 + p ^ n.factorization p) hp2_S1,
      ← Finset.mul_prod_erase S1 (fun p => p ^ n.factorization p) hp2_S1,
      hp3_eq, Finset.prod_singleton, Finset.prod_singleton] at heq
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2a_ratio h1) h2) h3
    set P := 2 ^ a * p1 ^ n.factorization p1 * p2 ^ n.factorization p2 * p3 ^ n.factorization p3
    have hP_pos : 0 < P := by
      have : 0 < p1 ^ n.factorization p1 := by positivity
      have : 0 < p2 ^ n.factorization p2 := by positivity
      have : 0 < p3 ^ n.factorization p3 := by positivity
      positivity
    have hL : ((1 + 2 ^ a) * 32) * ((1 + p1 ^ n.factorization p1) * 3) *
        ((1 + p2 ^ n.factorization p2) * 5) * ((1 + p3 ^ n.factorization p3) * 7) =
        2 * 3360 * P := by
      have : (1 + 2 ^ a) * ((1 + p1 ^ n.factorization p1) *
          ((1 + p2 ^ n.factorization p2) * (1 + p3 ^ n.factorization p3))) = 2 * P := by
        simpa [P, mul_assoc] using heq
      linear_combination 3360 * this
    have hR : (33 * 2 ^ a) * (4 * p1 ^ n.factorization p1) *
        (6 * p2 ^ n.factorization p2) * (8 * p3 ^ n.factorization p3) = 6336 * P := by
      dsimp only [P]
      ring
    rw [hL, hR] at hmul
    nlinarith

lemma six_le_card_odd_of_not_three_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha6 : 6 ≤ n.factorization 2)
    (h7 : ∀ p ∈ n.primeFactors.erase 2, 7 ≤ p ^ n.factorization p) :
    6 ≤ (n.primeFactors.erase 2).card := by
  set S := n.primeFactors.erase 2
  set a := n.factorization 2
  have heq : (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) =
      2 * (2 ^ a * ∏ p ∈ S, p ^ n.factorization p) := oddPart_unitary_eq hn
  have h2a_ge : 64 ≤ 2 ^ a := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha6
  have h2a_ratio : (1 + 2 ^ a) * 64 ≤ 65 * 2 ^ a := by omega
  have hprod_le : (∏ p ∈ S, (1 + p ^ n.factorization p)) * 7 ^ S.card ≤
      8 ^ S.card * ∏ p ∈ S, p ^ n.factorization p := by
    have h1 : ∏ p ∈ S, ((1 + p ^ n.factorization p) * 7) ≤
        ∏ p ∈ S, (8 * p ^ n.factorization p) :=
      Finset.prod_le_prod' fun p hp => pow_ratio_le (h7 p hp)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib,
      Finset.prod_const] at h1
    exact h1
  have hmul := Nat.mul_le_mul h2a_ratio hprod_le
  set P := 2 ^ a * ∏ p ∈ S, p ^ n.factorization p
  have hP_pos : 0 < P := by
    have h2 : 0 < 2 ^ a := by positivity
    have hS : 0 < ∏ p ∈ S, p ^ n.factorization p :=
      Finset.prod_pos fun p hp =>
        Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).ne_zero)
    exact Nat.mul_pos h2 hS
  have hL : ((1 + 2 ^ a) * 64) * ((∏ p ∈ S, (1 + p ^ n.factorization p)) * 7 ^ S.card) =
      (128 * 7 ^ S.card) * P := by
    have : (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) = 2 * P := heq
    linear_combination (64 * 7 ^ S.card) * this
  have hR : (65 * 2 ^ a) * (8 ^ S.card * ∏ p ∈ S, p ^ n.factorization p) =
      (65 * 8 ^ S.card) * P := by
    dsimp only [P]
    ring
  rw [hL, hR] at hmul
  have hineq : 128 * 7 ^ S.card ≤ 65 * 8 ^ S.card := Nat.le_of_mul_le_mul_right hmul hP_pos
  by_contra hlt
  have hle5 : S.card ≤ 5 := by omega
  interval_cases S.card <;> norm_num at hineq

/- ### Section 3: 3-adic and parity arithmetic -/

lemma two_pow_mod_three_of_even {a : ℕ} (ha : Even a) : 2 ^ a % 3 = 1 := by
  obtain ⟨m, rfl⟩ := ha
  rw [show m + m = 2 * m by omega, pow_mul]
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

lemma two_pow_mod_three_of_odd {a : ℕ} (ha : Odd a) : 2 ^ a % 3 = 2 := by
  obtain ⟨m, rfl⟩ := ha
  rw [pow_succ, Nat.mul_mod, two_pow_mod_three_of_even ⟨m, by omega⟩]

lemma even_exp_of_mod3_two {p e : ℕ} (hp : p % 3 = 2) (hpow : p ^ e % 3 = 1) :
    Even e := by
  by_contra hnot
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
  have hsq : p ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hp]
  have hmod : ∀ m : ℕ, p ^ (2 * m + 1) % 3 = 2 := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq]
  have := hmod k
  omega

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

lemma coprime_six_of_even_pos {a : ℕ} (ha1 : 1 ≤ a) (hev : Even a) :
    Nat.Coprime (1 + 2 ^ a) 6 := by
  have hmod3 := two_pow_mod_three_of_even hev
  have h2e : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
  have hnot2 : ¬ 2 ∣ 1 + 2 ^ a := by obtain ⟨k, hk⟩ := h2e; omega
  have hnot3 : ¬ 3 ∣ 1 + 2 ^ a := by omega
  have hcop2 : Nat.Coprime (1 + 2 ^ a) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
  have hcop3 : Nat.Coprime (1 + 2 ^ a) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
  simpa using hcop2.mul_right hcop3

/- ### Section 4: Unconditional finiteness for bounded `padicValNat 2 n` -/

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

lemma finite_of_padicValNat_two_le (B : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n ≤ B}.Finite := by
  have hfin : (⋃ k ∈ Finset.range (B + 3),
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_of_primeFactors_card k
  refine hfin.subset ?_
  rintro n ⟨hn, hle⟩
  have hpad : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hcard_eq : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h2mem
  have hodd := card_odd_le_a_add_one hn
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨n.primeFactors.card, by omega, hn, rfl⟩

/- ### Section 5: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R10.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine (finite_of_padicValNat_two_le (max A1 (max A2 A3))).subset ?_
  rintro n ⟨hn, ha5_pad⟩
  refine ⟨hn, ?_⟩
  have hpad : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have ha5 : 5 ≤ n.factorization 2 := hpad ▸ ha5_pad
  have hodd_ge4 : 4 ≤ (n.primeFactors.erase 2).card := four_le_card_odd_of_five_le_v2 hn ha5
  have hodd_le : (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
    rw [hpad]; exact card_odd_le_a_add_one hn
  have hdvd_odd : 1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n := by
    rw [hpad]; exact one_add_two_pow_dvd_oddPart hn
  have hv2_sum : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
    rw [hpad]; exact sum_v2_odd_eq_a_add_one hn
  rcases Nat.even_or_odd (padicValNat 2 n) with hev | hodd
  · have ha6_pad : 6 ≤ padicValNat 2 n := by obtain ⟨m, hm⟩ := hev; omega
    have ha6 : 6 ≤ n.factorization 2 := hpad ▸ ha6_pad
    have hcop6 : Nat.Coprime (1 + 2 ^ padicValNat 2 n) 6 := coprime_six_of_even_pos (by omega) hev
    have hnot3_2a : ¬ 3 ∣ 1 + 2 ^ padicValNat 2 n := by
      have := two_pow_mod_three_of_even hev
      omega
    by_cases h3 : 3 ∣ n
    · have h2 := hA2 n hn h3 hev ha6_pad hodd_ge4 hodd_le hdvd_odd hnot3_2a hcop6 hv2_sum
      exact h2.trans (le_trans (le_max_left A2 A3) (le_max_right A1 (max A2 A3)))
    · have hmod3_1 : ∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 3 = 1 := by
        intro p hp
        have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
        have hpp := Nat.prime_of_mem_primeFactors hpm
        have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpm
        have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp_dvd)
        have hnot3_pow : ¬ 3 ∣ p ^ n.factorization p := fun hdiv =>
          hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
            (Nat.prime_three.dvd_of_dvd_pow hdiv)).symm
        have hnot3_add : ¬ 3 ∣ 1 + p ^ n.factorization p := by
          intro hdiv
          have hprod_dvd : 1 + p ^ n.factorization p ∣ 2 * n := by
            rw [← prod_unitary_eq_two_mul hn]
            exact Finset.dvd_prod_of_mem _ hpm
          have h3_2n : 3 ∣ 2 * n := dvd_trans hdiv hprod_dvd
          exact h3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_2n)
        omega
      have hmod6_ge7 : ∀ p ∈ n.primeFactors.erase 2,
          p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p := by
        intro p hp
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
        have hpp := Nat.prime_of_mem_primeFactors hpm
        have hpe1 : 1 ≤ n.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm))
        have hodd_pow : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
        have h3_1 := hmod3_1 p hp
        have hmod6 : p ^ n.factorization p % 6 = 1 := by obtain ⟨k, hk⟩ := hodd_pow; omega
        have hp_ge5 : 5 ≤ p := by
          have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpm
          have hp3 : p ≠ 3 := fun he => h3 (he ▸ hp_dvd)
          obtain ⟨u, hu⟩ := hpp.odd_of_ne_two hp2
          have := hpp.two_le
          omega
        have hpow_ge5 : 5 ≤ p ^ n.factorization p :=
          le_trans hp_ge5 (Nat.le_self_pow (by omega) p)
        exact ⟨hmod6, by omega⟩
      have hodd_ge6 : 6 ≤ (n.primeFactors.erase 2).card :=
        six_le_card_odd_of_not_three_dvd hn ha6 fun p hp => (hmod6_ge7 p hp).2
      have hmod3_2 : ∀ p ∈ n.primeFactors.erase 2, p % 3 = 2 →
          Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2 := by
        intro p hp hp3
        have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
        have hev_p := even_exp_of_mod3_two hp3 (hmod3_1 p hp)
        exact ⟨hev_p, one_add_even_pow_mod_eight (hpp.odd_of_ne_two hp2) hev_p⟩
      have hsimple6 : ∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p % 6 = 1 := by
        intro p hp he1
        have h1 := (hmod6_ge7 p hp).1
        rwa [he1, pow_one] at h1
      have h1 := hA1 n hn h3 hev ha6_pad hodd_ge6 hodd_le hdvd_odd hcop6
        hmod6_ge7 hmod3_2 hsimple6 hv2_sum
      exact h1.trans (le_max_left A1 (max A2 A3))
  · have hmod3 := two_pow_mod_three_of_odd hodd
    have h3_dvd_2a : 3 ∣ 1 + 2 ^ padicValNat 2 n := by omega
    have hodd_part_dvd_n : n / 2 ^ padicValNat 2 n ∣ n := by
      rw [hpad]
      exact ⟨2 ^ n.factorization 2, by rw [mul_comm, oddPart_mul_self]⟩
    have h3_n : 3 ∣ n := dvd_trans (dvd_trans h3_dvd_2a hdvd_odd) hodd_part_dvd_n
    have h2a_ge32 : 32 ≤ 2 ^ padicValNat 2 n := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) ha5_pad
    have hc_ge11 : 11 ≤ (1 + 2 ^ padicValNat 2 n) / 3 := by omega
    have h2a_odd : Odd (1 + 2 ^ padicValNat 2 n) := by
      have h2e : Even (2 ^ padicValNat 2 n) := even_two.pow_of_ne_zero (by omega)
      obtain ⟨k, hk⟩ := h2e
      exact ⟨k, by omega⟩
    have hc_mul : 3 * ((1 + 2 ^ padicValNat 2 n) / 3) = 1 + 2 ^ padicValNat 2 n :=
      Nat.mul_div_cancel' h3_dvd_2a
    have hc_odd : Odd ((1 + 2 ^ padicValNat 2 n) / 3) := by
      obtain ⟨k, hk⟩ := h2a_odd
      refine ⟨((1 + 2 ^ padicValNat 2 n) / 3) / 2, ?_⟩
      omega
    have hc_dvd_odd : (1 + 2 ^ padicValNat 2 n) / 3 ∣ n / 2 ^ padicValNat 2 n :=
      dvd_trans ⟨3, by rw [mul_comm, hc_mul]⟩ hdvd_odd
    have h3 := hA3 n hn h3_n hodd ha5_pad hodd_ge4 hodd_le h3_dvd_2a hc_ge11
      hc_odd hc_dvd_odd hv2_sum
    exact h3.trans (le_trans (le_max_right A2 A3) (le_max_right A1 (max A2 A3)))

end OMA.R_Erdos1052_erdos_1052_R10_H2_R2
