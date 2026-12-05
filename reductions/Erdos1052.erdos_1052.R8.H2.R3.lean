import OMAReductions.R_Erdos1052_erdos_1052_R8
import Mathlib

/-!
# Bang–Zsigmondy Primitive-Prime Reduction and Odd-Powerful-Core Decomposition (`R8.H2.R3`)

Reduces `Erdos1052.erdos_1052.R8.H2` (finiteness of unitary perfect numbers with
`4 ≤ padicValNat 2 n`) via an approach orthogonal to both `v_2`-elimination and `3`-divisibility
splits, combining Bang's theorem (1886) at its sharp threshold `a ≥ 4` with the odd-powerful-core
decomposition and Egyptian-fraction bounded-`v_2` finiteness:

1. **Unitary divisor product identity, exact 2-adic conservation, and Fermat-seed divisibility**:
   every unitary perfect `n` satisfies `2 ∣ n`, `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`,
   `∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = padicValNat 2 n + 1`,
   `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`, and
   `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`.
2. **Unconditional prime-count floor `4 ≤ ω_odd(n)` for all `4 ≤ padicValNat 2 n`**:
   via the exact rational product inequality `(17/16) * (4/3) * (6/5) * (8/7) = 3264/1680 < 2`,
   every unitary perfect `n` with `4 ≤ padicValNat 2 n` has at least `4` distinct odd prime factors.
3. **Odd-powerful-core vs. simple-odd-prime 2-adic partition**:
   splitting `n.primeFactors.erase 2` into repeated primes `C_pf` (`2 ≤ v_p(n)`) and simple primes
   `S_pf` (`v_p(n) = 1`) yields the exact 2-adic split
   `∑_{p ∈ C_pf} v_2(1 + p^e) + ∑_{p ∈ S_pf} v_2(1 + p) = padicValNat 2 n + 1` and characterizes
   `Squarefree (n / 2 ^ padicValNat 2 n)` by `C_pf = ∅`.
4. **Unconditional finiteness for bounded `padicValNat 2 n`**:
   via Egyptian-fraction finiteness for `∏ q ∈ T, (1 + 1 / q) = 2`.

This reduces `OMA.R_Erdos1052_erdos_1052_R8.H2` to:
- `H1`: Bang's 1886 theorem (`∀ a ≥ 4, ∃ q.Prime, q ∣ 2^a + 1 ∧ q % (2*a) = 1`, standalone provable).
- `H2`: Excluding Bang primitive prime factors `q > 2 * v_2(n)` in the odd-squarefree core.
- `H3`: Excluding Bang primitive prime factors `q > 2 * v_2(n)` in the non-squarefree odd core.
-/

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R3

open Finset
open scoped BigOperators

/-- Bang's theorem (1886) for `2 ^ a + 1`: for every `a ≥ 4`, `2 ^ a + 1` has a primitive prime
factor `q ≡ 1 (mod 2 a)`. -/
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ a + 1 ∧ q % (2 * a) = 1

/-- Odd-squarefree core: for all sufficiently large `v_2(n)`, no odd-squarefree unitary perfect
number `n` (with `4 ≤ ω_odd(n) ≤ v_2(n) + 1`, squarefree `2 ^ v_2(n) + 1 ∣ n / 2 ^ v_2(n)`, and
exact 2-adic conservation) admits a Bang prime factor `q ∣ 2 ^ v_2(n) + 1` with `q > 2 * v_2(n)`. -/
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₁ < padicValNat 2 n →
    4 ≤ padicValNat 2 n →
    4 ≤ (n.primeFactors.erase 2).card →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    Squarefree (n / 2 ^ padicValNat 2 n) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1) →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p).factorization 2 = padicValNat 2 n + 1 →
    ∀ q ∈ n.primeFactors.erase 2,
      q ∣ 2 ^ padicValNat 2 n + 1 → q % (2 * padicValNat 2 n) = 1 →
      q ≤ 2 * padicValNat 2 n

/-- Non-squarefree odd core: for all sufficiently large `v_2(n)`, no unitary perfect number `n`
with a repeated odd prime factor (`2 ≤ v_r(n)`, exact repeated/simple 2-adic split, and
`2 ^ v_2(n) + 1 ∣ n / 2 ^ v_2(n)`) admits a Bang prime factor `q ∣ 2 ^ v_2(n) + 1` with
`q > 2 * v_2(n)`. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₂ < padicValNat 2 n →
    4 ≤ padicValNat 2 n →
    4 ≤ (n.primeFactors.erase 2).card →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∃ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r) →
    (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
        (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
        (1 + p).factorization 2) = padicValNat 2 n + 1 →
    ∀ q ∈ n.primeFactors.erase 2,
      q ∣ 2 ^ padicValNat 2 n + 1 → q % (2 * padicValNat 2 n) = 1 →
      q ≤ 2 * padicValNat 2 n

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

lemma oddPart_ne_zero {n : ℕ} (hn : n ≠ 0) : n / 2 ^ n.factorization 2 ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n 2)) (by positivity)).ne'

lemma factorization_oddPart {n : ℕ} (p : ℕ) :
    (n / 2 ^ n.factorization 2).factorization p = if p = 2 then 0 else n.factorization p := by
  rw [Nat.factorization_div (Nat.ordProj_dvd n 2), Finsupp.tsub_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_apply]
  by_cases hp : p = 2
  · subst hp; simp
  · rw [if_neg (Ne.symm hp), if_neg hp]; simp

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

lemma two_pow_add_one_dvd_oddPart {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  have h2dvd := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have ha1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp h2dvd
  have hdvd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [add_comm, ← prod_unitary_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h2mem
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by
    have h2e : Even (2 ^ n.factorization 2) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨k, hk⟩ := h2e
    exact ⟨k, by omega⟩
  have hmul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, oddPart_mul_self]
  rw [hmul] at hdvd
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) :=
    (Nat.coprime_two_right.mpr hodd).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd

/- ### Section 2: Unconditional `4 ≤ ω_odd(n)` floor for `4 ≤ v_2(n)` and core decomposition -/

lemma pow_ratio_le {q b : ℕ} (hb : b ≤ q) : (1 + q) * b ≤ (1 + b) * q := by
  nlinarith

lemma four_le_card_odd_of_four_le_v2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : 4 ≤ n.factorization 2) :
    4 ≤ (n.primeFactors.erase 2).card := by
  set S := n.primeFactors.erase 2
  set a := n.factorization 2
  have heq : (1 + 2 ^ a) * ∏ p ∈ S, (1 + p ^ n.factorization p) =
      2 * (2 ^ a * ∏ p ∈ S, p ^ n.factorization p) := oddPart_unitary_eq hn
  have h2a_ge : 16 ≤ 2 ^ a := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha4
  have h2a_ratio : (1 + 2 ^ a) * 16 ≤ 17 * 2 ^ a := by omega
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
    have hL : (1 + 2 ^ a) * 16 * ((1 + p1 ^ n.factorization p1) * 3) =
        96 * (2 ^ a * p1 ^ n.factorization p1) := by linear_combination 48 * heq
    have hR : 17 * 2 ^ a * ((1 + 3) * p1 ^ n.factorization p1) =
        68 * (2 ^ a * p1 ^ n.factorization p1) := by ring
    rw [hL, hR] at hmul
    nlinarith
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p1 := S.min' hne
    have hp1_mem : p1 ∈ S := Finset.min'_mem S hne
    have hS1_card : (S.erase p1).card = 1 := by rw [Finset.card_erase_of_mem hp1_mem, hc]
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
    have hL : ((1 + 2 ^ a) * 16) * ((1 + p1 ^ n.factorization p1) * 3) *
        ((1 + p2 ^ n.factorization p2) * 5) = 480 * P := by linear_combination 240 * heq'
    have hR : (17 * 2 ^ a) * ((1 + 3) * p1 ^ n.factorization p1) *
        ((1 + 5) * p2 ^ n.factorization p2) = 408 * P := by dsimp only [P]; ring
    rw [hL, hR] at hmul
    nlinarith
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p1 := S.min' hne
    have hp1_mem : p1 ∈ S := Finset.min'_mem S hne
    set S1 := S.erase p1
    have hS1_card : S1.card = 2 := by rw [Finset.card_erase_of_mem hp1_mem, hc]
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
    have heq' : (1 + 2 ^ a) * ((1 + p1 ^ n.factorization p1) *
        ((1 + p2 ^ n.factorization p2) * (1 + p3 ^ n.factorization p3))) = 2 * P := by
      simpa [P, mul_assoc] using heq
    have hL : ((1 + 2 ^ a) * 16) * ((1 + p1 ^ n.factorization p1) * 3) *
        ((1 + p2 ^ n.factorization p2) * 5) * ((1 + p3 ^ n.factorization p3) * 7) =
        3360 * P := by linear_combination 1680 * heq'
    have hR : (17 * 2 ^ a) * ((1 + 3) * p1 ^ n.factorization p1) *
        ((1 + 5) * p2 ^ n.factorization p2) * ((1 + 7) * p3 ^ n.factorization p3) =
        3264 * P := by dsimp only [P]; ring
    rw [hL, hR] at hmul
    nlinarith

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

lemma sum_v2_core_simple_split {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
        (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
        (1 + p).factorization 2) = n.factorization 2 + 1 := by
  have hsum := sum_v2_odd_eq_a_add_one hn
  rw [← Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2)
    (fun p => 2 ≤ n.factorization p) (fun p => (1 + p ^ n.factorization p).factorization 2)] at hsum
  have hfilt : (n.primeFactors.erase 2).filter (fun p => ¬ 2 ≤ n.factorization p) =
      (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hnot⟩
      have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
      have hge1 : 1 ≤ n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm))
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, he1⟩
      exact ⟨hp, by omega⟩
  rw [hfilt] at hsum
  have hcongr : ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
      (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
        (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  rwa [hcongr] at hsum

/- ### Section 3: Unconditional finiteness for bounded `padicValNat 2 n` -/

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

/- ### Section 4: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R8.H2 := by
  intro hBang h2 h3
  obtain ⟨A1, hA1⟩ := h2
  obtain ⟨A2, hA2⟩ := h3
  refine (finite_of_padicValNat_two_le (max A1 A2)).subset ?_
  rintro n ⟨hn, ha4_pad⟩
  refine ⟨hn, ?_⟩
  by_contra hgt_max
  have hgt1 : A1 < padicValNat 2 n := by omega
  have hgt2 : A2 < padicValNat 2 n := by omega
  have hpad : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have ha4 : 4 ≤ n.factorization 2 := hpad ▸ ha4_pad
  have hodd_ge4 : 4 ≤ (n.primeFactors.erase 2).card := four_le_card_odd_of_four_le_v2 hn ha4
  have hodd_le : (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
    rw [hpad]; exact card_odd_le_a_add_one hn
  have hdvd_odd : 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
    rw [hpad]; exact two_pow_add_one_dvd_oddPart hn
  obtain ⟨q, hqP, hq_dvd_2a, hq_mod⟩ := hBang (padicValNat 2 n) ha4_pad
  have hq_gt : 2 * padicValNat 2 n < q := by
    have hq2 : 2 ≤ q := hqP.two_le
    by_contra hle
    have hlt_or_eq : q < 2 * padicValNat 2 n ∨ q = 2 * padicValNat 2 n := by omega
    rcases hlt_or_eq with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hq_mod
      omega
    · rw [heq, Nat.mod_self] at hq_mod
      omega
  have hoddPart_dvd_n : n / 2 ^ padicValNat 2 n ∣ n := by
    rw [hpad]
    exact ⟨2 ^ n.factorization 2, by rw [mul_comm, oddPart_mul_self]⟩
  have hq_dvd_n : q ∣ n := dvd_trans (dvd_trans hq_dvd_2a hdvd_odd) hoddPart_dvd_n
  have hq_ne2 : q ≠ 2 := by omega
  have hq_mem : q ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hq_ne2, Nat.mem_primeFactors.mpr ⟨hqP, hq_dvd_n, hn.2.ne'⟩⟩
  by_cases hsq : Squarefree (n / 2 ^ padicValNat 2 n)
  · have hsq_fac : Squarefree (n / 2 ^ n.factorization 2) := hpad ▸ hsq
    have hsq_2a : Squarefree (2 ^ padicValNat 2 n + 1) := hsq.squarefree_of_dvd hdvd_odd
    have hall1 : ∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 :=
      (squarefree_oddPart_iff hn.2.ne').mp hsq_fac
    have hv2_sq : ∑ p ∈ n.primeFactors.erase 2, (1 + p).factorization 2 = padicValNat 2 n + 1 := by
      have h1 := sum_v2_odd_eq_a_add_one hn
      rw [← hpad] at h1
      have hcongr : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
          ∑ p ∈ n.primeFactors.erase 2, (1 + p).factorization 2 :=
        Finset.sum_congr rfl fun p hp => by rw [hall1 p hp, pow_one]
      rwa [hcongr] at h1
    have hle := hA1 n hn hgt1 ha4_pad hodd_ge4 hodd_le hsq hsq_2a hdvd_odd hall1 hv2_sq
      q hq_mem hq_dvd_2a hq_mod
    omega
  · have hsq_fac : ¬ Squarefree (n / 2 ^ n.factorization 2) := fun h => hsq (hpad.symm ▸ h)
    have hex_rep : ∃ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r := by
      have hnot := mt (squarefree_oddPart_iff hn.2.ne').mpr hsq_fac
      push Not at hnot
      obtain ⟨r, hr, hne1⟩ := hnot
      have hr1 : 1 ≤ n.factorization r :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact (Finset.mem_erase.mp hr).2))
      exact ⟨r, hr, by omega⟩
    have hsplit :
        (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
            (1 + p ^ n.factorization p).factorization 2) +
          (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1),
            (1 + p).factorization 2) = padicValNat 2 n + 1 := by
      rw [hpad]
      exact sum_v2_core_simple_split hn
    have hle := hA2 n hn hgt2 ha4_pad hodd_ge4 hodd_le hsq hdvd_odd hex_rep hsplit
      q hq_mem hq_dvd_2a hq_mod
    omega

end OMA.R_Erdos1052_erdos_1052_R8_H2_R3
