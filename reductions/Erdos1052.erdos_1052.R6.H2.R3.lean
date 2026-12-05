import OMAReductions.R_Erdos1052_erdos_1052_R6
import Mathlib.Tactic

/-!
# Graham's Exact 3-Adic Conservation Law and Subbarao–Warren Four-Prime-Factor Split for `Erdos1052.R6.H2`

We reduce `OMA.R_Erdos1052_erdos_1052_R6.H2` (finiteness of unitary perfect numbers divisible by `3`)
by proving unconditionally from the unitary divisor-sum product identity
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`:

1. **Subbarao–Warren 2-adic structure (`upc_two_structure`)**: Every unitary perfect number `n`
   satisfies `1 ≤ padicValNat 2 n`, `(2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n`, and
   `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`.
2. **Graham's exact 3-adic conservation law (`graham_three_adic_conservation`)**: Whenever `3 ∣ n`,
   `1 + 3 ^ n.factorization 3` is coprime to `3` while `(2 * n).factorization 3 = n.factorization 3`,
   yielding the exact identity
   `(∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3) = n.factorization 3`.
3. **Graham's `2 mod 3` odd-exponent prime cap (`graham_mod3_prime_cap`)**: Every prime `p` with
   `p % 3 = 2` and `Odd (n.factorization p)` (including `p = 2` when `Odd (padicValNat 2 n)`)
   satisfies `3 ∣ 1 + p ^ n.factorization p`, so at most `n.factorization 3` prime factors of `n`
   can be `≡ 2 (mod 3)` to an odd power.

This splits `OMA.R_Erdos1052_erdos_1052_R6.H2` into:
- `H1` (Subbarao–Warren 1966, up to four distinct prime factors): every unitary perfect number
  divisible by `3` with `n.primeFactors.card ≤ 4` is `6`, `60`, or `90` (in particular, none has
  exactly four distinct prime factors); and
- `H2` (core for `5 ≤ ω(n)`): finiteness of unitary perfect numbers divisible by `3` with at least
  five distinct prime factors, equipped with the 2-adic seed and Graham's exact 3-adic conservation law.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3

open scoped BigOperators Classical
open Finset

/-- Subbarao–Warren classification up to four distinct prime factors: a unitary perfect number
divisible by `3` with `n.primeFactors.card ≤ 4` is `6`, `60`, or `90`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n → n.primeFactors.card ≤ 4 →
    n = 6 ∨ n = 60 ∨ n = 90

/-- Core for at least five distinct prime factors, equipped with Subbarao–Warren 2-adic structure
and Graham's exact 3-adic conservation law. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧ 5 ≤ n.primeFactors.card ∧
    1 ≤ padicValNat 2 n ∧
    (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    (∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 ∧
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3}.Finite

lemma upc_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

private lemma upc_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

private lemma upc_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

private lemma upc_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upc_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

private lemma upc_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upc_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upc_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

private lemma upc_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

/-- Product identity for unitary perfect numbers. -/
lemma upc_formula {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn := h.2
  have hsum : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    symm
    apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    · intro T hT; exact upc_sub_mem n hn T (Finset.mem_powerset.mp hT)
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 hn.ne')
    · intro T hT; exact upc_pf_prod n T (Finset.mem_powerset.mp hT)
    · intro d hd; exact upc_right_inv n hn d hd
    · intro _ _; rfl
  rw [← hsum, upc_sum_all n hn, h.1]
  ring

/-- Subbarao–Warren 2-adic valuation, Fermat-factor divisibility, and odd-prime count bound. -/
lemma upc_two_structure {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n ∧
    (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hpos := hn.2
  have hbal := upc_formula hn
  have hfact_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hv_odd : (n.primeFactors.erase 2).card ≤
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    calc
      (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp2, hppf⟩ := Finset.mem_erase.mp hp
        have hodd : Odd (p ^ n.factorization p) :=
          ((Nat.prime_of_mem_primeFactors hppf).odd_of_ne_two hp2).pow
        have hev : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hev
  have ha1 : 1 ≤ padicValNat 2 n := by
    by_contra! ha0
    have ha_zero : padicValNat 2 n = 0 := by omega
    have h2not : 2 ∉ n.primeFactors := by
      intro h2in
      have hf := upc_fact_ne n 2 h2in
      omega
    have her : n.primeFactors.erase 2 = n.primeFactors := Finset.erase_eq_of_notMem h2not
    have hv_rhs : (2 * n).factorization 2 = 1 := by
      rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self, hfact_eq, ha_zero]
    rw [her, hbal, hv_rhs] at hv_odd
    rcases Nat.eq_zero_or_pos n.primeFactors.card with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hbal
      omega
    · have hc_eq1 : n.primeFactors.card = 1 := by omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc_eq1
      have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hpP := Nat.mem_primeFactors.mp hp_mem
      have hn2 : 2 ≤ n := hpP.1.two_le.trans (Nat.le_of_dvd hpos hpP.2.1)
      have hnp := (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
      rw [hp_eq, Finset.prod_singleton] at hbal hnp
      omega
  have h2in : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact_eq]
    omega
  have h2ndvd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro hd
    have hpow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  have hbal_split := hbal
  rw [← Finset.mul_prod_erase n.primeFactors _ h2in] at hbal_split
  have hv_eq := congrArg (fun m : ℕ => m.factorization 2) hbal_split
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h2ndvd, zero_add,
    Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, hfact_eq] at hv_eq
  have hcard_bound : (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
    linarith [hv_odd, hv_eq]
  have hdvd_2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    have h1 : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
      hbal_split ▸ dvd_mul_right (1 + 2 ^ n.factorization 2) _
    rwa [hfact_eq, add_comm] at h1
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hfact_eq]
    exact Nat.ordProj_dvd n 2
  have hn_split : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    have h1 : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
      (Nat.mul_div_cancel' h2pow_dvd).symm
    calc
      2 * n = 2 * (2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n)) := by rw [← h1]
      _ = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by rw [pow_succ']; ring
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
  rw [hn_split] at hdvd_2n
  exact ⟨ha1, hcop.dvd_of_dvd_mul_left hdvd_2n, hcard_bound⟩

private lemma three_dvd_one_add_pow_of_mod3_eq2_odd {p k : ℕ} (hp : p % 3 = 2) (hk : Odd k) :
    3 ∣ 1 + p ^ k := by
  obtain ⟨m, rfl⟩ := hk
  have hpow : ∀ j : ℕ, p ^ (2 * j + 1) % 3 = 2 := by
    intro j
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      have hexp : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
      rw [hexp, pow_add, Nat.mul_mod, ih, hsq]
  have hm := hpow m
  omega

/-- Graham's exact 3-adic conservation law and `2 mod 3` odd-exponent prime cap. -/
lemma graham_three_adic_conservation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∣ n) :
    (∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 ∧
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
  have hpos := hn.2
  have hbal := upc_formula hn
  have h3in : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hpos.ne'⟩
  have hf3_pos : 1 ≤ n.factorization 3 := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hpos.ne' h3
  have h3ndvd : ¬ 3 ∣ 1 + 3 ^ n.factorization 3 := by
    intro hd
    have hpow : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by omega)
    exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  rw [← Finset.mul_prod_erase n.primeFactors _ h3in] at hbal
  have hv := congrArg (fun m : ℕ => m.factorization 3) hbal
  have h2_f3 : (2 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h3ndvd, zero_add,
    Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply, h2_f3, zero_add] at hv
  refine ⟨hv, ?_⟩
  let F := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have hF_sub : F ⊆ n.primeFactors.erase 3 := by
    intro p hp
    obtain ⟨hppf, hp2, _⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_erase.mpr ⟨?_, hppf⟩
    rintro rfl
    norm_num at hp2
  calc
    F.card = ∑ _p ∈ F, 1 := by simp
    _ ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 3 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, hp2, hodd⟩ := Finset.mem_filter.mp hp
      have hdvd := three_dvd_one_add_pow_of_mod3_eq2_odd hp2 hodd
      exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp hdvd
    _ ≤ ∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3 :=
      Finset.sum_le_sum_of_subset hF_sub
    _ = n.factorization 3 := hv

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6.H2 := by
  intro h1 h2
  let Small : Set ℕ := ({6, 60, 90} : Finset ℕ)
  refine (Small.toFinite.union h2).subset ?_
  rintro n ⟨hn, h3⟩
  rcases le_or_gt n.primeFactors.card 4 with hle4 | hge5
  · left
    rcases h1 n hn h3 hle4 with rfl | rfl | rfl <;> simp [Small]
  · right
    obtain ⟨ha1, hseed, hcard⟩ := upc_two_structure hn
    obtain ⟨hcons, hcap⟩ := graham_three_adic_conservation hn h3
    exact ⟨hn, h3, hge5, ha1, hseed, hcard, hcons, hcap⟩

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3
