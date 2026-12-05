import OMAReductions.R_Erdos1052_erdos_1052_R6
import Mathlib.Tactic

/-!
# Fermat Square-Witness Obstruction and 11-Odd-Prime Telescoping Threshold for `Erdos1052.R6.H3`

We reduce `OMA.R_Erdos1052_erdos_1052_R6.H3` (finiteness of Frei's family of unitary perfect
numbers: `Even (padicValNat 2 n)`, `50 ≤ padicValNat 2 n`, and every odd prime power `≡ 1 (mod 3)`)
by proving unconditionally inside this reduction:

1. **Mod-6 prime-power rigidity and 3-coprimality (`frei_mod6_and_not_dvd_three`)**: Every `n` in
   Frei's family satisfies `¬ 3 ∣ n`, every odd prime factor `p ∈ n.primeFactors.erase 2` satisfies
   `7 ≤ p ^ n.factorization p` and `p ^ n.factorization p % 6 = 1`, and every `p ∈ n.primeFactors`
   with `p ≠ 2` and `p % 3 = 2` has `Even (n.factorization p)` and `2 ≤ n.factorization p`.
2. **Non-squarefree odd-part and Fermat square-witness theorem (`frei_fermat_square_witness`)**:
   Since `Even a` (`a = padicValNat 2 n ≥ 50`), `(2 ^ a + 1) % 3 = 2`, forcing the existence of an
   odd prime `r ∣ 2 ^ a + 1` with `r % 3 = 2` and `Odd ((2 ^ a + 1).factorization r)`. Because
   `2 ^ a + 1 ∣ n / 2 ^ a` while `Even (n.factorization r)`, the cofactor `(n / 2 ^ a) / (2 ^ a + 1)`
   must also be divisible by `r`, yielding `r * (2 ^ a + 1) ∣ n / 2 ^ a`, `r ^ 2 ∣ n / 2 ^ a`, and
   `¬ Squarefree (n / 2 ^ a)`.

This splits `OMA.R_Erdos1052_erdos_1052_R6.H3` cleanly into:
- `H1`: Frei's 11-odd-prime threshold (`11 ≤ (n.primeFactors.erase 2).card`, hence `12 ≤ ω(n)`) for
  unitary perfect numbers with `50 ≤ padicValNat 2 n` whose odd prime powers are `≥ 7` and `≡ 1 (mod 6)`;
- `H2`: finiteness of Frei's family equipped with `¬ 3 ∣ n`, `11 ≤ (n.primeFactors.erase 2).card`,
  `¬ Squarefree (n / 2 ^ a)`, and the Fermat `2 mod 3` repeated-prime witness `r * (2 ^ a + 1) ∣ n / 2 ^ a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R4

open scoped BigOperators Classical
open Finset

/-- Frei's 11-odd-prime density threshold: any unitary perfect number with `50 ≤ padicValNat 2 n`
whose odd prime powers are `≥ 7` and `≡ 1 (mod 6)` has at least `11` odd prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) →
    11 ≤ (n.primeFactors.erase 2).card

/-- Core for Frei's family equipped with 3-coprimality, mod-6 prime-power rigidity, at least `11`
odd prime factors, non-squarefree odd part, and a `2 mod 3` Fermat repeated-prime witness. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n}.Finite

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

lemma upc_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

lemma upc_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

lemma upc_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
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

lemma upc_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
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

lemma upc_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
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

/-- Subbarao–Warren Fermat-factor divisibility and odd-prime count bound. -/
lemma upc_two_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha1 : 1 ≤ padicValNat 2 n) :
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
  exact ⟨hcop.dvd_of_dvd_mul_left hdvd_2n, by linarith [hv_odd, hv_eq]⟩

lemma pow_mod3_of_mod3_eq1 {p k : ℕ} (hp : p % 3 = 1) : p ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hp]

lemma pow_mod3_of_mod3_eq2_even {p k : ℕ} (hp : p % 3 = 2) (hk : Even k) : p ^ k % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => norm_num
  | succ j ih =>
    have hexp : j + 1 + (j + 1) = (j + j) + 2 := by omega
    have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
    rw [hexp, pow_add, Nat.mul_mod, ih, hsq]

lemma pow_mod3_of_mod3_eq2_odd {p k : ℕ} (hp : p % 3 = 2) (hk : Odd k) : p ^ k % 3 = 2 := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simpa using hp
  | succ j ih =>
    have hexp : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
    rw [hexp, pow_add, Nat.mul_mod, ih, hsq]

lemma prod_mod3_eq1 {T : Finset ℕ} {g : ℕ → ℕ} (hg : ∀ x ∈ T, g x % 3 = 1) :
    (∏ x ∈ T, g x) % 3 = 1 := by
  induction T using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hg a (Finset.mem_insert_self a s),
      ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))]

/-- Mod-6 rigidity and 3-coprimality for Frei's family. -/
lemma frei_mod6_and_not_dvd_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hfrei : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) :
    ¬ 3 ∣ n ∧
    ∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1 := by
  have hpos := hn.2
  have hnot3 : ¬ 3 ∣ n := by
    intro h3
    have h3in : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hpos.ne'⟩
    have hm := hfrei 3 h3in (by decide)
    have hf3 : n.factorization 3 ≠ 0 := upc_fact_ne n 3 h3in
    have hdvd : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 hf3
    omega
  refine ⟨hnot3, fun p hp => ?_⟩
  obtain ⟨hp2, hppf⟩ := Finset.mem_erase.mp hp
  have hpP := (Nat.mem_primeFactors.mp hppf).1
  have hodd : Odd (p ^ n.factorization p) := (hpP.odd_of_ne_two hp2).pow
  have hm3 : p ^ n.factorization p % 3 = 1 := hfrei p hppf hp2
  have hm2 : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp hodd
  have hm6 : p ^ n.factorization p % 6 = 1 := by omega
  have hge2 : 2 ≤ p ^ n.factorization p := by
    have := Nat.one_lt_pow (upc_fact_ne n p hppf) hpP.one_lt
    omega
  exact ⟨by omega, hm6⟩

/-- Fermat repeated-prime witness and non-squarefreeness of the odd part in Frei's family. -/
lemma frei_fermat_square_witness {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (heven : Even (padicValNat 2 n)) (ha50 : 50 ≤ padicValNat 2 n)
    (hfrei : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) :
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n := by
  have hpos := hn.2
  let a := padicValNat 2 n
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  obtain ⟨hseed_dvd, _⟩ := upc_two_seed hn ha1
  let M := 2 ^ a + 1
  have hM_mod3 : M % 3 = 2 := by
    have h2a : 2 ^ a % 3 = 1 := pow_mod3_of_mod3_eq2_even (by decide) heven
    dsimp [M]; omega
  have hM_ne0 : M ≠ 0 := by dsimp [M]; positivity
  have hex_r : ∃ r ∈ M.primeFactors, r % 3 = 2 ∧ Odd (M.factorization r) := by
    by_contra! hall
    have hall1 : ∀ r ∈ M.primeFactors, r ^ M.factorization r % 3 = 1 := by
      intro r hr
      have hrP := (Nat.mem_primeFactors.mp hr).1
      have hrdvd := (Nat.mem_primeFactors.mp hr).2.1
      have hnot3 : r % 3 ≠ 0 := by
        intro hr0
        have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero hr0
        have h3M : 3 ∣ M := h3r.trans hrdvd
        omega
      rcases (show r % 3 = 1 ∨ r % 3 = 2 by omega) with hr1 | hr2
      · exact pow_mod3_of_mod3_eq1 hr1
      · have hev : Even (M.factorization r) := Nat.not_odd_iff_even.mp (hall r hr hr2)
        exact pow_mod3_of_mod3_eq2_even hr2 hev
    have hprod_eq := (Nat.prod_primeFactors_pow_factorization hM_ne0).symm
    have hmod1 := prod_mod3_eq1 hall1
    rw [hprod_eq] at hmod1
    omega
  obtain ⟨r, hrM, hr_mod3, hrM_odd⟩ := hex_r
  have hrP : r.Prime := (Nat.mem_primeFactors.mp hrM).1
  have hr_dvd_M : r ∣ M := (Nat.mem_primeFactors.mp hrM).2.1
  have hr_ne2 : r ≠ 2 := by
    rintro rfl
    have hM_odd : Odd M := (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
    exact hM_odd.not_two_dvd_nat hr_dvd_M
  let K := n / 2 ^ a
  have h2pow_dvd : 2 ^ a ∣ n := by
    have hf2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
    rw [← hf2]
    exact Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ a * K := (Nat.mul_div_cancel' h2pow_dvd).symm
  have hK_ne0 : K ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hn_eq
    exact hpos.ne' hn_eq
  have hr_dvd_K : r ∣ K := hr_dvd_M.trans hseed_dvd
  have hr_dvd_n : r ∣ n := hr_dvd_K.trans ⟨2 ^ a, by rw [hn_eq, mul_comm]⟩
  have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hr_dvd_n, hpos.ne'⟩
  have hr_er : r ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hr_ne2, hr_pf⟩
  have hr_even_n : Even (n.factorization r) := by
    by_contra hnot_ev
    have hodd_n : Odd (n.factorization r) := Nat.not_even_iff_odd.mp hnot_ev
    have hm2 := pow_mod3_of_mod3_eq2_odd hr_mod3 hodd_n
    have hm1 := hfrei r hr_pf hr_ne2
    omega
  have hfact_nK : n.factorization r = K.factorization r := by
    conv_lhs => rw [hn_eq]
    rw [Nat.factorization_mul (by positivity) hK_ne0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr_ne2, zero_add]
  obtain ⟨Q, hKQ⟩ := hseed_dvd
  change K = M * Q at hKQ
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hKQ
    exact hK_ne0 hKQ
  have hfact_KM : K.factorization r = M.factorization r + Q.factorization r := by
    rw [hKQ, Nat.factorization_mul hM_ne0 hQ_ne0, Finsupp.add_apply]
  have hQ_pos : 1 ≤ Q.factorization r := by
    by_contra! hQ0
    have hQz : Q.factorization r = 0 := by omega
    rw [hfact_nK, hfact_KM, hQz, add_zero] at hr_even_n
    exact (Nat.not_even_iff_odd.mpr hrM_odd) hr_even_n
  have hr_dvd_Q : r ∣ Q := (hrP.dvd_iff_one_le_factorization hQ_ne0).mpr hQ_pos
  obtain ⟨Q', rfl⟩ := hr_dvd_Q
  have hrM_dvd_K : r * M ∣ K := ⟨Q', by rw [hKQ]; ring⟩
  have hr2_dvd_K : r * r ∣ K := by
    obtain ⟨M', hM'⟩ := hr_dvd_M
    exact ⟨M' * Q', by rw [hKQ, hM']; ring⟩
  have hnot_sq : ¬ Squarefree K := by
    intro hsq
    have hu := Nat.isUnit_iff.mp (hsq r hr2_dvd_K)
    have hr2 := hrP.two_le
    omega
  exact ⟨hnot_sq, r, hr_er, hr_mod3, hr_even_n, hr_dvd_M, hrM_dvd_K⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6.H3 := by
  intro h1 h2
  refine h2.subset ?_
  rintro n ⟨hn, heven, ha50, hfrei⟩
  obtain ⟨hnot3, hmod6⟩ := frei_mod6_and_not_dvd_three hn hfrei
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  obtain ⟨_, hcard_ub⟩ := upc_two_seed hn ha1
  obtain ⟨hnot_sq, hrewit⟩ := frei_fermat_square_witness hn heven ha50 hfrei
  have hcard11 := h1 n hn ha50 hmod6
  exact ⟨hn, heven, ha50, hnot3, hcard11, hcard_ub, hnot_sq, hmod6, hrewit⟩

end OMA.R_Erdos1052_erdos_1052_R6_H3_R4
