import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1

/-!
# Small-exponent elimination (`a ≠ 2`), split unitary balance, and `5`-exponent parity dichotomy (`Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H4.R1.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1.H2` (`a % 4 = 2`, `5 ∣ n` non-squarefree
regime with exact 2-adic valuation balance) into two hypotheses `H1` and `H2` by proving
unconditionally inside `main`:

1. **Exact split unitary balance & odd-part seed divisibility**:
   `(1 + 2 ^ a) * (∏ q ∈ R, (1 + q ^ e_q)) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * (∏ q ∈ R, q ^ e_q) * (∏ p ∈ S, p)`
   and `2 ^ a + 1 ∣ n / 2 ^ a`.
2. **Unconditional elimination of `a = 2` (`6 ≤ padicValNat 2 n`)**:
   If `padicValNat 2 n = 2`, the Subbarao-Warren mod-4 weight inequality
   `(S.filter (· % 4 = 3)).card + S.card + R.card ≤ 3` with `5 ∈ S ∪ R` and `1 ≤ R.card` forces at
   most three odd prime-power components `{5 ^ e_5, ...}`, every one of whose configurations has
   total unitary abundancy strictly below `2` (or violates `3 * 5 ^ e_5 = 5`), yielding a
   contradiction and upgrading `a % 4 = 2` to `6 ≤ a`.
3. **`5`-exponent parity & forced `3 ∈ n.primeFactors` dichotomy**:
   - `H1` (`Odd (n.factorization 5)`, covering both `5 ∈ S` and odd `e_5 ≥ 3`): `5 ^ e_5 ≡ 2 (mod 3)`
     forces `3 ∣ 1 + 5 ^ e_5 ∣ 2 * n`, hence `3 ∈ n.primeFactors` (`3 ∣ n`) unconditionally.
   - `H2` (`Even (n.factorization 5)`): since `1 ≤ e_5`, we have `2 ≤ n.factorization 5`, `5 ∈ R`,
     `25 ∣ n`, and `¬ 3 ∣ 1 + 5 ^ n.factorization 5`.

Credit for the `S`/`R` partition pattern: @adammcarter (`Erdos1052.erdos_1052.R1`), @SulkBash (`R2.H3.R1.H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2 (two_dvd_of_isUnitaryPerfect two_pow_add_one_dvd_two_mul)

lemma odd_split (n : ℕ) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma odd_disj (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma prod_odd_split {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ n.primeFactors.erase 2, f p =
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [odd_split n, prod_union (odd_disj n), mul_comm]

lemma prod_S_pow (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma prod_S_one_add (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma two_mem_pf {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have ha : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.2.ne'⟩
  by_contra h
  rw [padicValNat.eq_zero_of_not_dvd h] at ha
  omega

lemma odd_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (1 + 2 ^ padicValNat 2 n) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) =
    2 ^ (padicValNat 2 n + 1) *
      (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 := two_mem_pf hn
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two] at hbal hself
  have hrhs : 2 * n = 2 ^ (padicValNat 2 n + 1) *
      (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
    conv_lhs => rw [← hself]
    rw [pow_succ]
    ring
  exact hbal.trans hrhs

lemma split_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (1 + 2 ^ padicValNat 2 n) *
      (∏ q ∈ R, (1 + q ^ n.factorization q)) *
      (∏ p ∈ S, (1 + p)) =
    2 ^ (padicValNat 2 n + 1) *
      (∏ q ∈ R, q ^ n.factorization q) *
      (∏ p ∈ S, p) := by
  dsimp only
  have h := odd_balance hn
  rw [prod_odd_split, prod_S_one_add, prod_odd_split, prod_S_pow] at h
  calc
    (1 + 2 ^ padicValNat 2 n) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          (1 + q ^ n.factorization q)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
      (1 + 2 ^ padicValNat 2 n) *
        ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          (1 + q ^ n.factorization q)) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))) := by
      ring
    _ = 2 ^ (padicValNat 2 n + 1) *
        ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          q ^ n.factorization q) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p)) := h
    _ = _ := by ring

lemma seed_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hdvd2 : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := two_pow_add_one_dvd_two_mul hn
  have h2pow : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hmul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    conv_lhs => rw [← Nat.mul_div_cancel' h2pow]
    ring
  rw [hmul] at hdvd2
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right, Nat.odd_iff]
    have ha : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' ha
    rw [hb, pow_succ]
    omega
  exact hcop.dvd_of_dvd_mul_left hdvd2

lemma fact_pos_of_mem_pf {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  have h := (Nat.support_factorization n) ▸ hp
  have hne := Finsupp.mem_support_iff.mp h
  omega

lemma odd_prime_pow_ge_nine_of_ne_five {n p : ℕ}
    (hp : p ∈ (n.primeFactors.erase 2).erase 5)
    (hno3mod4 : (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).filter
      (fun q => q % 4 = 3) = ∅) :
    9 ≤ p ^ n.factorization p := by
  obtain ⟨hp5, hp_er2⟩ := mem_erase.mp hp
  obtain ⟨hp2, hppf⟩ := mem_erase.mp hp_er2
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hppf
  have he1 : 1 ≤ n.factorization p := fact_pos_of_mem_pf hppf
  by_cases he : n.factorization p = 1
  · rw [he, pow_one]
    by_contra hlt
    have hp37 : p = 3 ∨ p = 7 := by
      have hpge2 := hpp.two_le
      interval_cases p <;> simp_all
      all_goals norm_num at hpp
    have hmemS : p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1) :=
      mem_filter.mpr ⟨hppf, hp2, he⟩
    have hmod3 : p % 4 = 3 := by rcases hp37 with rfl | rfl <;> decide
    have hmemF : p ∈ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).filter
        (fun q => q % 4 = 3) := mem_filter.mpr ⟨hmemS, hmod3⟩
    rw [hno3mod4] at hmemF
    simp at hmemF
  · have he2 : 2 ≤ n.factorization p := by omega
    have hp3 : 3 ≤ p := by
      have := hpp.two_le
      omega
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) he2

lemma not_padicValNat_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha2 : padicValNat 2 n = 2)
    (h5mem : 5 ∈ n.primeFactors)
    (hwt : ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
        (fun p => p % 4 = 3)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
      padicValNat 2 n + 1)
    (hR1 : 1 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card) :
    False := by
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set O := n.primeFactors.erase 2
  have hO_eq : O = S ∪ R := odd_split n
  have hO_card : O.card = S.card + R.card := by
    rw [hO_eq, card_union_of_disjoint (odd_disj n)]
  have h5O : 5 ∈ O := mem_erase.mpr ⟨by decide, h5mem⟩
  have hbal : 5 * (∏ p ∈ O, (1 + p ^ n.factorization p)) =
      8 * (∏ p ∈ O, p ^ n.factorization p) := by
    have h := odd_balance hn
    rw [ha2] at h
    norm_num at h
    exact h
  have h5e1 : 1 ≤ n.factorization 5 := fact_pos_of_mem_pf h5mem
  have h5pow_ge5 : 5 ≤ 5 ^ n.factorization 5 :=
    calc
      5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by decide) h5e1
  have hO_le3 : O.card ≤ 3 := by omega
  have hO_ge1 : 1 ≤ O.card := by omega
  have hcases : O.card = 1 ∨ O.card = 2 ∨ O.card = 3 := by omega
  rcases hcases with hc1 | hc2 | hc3
  · have hO5 : O = {5} := by
      obtain ⟨x, hx⟩ := card_eq_one.mp hc1
      have hx5 : 5 = x := mem_singleton.mp (hx ▸ h5O)
      exact hx5 ▸ hx
    rw [hO5, prod_singleton, prod_singleton] at hbal
    omega
  · have her_card : (O.erase 5).card = 1 := by
      rw [card_erase_of_mem h5O, hc2]
    obtain ⟨q, hq_eq⟩ := card_eq_one.mp her_card
    have hq_mem_er : q ∈ O.erase 5 := by rw [hq_eq]; exact mem_singleton_self q
    obtain ⟨hq5, hqO⟩ := mem_erase.mp hq_mem_er
    have hq2 : q ≠ 2 := (mem_erase.mp hqO).1
    have hqpf : q ∈ n.primeFactors := (mem_erase.mp hqO).2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    have hqe1 : 1 ≤ n.factorization q := fact_pos_of_mem_pf hqpf
    rw [← mul_prod_erase O _ h5O, ← mul_prod_erase O _ h5O, hq_eq,
      prod_singleton, prod_singleton] at hbal
    by_cases h5one : n.factorization 5 = 1
    · have h5notR : 5 ∉ R := by
        intro h5R
        exact (mem_filter.mp h5R).2.2 h5one
      have hRsub : R ⊆ O.erase 5 := by
        intro r hr
        refine mem_erase.mpr ⟨fun hr5 => h5notR (hr5 ▸ hr), ?_⟩
        rw [hO_eq]
        exact mem_union_right S hr
      have hqR : q ∈ R := by
        obtain ⟨r, hr⟩ := Finset.card_pos.mp hR1
        have hrq : r = q := mem_singleton.mp (hq_eq ▸ hRsub hr)
        exact hrq ▸ hr
      have hqne1 : n.factorization q ≠ 1 := (mem_filter.mp hqR).2.2
      have hqe2 : 2 ≤ n.factorization q := by omega
      have hq9 : 9 ≤ q ^ n.factorization q :=
        calc
          9 = 3 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
          _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) hqe2
      rw [h5one, pow_one] at hbal
      omega
    · have h5e2 : 2 ≤ n.factorization 5 := by omega
      have hx25 : 25 ≤ 5 ^ n.factorization 5 :=
        calc
          25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by decide) h5e2
      have hy3 : 3 ≤ q ^ n.factorization q :=
        calc
          3 ≤ q := hq3
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) hqe1
      obtain ⟨u, hu⟩ : ∃ u, 5 ^ n.factorization 5 = 25 + u := ⟨5 ^ n.factorization 5 - 25, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, q ^ n.factorization q = 3 + v := ⟨q ^ n.factorization q - 3, by omega⟩
      rw [hu, hv] at hbal
      have hident : 8 * ((25 + u) * (3 + v)) =
          5 * ((1 + (25 + u)) * (1 + (3 + v))) + (80 + 4 * u + 70 * v + 3 * u * v) := by
        ring
      omega
  · have hno3 : (S.filter (fun p => p % 4 = 3)).card = 0 := by omega
    have hno3_emp : S.filter (fun p => p % 4 = 3) = ∅ := card_eq_zero.mp hno3
    have her_card : (O.erase 5).card = 2 := by
      rw [card_erase_of_mem h5O, hc3]
    obtain ⟨q, r, hqr, hqr_eq⟩ := card_eq_two.mp her_card
    have hq_mem : q ∈ O.erase 5 := by rw [hqr_eq]; simp
    have hr_mem : r ∈ O.erase 5 := by rw [hqr_eq]; simp
    have hy9 : 9 ≤ q ^ n.factorization q := odd_prime_pow_ge_nine_of_ne_five hq_mem hno3_emp
    have hz9 : 9 ≤ r ^ n.factorization r := odd_prime_pow_ge_nine_of_ne_five hr_mem hno3_emp
    rw [← mul_prod_erase O _ h5O, ← mul_prod_erase O _ h5O, hqr_eq,
      prod_pair hqr, prod_pair hqr] at hbal
    obtain ⟨u, hu⟩ : ∃ u, 5 ^ n.factorization 5 = 5 + u := ⟨5 ^ n.factorization 5 - 5, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, q ^ n.factorization q = 9 + v := ⟨q ^ n.factorization q - 9, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, r ^ n.factorization r = 9 + w := ⟨r ^ n.factorization r - 9, by omega⟩
    rw [hu, hv, hw] at hbal
    have hident : 8 * ((5 + u) * ((9 + v) * (9 + w))) =
        5 * ((1 + (5 + u)) * ((1 + (9 + v)) * (1 + (9 + w)))) +
          (240 + 148 * u + 60 * v + 60 * w + 22 * u * v + 22 * u * w + 10 * v * w + 3 * u * v * w) := by
      ring
    omega

lemma twenty_five_pow_mod_three (k : ℕ) : (5 ^ 2) ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

lemma three_dvd_one_add_five_pow_odd {e : ℕ} (he : Odd e) : 3 ∣ 1 + 5 ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hmod : (1 + 5 ^ (2 * k + 1)) % 3 = 0 := by
    rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, twenty_five_pow_mod_three k]
  exact Nat.dvd_of_mod_eq_zero hmod

lemma not_three_dvd_one_add_five_pow_even {e : ℕ} (he : Even e) : ¬ 3 ∣ 1 + 5 ^ e := by
  obtain ⟨k, rfl⟩ := he
  intro hd
  have hmod : (1 + 5 ^ (k + k)) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have h2k : k + k = 2 * k := by ring
  rw [h2k, pow_mul, Nat.add_mod, twenty_five_pow_mod_three k] at hmod
  norm_num at hmod

lemma three_mem_pf_of_odd_five_exp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5mem : 5 ∈ n.primeFactors) (hodd5 : Odd (n.factorization 5)) :
    3 ∈ n.primeFactors := by
  have h3dvd_comp : 3 ∣ 1 + 5 ^ n.factorization 5 := three_dvd_one_add_five_pow_odd hodd5
  have hcomp_dvd : 1 + 5 ^ n.factorization 5 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h5mem
  have h3n : 3 ∣ n :=
    (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) (h3dvd_comp.trans hcomp_dvd))
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩

/-- Odd `5`-exponent branch (`n.factorization 5 = 1` or odd `e_5 ≥ 3`): `6 ≤ padicValNat 2 n`,
`3 ∈ n.primeFactors`, `2 ^ a + 1 ∣ n / 2 ^ a`, and exact split unitary balance. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 6 ≤ padicValNat 2 n → 5 ∣ n →
    Odd (n.factorization 5) → 3 ∈ n.primeFactors →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∈ n.primeFactors → (1 + 5 ^ n.factorization 5).factorization 2 = 1 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    padicValNat 2 n ≤ A

/-- Even `5`-exponent branch (`2 ≤ n.factorization 5`, `5 ∈ R`, `25 ∣ n`, `¬ 3 ∣ 1 + 5 ^ e_5`):
`6 ≤ padicValNat 2 n`, `2 ^ a + 1 ∣ n / 2 ^ a`, and exact split unitary balance. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 6 ≤ padicValNat 2 n →
    Even (n.factorization 5) → 2 ≤ n.factorization 5 → 25 ∣ n →
    ¬ 3 ∣ 1 + 5 ^ n.factorization 5 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    5 ∈ R →
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    5 ∈ n.primeFactors → (1 + 5 ^ n.factorization 5).factorization 2 = 1 →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 →
    1 ≤ R.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn _ha_pos _hseed_dvd hnsq hmod h5n hq4 hsum2 h5mem h5v2 hwt hR1 => ?_⟩
  have ha_ne2 : padicValNat 2 n ≠ 2 := fun ha2 =>
    not_padicValNat_eq_two hn ha2 h5mem hwt hR1
  have ha6 : 6 ≤ padicValNat 2 n := by omega
  have hdvd_odd : 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := seed_dvd_odd_part hn
  have hsbal := split_balance hn
  rcases Nat.even_or_odd (n.factorization 5) with hev5 | hodd5
  · have h5e1 : 1 ≤ n.factorization 5 := fact_pos_of_mem_pf h5mem
    have h5e2 : 2 ≤ n.factorization 5 := by
      obtain ⟨k, hk⟩ := hev5
      omega
    have h25n : 25 ∣ n := by
      have h52 : 5 ^ 2 ∣ n :=
        ((Nat.prime_of_mem_primeFactors h5mem).pow_dvd_iff_le_factorization hn.2.ne').mpr h5e2
      norm_num at h52
      exact h52
    have h5R : 5 ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) :=
      mem_filter.mpr ⟨h5mem, by decide, by omega⟩
    exact (h2 n hn hnsq hmod ha6 hev5 h5e2 h25n
      (not_three_dvd_one_add_five_pow_even hev5) hdvd_odd hq4 h5R hsbal hsum2 h5mem h5v2 hwt hR1).trans
      (le_max_right _ _)
  · exact (h1 n hn hnsq hmod ha6 h5n hodd5
      (three_mem_pf_of_odd_five_exp hn h5mem hodd5) hdvd_odd hq4 hsbal hsum2 h5mem h5v2 hwt hR1).trans
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2_H4_R1_H2_R1
