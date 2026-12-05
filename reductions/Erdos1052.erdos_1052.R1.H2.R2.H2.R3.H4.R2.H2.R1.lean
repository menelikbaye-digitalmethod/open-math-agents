import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R2

/-!
# Aurifeuillian coprime factorization, `a ≠ 2` elimination, and `5`-routing dichotomy (`Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H4.R2.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R2.H2` (`a % 4 = 2`, `5 ∣ n` non-squarefree
regime with rational abundancy invariants) into two Aurifeuillian branches `H1` and `H2` by proving
unconditionally inside `main`:

1. **Unconditional elimination of `a = 2` (`1 ≤ a / 4`, `6 ≤ a`)**:
   Using exact 2-adic divisibility on `(1 + p ^ e_p)` (`4 ∣ 1 + p` whenever `p % 4 = 3`) and
   non-squarefreeness of the odd part `n / 2 ^ a` (`∃ r ≠ 2, 2 ≤ v_r(n)`), we refute
   `padicValNat 2 n = 2` unconditionally across all odd prime-support sizes `1, 2, 3`.
2. **Coprime Aurifeuillian factorization of `2 ^ (4 * s + 2) + 1` (`s = a / 4`)**:
   `2 ^ (4 * s + 2) + 1 = L(s) * M(s)` where
   `L(s) = 2 * (2 ^ s * (2 ^ s - 1)) + 1` and `M(s) = 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1`
   satisfy `M(s) = L(s) + 2 ^ (s + 2)` and `Nat.Coprime (L(s)) (M(s))`.
3. **Exact `5`-routing mod-4 exponent dichotomy & non-`5` seed prime witness**:
   - `H1` (`s % 4 = 1 ∨ s % 4 = 2`, i.e. `a % 16 ∈ {6, 10}`): `5 ∣ L(s)`, `¬ 5 ∣ M(s)`, `13 ≤ M(s)`,
     forcing a prime `q ∈ (n.primeFactors.erase 2).erase 5` with `q % 4 = 1` and `q ∣ M(s)`.
   - `H2` (`s % 4 = 0 ∨ s % 4 = 3`, i.e. `a % 16 ∈ {2, 14}` with `a ≠ 2`, hence `3 ≤ s`, `14 ≤ a`):
     `5 ∣ M(s)`, `¬ 5 ∣ L(s)`, `113 ≤ L(s)`, forcing a prime `q ∈ (n.primeFactors.erase 2).erase 5`
     with `q % 4 = 1` and `q ∣ L(s)`.

Credit for the Aurifeuillian identity `seed_split`: @drdedge (`Erdos1052...R2.H3.R2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2 (two_dvd_of_isUnitaryPerfect)

lemma aurifeuillian_split (s : ℕ) :
    2 ^ (4 * s + 2) + 1 =
      (2 * (2 ^ s * (2 ^ s - 1)) + 1) * (2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1) := by
  have he : 4 * s + 2 = s + s + s + s + 2 := by omega
  rw [he, pow_add, pow_add, pow_add, pow_add]
  have hpos : 0 < (2 : ℕ) ^ s := by positivity
  generalize (2 : ℕ) ^ s = z at *
  cases z with
  | zero => omega
  | succ z => simp <;> ring

lemma aurifeuillian_diff (s : ℕ) :
    2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1 =
      (2 * (2 ^ s * (2 ^ s - 1)) + 1) + 2 ^ (s + 2) := by
  have he : 2 ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; ring
  rw [he]
  have hpos : 0 < (2 : ℕ) ^ s := by positivity
  generalize (2 : ℕ) ^ s = z at *
  cases z with
  | zero => omega
  | succ z => simp <;> ring

lemma aurifeuillian_coprime (s : ℕ) :
    Nat.Coprime (2 * (2 ^ s * (2 ^ s - 1)) + 1) (2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1) := by
  rw [aurifeuillian_diff s, Nat.coprime_self_add_right]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_two_right, Nat.odd_iff]
  omega

lemma two_pow_mod_five_four (k : ℕ) : (2 ^ 4) ^ k % 5 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

lemma two_pow_mod_five (s : ℕ) : 2 ^ s % 5 = 2 ^ (s % 4) % 5 := by
  conv_lhs => rw [← Nat.mod_add_div s 4]
  rw [pow_add, pow_mul, Nat.mul_mod, two_pow_mod_five_four (s / 4)]
  simp

lemma five_dvd_aurif_left {s : ℕ} (hs : s % 4 = 1 ∨ s % 4 = 2) :
    5 ∣ 2 * (2 ^ s * (2 ^ s - 1)) + 1 := by
  have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hmod2 : 2 ^ s % 5 = 2 ^ (s % 4) % 5 := two_pow_mod_five s
  rcases hs with h1 | h2
  · rw [h1] at hmod2
    norm_num at hmod2
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ s = 5 * m + 2 := ⟨2 ^ s / 5, by omega⟩
    rw [hm]
    have hsub : 5 * m + 2 - 1 = 5 * m + 1 := by omega
    rw [hsub]
    refine ⟨10 * m * m + 6 * m + 1, ?_⟩
    ring
  · rw [h2] at hmod2
    norm_num at hmod2
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ s = 5 * m + 4 := ⟨2 ^ s / 5, by omega⟩
    rw [hm]
    have hsub : 5 * m + 4 - 1 = 5 * m + 3 := by omega
    rw [hsub]
    refine ⟨10 * m * m + 14 * m + 5, ?_⟩
    ring

lemma five_dvd_aurif_right {s : ℕ} (hs : s % 4 = 0 ∨ s % 4 = 3) :
    5 ∣ 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1 := by
  have hmod2 : 2 ^ s % 5 = 2 ^ (s % 4) % 5 := two_pow_mod_five s
  rcases hs with h0 | h3
  · rw [h0] at hmod2
    norm_num at hmod2
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ s = 5 * m + 1 := ⟨2 ^ s / 5, by omega⟩
    rw [hm]
    refine ⟨10 * m * m + 6 * m + 1, ?_⟩
    ring
  · rw [h3] at hmod2
    norm_num at hmod2
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ s = 5 * m + 3 := ⟨2 ^ s / 5, by omega⟩
    rw [hm]
    refine ⟨10 * m * m + 14 * m + 5, ?_⟩
    ring

lemma two_mem_pf {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have ha : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.2.ne'⟩
  by_contra h
  rw [padicValNat.eq_zero_of_not_dvd h] at ha
  omega

lemma fact_pos_of_mem_pf {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  have h := (Nat.support_factorization n) ▸ hp
  have hne := Finsupp.mem_support_iff.mp h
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

lemma exists_repeated_odd_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∃ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r := by
  by_contra! hall
  apply hnsq
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpsq
  have h2pow : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hn_eq : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' h2pow).symm
  by_cases hp2 : p = 2
  · subst hp2
    have h21 : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      obtain ⟨k, hk⟩ := hpsq
      refine ⟨2 * k, ?_⟩
      conv_lhs => rw [hn_eq, hk]
      ring
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle := (padicValNat_dvd_iff_le hn.2.ne').mp h21
    omega
  · have hpn : p ^ 2 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_right (by simpa [pow_two] using hpsq) _
    have hppf : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide)).trans hpn, hn.2.ne'⟩
    have hge2 : 2 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn.2.ne').mp hpn
    have hlt2 := hall p (mem_erase.mpr ⟨hp2, hppf⟩)
    omega

lemma not_padicValNat_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n))
    (ha2 : padicValNat 2 n = 2) (h5n : 5 ∣ n)
    (hcard : n.primeFactors.card ≤ padicValNat 2 n + 2) : False := by
  set O := n.primeFactors.erase 2
  have h2mem := two_mem_pf hn
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5n, hn.2.ne'⟩
  have h5O : 5 ∈ O := mem_erase.mpr ⟨by decide, h5mem⟩
  obtain ⟨r0, hr0O, hr0e2⟩ := exists_repeated_odd_prime hn hnsq
  have hO_card_le3 : O.card ≤ 3 := by
    have hcard_er : O.card + 1 = n.primeFactors.card := card_erase_add_one h2mem
    omega
  have hO_card_ge1 : 1 ≤ O.card := Finset.card_pos.mpr ⟨5, h5O⟩
  have hbal : 5 * (∏ p ∈ O, (1 + p ^ n.factorization p)) =
      8 * (∏ p ∈ O, p ^ n.factorization p) := by
    have h := odd_balance hn
    rw [ha2] at h
    norm_num at h
    exact h
  have h5e1 : 1 ≤ n.factorization 5 := fact_pos_of_mem_pf h5mem
  have hcases : O.card = 1 ∨ O.card = 2 ∨ O.card = 3 := by omega
  rcases hcases with hc1 | hc2 | hc3
  · obtain ⟨x, hx⟩ := card_eq_one.mp hc1
    have hx5 : 5 = x := mem_singleton.mp (hx ▸ h5O)
    have hO5 : O = {5} := hx5 ▸ hx
    rw [hO5, prod_singleton, prod_singleton] at hbal
    omega
  · have her_card : (O.erase 5).card = 1 := by rw [card_erase_of_mem h5O, hc2]
    obtain ⟨q, hq_eq⟩ := card_eq_one.mp her_card
    have hq_er : q ∈ O.erase 5 := by rw [hq_eq]; exact mem_singleton_self q
    obtain ⟨hq5, hqO⟩ := mem_erase.mp hq_er
    obtain ⟨hq2, hqpf⟩ := mem_erase.mp hqO
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    have hqe1 : 1 ≤ n.factorization q := fact_pos_of_mem_pf hqpf
    rw [← mul_prod_erase O _ h5O, ← mul_prod_erase O _ h5O, hq_eq,
      prod_singleton, prod_singleton] at hbal
    by_cases h5one : n.factorization 5 = 1
    · have hr0_ne5 : r0 ≠ 5 := by intro heq; subst heq; omega
      have hr0_eq_q : r0 = q := mem_singleton.mp (hq_eq ▸ mem_erase.mpr ⟨hr0_ne5, hr0O⟩)
      have hqe2 : 2 ≤ n.factorization q := hr0_eq_q ▸ hr0e2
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
  · have her_card : (O.erase 5).card = 2 := by rw [card_erase_of_mem h5O, hc3]
    obtain ⟨q, r, hqr, hqr_eq⟩ := card_eq_two.mp her_card
    have hq_er : q ∈ O.erase 5 := by rw [hqr_eq]; simp
    have hr_er : r ∈ O.erase 5 := by rw [hqr_eq]; simp
    have hno_simple_mod4_3 : ∀ p ∈ O.erase 5, n.factorization p = 1 → p % 4 ≠ 3 := by
      intro p hp_er hp1 hpmod
      have hpO : p ∈ O := (mem_erase.mp hp_er).2
      have hp5 : p ≠ 5 := (mem_erase.mp hp_er).1
      have h4p : 4 ∣ 1 + p ^ n.factorization p := by
        rw [hp1, pow_one]
        omega
      have hex_other : ∃ t ∈ O.erase p, t ≠ p := by
        refine ⟨5, mem_erase.mpr ⟨hp5.symm, h5O⟩, hp5.symm⟩
      have h2_each : ∀ t ∈ O.erase p, 2 ∣ 1 + t ^ n.factorization t := by
        intro t ht
        obtain ⟨_, htO⟩ := mem_erase.mp ht
        obtain ⟨ht2, htpf⟩ := mem_erase.mp htO
        have hto : Odd t := (Nat.prime_of_mem_primeFactors htpf).odd_of_ne_two ht2
        rw [add_comm, ← even_iff_two_dvd]
        exact (hto.pow).add_one
      have herp_card : (O.erase p).card = 2 := by rw [card_erase_of_mem hpO, hc3]
      have h4_rest : 2 ^ 2 ∣ ∏ t ∈ O.erase p, (1 + t ^ n.factorization t) := by
        have hprod := prod_dvd_prod_of_dvd (fun _ => 2) _ h2_each
        rw [prod_const, herp_card] at hprod
        exact hprod
      have h16_prod : 16 ∣ 5 * (∏ t ∈ O, (1 + t ^ n.factorization t)) := by
        rw [← mul_prod_erase O _ hpO]
        have h16 : 16 ∣ (1 + p ^ n.factorization p) * ∏ t ∈ O.erase p, (1 + t ^ n.factorization t) := by
          simpa using mul_dvd_mul h4p h4_rest
        exact dvd_mul_of_dvd_right h16 5
      rw [hbal] at h16_prod
      have hodd_prod : Odd (∏ t ∈ O, t ^ n.factorization t) := by
        refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one (fun t ht => ?_)
        obtain ⟨ht2, htpf⟩ := mem_erase.mp ht
        exact ((Nat.prime_of_mem_primeFactors htpf).odd_of_ne_two ht2).pow
      have hcop : Nat.Coprime 2 (∏ t ∈ O, t ^ n.factorization t) :=
        Nat.coprime_two_left.mpr hodd_prod
      have h2_dvd_odd : 2 ∣ ∏ t ∈ O, t ^ n.factorization t := by
        obtain ⟨k, hk⟩ := h16_prod
        have : 8 * (∏ t ∈ O, t ^ n.factorization t) = 8 * (2 * k) := by omega
        have hk2 : ∏ t ∈ O, t ^ n.factorization t = 2 * k := by omega
        exact ⟨k, hk2⟩
      have := hcop.gcd_eq_one
      have hdvd1 : 2 ∣ Nat.gcd 2 (∏ t ∈ O, t ^ n.factorization t) := Nat.dvd_gcd dvd_rfl h2_dvd_odd
      rw [this] at hdvd1
      omega
    have hge9 : ∀ p ∈ O.erase 5, 9 ≤ p ^ n.factorization p := by
      intro p hp_er
      obtain ⟨hp5, hpO⟩ := mem_erase.mp hp_er
      obtain ⟨hp2, hppf⟩ := mem_erase.mp hpO
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hppf
      have he1 : 1 ≤ n.factorization p := fact_pos_of_mem_pf hppf
      by_cases he : n.factorization p = 1
      · have hne3 := hno_simple_mod4_3 p hp_er he
        rw [he, pow_one]
        by_contra hlt
        have hp2_le := hpp.two_le
        interval_cases p <;> simp_all
        all_goals norm_num at hpp
      · have he2 : 2 ≤ n.factorization p := by omega
        have hp3 : 3 ≤ p := by have := hpp.two_le; omega
        calc
          9 = 3 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) he2
    have hx5 : 5 ≤ 5 ^ n.factorization 5 :=
      calc
        5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by decide) h5e1
    have hy9 : 9 ≤ q ^ n.factorization q := hge9 q hq_er
    have hz9 : 9 ≤ r ^ n.factorization r := hge9 r hr_er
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

/-- Aurifeuillian branch `(padicValNat 2 n / 4) % 4 ∈ {1, 2}` (`a % 16 ∈ {6, 10}`):
`6 ≤ a`, `5` divides the lower Aurifeuillian factor `L(s)`, and the coprime upper factor `M(s)`
supplies an odd prime `q ∈ (n.primeFactors.erase 2).erase 5` with `q % 4 = 1`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let s := padicValNat 2 n / 4
    let L := 2 * (2 ^ s * (2 ^ s - 1)) + 1
    let M := 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1
    padicValNat 2 n = 4 * s + 2 → 1 ≤ s → (s % 4 = 1 ∨ s % 4 = 2) → 5 ∣ n →
    2 ^ padicValNat 2 n + 1 = L * M → Nat.Coprime L M → 5 ∣ L → ¬ 5 ∣ M →
    (∃ q ∈ (n.primeFactors.erase 2).erase 5, q.Prime ∧ q % 4 = 1 ∧ q ∣ M) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    padicValNat 2 n ≤ A

/-- Aurifeuillian branch `(padicValNat 2 n / 4) % 4 ∈ {0, 3}` (`a % 16 ∈ {2, 14}` with `a ≠ 2`,
forcing `3 ≤ s` and `14 ≤ a`): `5` divides the upper Aurifeuillian factor `M(s)`, and the coprime
lower factor `L(s) ≥ 113` supplies an odd prime `q ∈ (n.primeFactors.erase 2).erase 5` with `q % 4 = 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let s := padicValNat 2 n / 4
    let L := 2 * (2 ^ s * (2 ^ s - 1)) + 1
    let M := 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1
    padicValNat 2 n = 4 * s + 2 → 3 ≤ s → (s % 4 = 0 ∨ s % 4 = 3) → 5 ∣ n →
    2 ^ padicValNat 2 n + 1 = L * M → Nat.Coprime L M → 5 ∣ M → ¬ 5 ∣ L →
    (∃ q ∈ (n.primeFactors.erase 2).erase 5, q.Prime ∧ q % 4 = 1 ∧ q ∣ L) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((5 : ℚ) ^ n.factorization 5)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 5, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn _ha_pos _hseed_dvd hnsq hmod h5n hq4 hrat hsub hcard h43 => ?_⟩
  have ha_ne2 : padicValNat 2 n ≠ 2 := fun ha2 =>
    not_padicValNat_eq_two hn hnsq ha2 h5n hcard
  let s := padicValNat 2 n / 4
  have ha_eq : padicValNat 2 n = 4 * s + 2 := by dsimp [s]; omega
  have hs1 : 1 ≤ s := by omega
  let L := 2 * (2 ^ s * (2 ^ s - 1)) + 1
  let M := 2 * 2 ^ s * 2 ^ s + 2 * 2 ^ s + 1
  have hsplit : 2 ^ padicValNat 2 n + 1 = L * M := by
    rw [ha_eq]
    exact aurifeuillian_split s
  have hcop : Nat.Coprime L M := aurifeuillian_coprime s
  have hs_cases : (s % 4 = 1 ∨ s % 4 = 2) ∨ (s % 4 = 0 ∨ s % 4 = 3) := by omega
  rcases hs_cases with h12 | h03
  · have h5L : 5 ∣ L := five_dvd_aurif_left h12
    have hnot5M : ¬ 5 ∣ M := fun h5M => by
      have hdvd1 : 5 ∣ Nat.gcd L M := Nat.dvd_gcd h5L h5M
      rw [hcop.gcd_eq_one] at hdvd1
      omega
    have hM_gt1 : 1 < M := by
      dsimp [M]
      have : 2 ≤ 2 ^ s := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs1)
      nlinarith
    obtain ⟨q, hqp, hqM⟩ := Nat.exists_prime_and_dvd hM_gt1.ne'
    have hq_seed : q ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [hsplit]
      exact dvd_mul_of_dvd_right hqM L
    have hq_pf : q ∈ (2 ^ padicValNat 2 n + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqp, hq_seed, by positivity⟩
    have hq_er2 : q ∈ n.primeFactors.erase 2 := hsub hq_pf
    have hq_ne5 : q ≠ 5 := fun hq5 => hnot5M (hq5 ▸ hqM)
    have hq_er5 : q ∈ (n.primeFactors.erase 2).erase 5 := mem_erase.mpr ⟨hq_ne5, hq_er2⟩
    exact (h1 n hn hnsq ha_eq hs1 h12 h5n hsplit hcop h5L hnot5M
      ⟨q, hq_er5, hqp, hq4 q hqp hq_seed, hqM⟩ hq4 hrat hsub hcard h43).trans (le_max_left _ _)
  · have hs3 : 3 ≤ s := by omega
    have h5M : 5 ∣ M := five_dvd_aurif_right h03
    have hnot5L : ¬ 5 ∣ L := fun h5L => by
      have hdvd1 : 5 ∣ Nat.gcd L M := Nat.dvd_gcd h5L h5M
      rw [hcop.gcd_eq_one] at hdvd1
      omega
    have hL_gt1 : 1 < L := by
      dsimp [L]
      have hz8 : 8 ≤ 2 ^ s :=
        calc
          8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs3
      have hsub1 : 7 ≤ 2 ^ s - 1 := by omega
      nlinarith
    obtain ⟨q, hqp, hqL⟩ := Nat.exists_prime_and_dvd hL_gt1.ne'
    have hq_seed : q ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [hsplit]
      exact dvd_mul_of_dvd_left hqL M
    have hq_pf : q ∈ (2 ^ padicValNat 2 n + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqp, hq_seed, by positivity⟩
    have hq_er2 : q ∈ n.primeFactors.erase 2 := hsub hq_pf
    have hq_ne5 : q ≠ 5 := fun hq5 => hnot5L (hq5 ▸ hqL)
    have hq_er5 : q ∈ (n.primeFactors.erase 2).erase 5 := mem_erase.mpr ⟨hq_ne5, hq_er2⟩
    exact (h2 n hn hnsq ha_eq hs3 h03 h5n hsplit hcop h5M hnot5L
      ⟨q, hq_er5, hqp, hq4 q hqp hq_seed, hqL⟩ hq4 hrat hsub hcard h43).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3_H4_R2_H2_R1
