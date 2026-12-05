import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Credit: @LiJiaHua1024

/-!
# Kummer Cofactor-Digit Criterion, Multi-Band Carry Sieve, and Interior Prime Reduction

We reduce `OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3.H3` by unconditionally proving:
1. Window prime offset extraction (`divisor_offset`) and Kummer's single-digit cofactor carry
   divisibility criterion (`dvd_centralBinom_of_cofactor_digit`), completely eliminating both
   `Nat.centralBinom` and `Nat.«descFactorial»` from the reduced goals.
2. An elementary central-binomial Chebyshev bound `m * π(2^m, 2^(m+1)] ≤ 2^(m+1)`
   (`dyadic_prime_card`) and power-band prime quotient bound `∑ N / p ≤ 4 * N` on each band
   `p ^ r ≤ N < p ^ (r + 1)` (`band_recip_sum_le`).
3. A multi-band modular base-`p` low-digit sieve (`med_bands_cover`) summing the
   `(2 / 3) ^ (r - 1)` carry-failure decay across all intermediate bands `r₀ ≤ r ≤ d` for
   arbitrarily large `d ≥ d₀`, collapsing the moving cutoff `N < p ^ d` to a single fixed
   exponent `r₀ = 4 * c + 102` independent of `d₀`.
4. An ultra-large prime cofactor union bound (`bad_large_prime_cover`) bounding all exceptions
   with prime divisors `N < B * p` by `18 * B * π(N)`, decoupling into interior-prime cofactor
   digit density (`H1`) and the sublinear prime-counting bound `π(X) = o(X)` (`H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3

open Finset
open scoped Classical

section

private lemma divisor_offset {p n : ℕ} (hp : p.Prime) :
    ∀ w : ℕ, p ∣ n.«descFactorial» w → ∃ i < w, p ∣ n - i
  | 0, h => (hp.«not_dvd_one» (by simpa using h)).elim
  | w + 1, h => by
    rw [Nat.«descFactorial_succ»] at h
    rcases hp.dvd_mul.«mp» h with hlast | hprev
    · exact ⟨w, by omega, hlast⟩
    · obtain ⟨i, hi, hd⟩ := divisor_offset hp w hprev
      exact ⟨i, by omega, hd⟩

private lemma carry_term_eq_one {n p j : ℕ} (hp : p.Prime)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  set M := p ^ j
  set q := n / M
  set r := n % M
  have hdivmod : M * q + r = n := Nat.div_add_mod n M
  have hr_lt : r < M := Nat.«mod_lt» n hpj_pos
  have h2n_eq : 2 * n = (2 * r - M) + M * (2 * q + 1) := by
    have hmul : M * (2 * q + 1) = 2 * (M * q) + M := by ring
    omega
  have h2r_lt : 2 * r - M < M := by omega
  have hdiv2 : (2 * n) / M = 2 * q + 1 := by
    rw [h2n_eq, Nat.add_mul_div_left _ _ hpj_pos, Nat.div_eq_of_lt h2r_lt, zero_add]
  omega

private lemma dvd_centralBinom_of_carry {n p m : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hm1 : 1 ≤ m) (hcarry : p ^ m ≤ 2 * (n % p ^ m)) :
    p ∣ n.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_mul : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub, ← Nat.centralBinom_eq_two_mul_choose] at h1
    exact h1
  have hcb_ne : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hval_eq :
      n.centralBinom.factorization p + 2 * n.factorial.factorization p =
      (2 * n).factorial.factorization p := by
    have h := congrArg (fun x => x.factorization p) hcb_mul
    rw [Nat.factorization_mul (mul_ne_zero hcb_ne hfac_ne) hfac_ne,
      Nat.factorization_mul hcb_ne hfac_ne, Finsupp.add_apply, Finsupp.add_apply] at h
    omega
  have hlog_n : Nat.«log» p n < 2 * n + 1 := by
    apply Nat.«log_lt_of_lt_pow» (by omega)
    have h1 : n < 2 ^ n := Nat.«lt_two_pow_self»
    have h2 : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp.two_le n
    have h3 : p ^ n ≤ p ^ (2 * n + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hlog_2n : Nat.«log» p (2 * n) < 2 * n + 1 := by
    apply Nat.«log_lt_of_lt_pow» (by omega)
    have h1 : 2 * n < 2 ^ (2 * n) := Nat.«lt_two_pow_self»
    have h2 : 2 ^ (2 * n) ≤ p ^ (2 * n) := Nat.pow_le_pow_left hp.two_le (2 * n)
    have h3 : p ^ (2 * n) ≤ p ^ (2 * n + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  rw [Nat.factorization_def n.factorial hp, Nat.factorization_def (2 * n).factorial hp,
    padicValNat_factorial hlog_n, padicValNat_factorial hlog_2n] at hval_eq
  have hsum_eq :
      ∑ j ∈ Ico 1 (2 * n + 1), (2 * n) / p ^ j =
      2 * (∑ j ∈ Ico 1 (2 * n + 1), n / p ^ j) +
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hle : 2 * (n / p ^ j) ≤ (2 * n) / p ^ j := by
      have hpos : 0 < p ^ j := pow_pos hp.pos j
      rw [Nat.«le_div_iff_mul_le» hpos]
      have := Nat.div_mul_le_self n (p ^ j)
      linarith
    omega
  have hcb_sum : n.centralBinom.factorization p =
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by omega
  have hm_lt : m < 2 * n + 1 := by
    have h1 : m < 2 ^ m := Nat.«lt_two_pow_self»
    have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    have h3 : n % p ^ m ≤ n := Nat.«mod_le» n (p ^ m)
    omega
  have hsub : ({m} : Finset ℕ) ⊆ Ico 1 (2 * n + 1) := by
    intro x hx
    rw [mem_singleton.«mp» hx]
    exact mem_Ico.mpr ⟨hm1, hm_lt⟩
  have h1le : 1 ≤ n.centralBinom.factorization p := by
    rw [hcb_sum]
    calc 1 = ∑ j ∈ ({m} : Finset ℕ), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
          rw [sum_singleton]
          exact (carry_term_eq_one hp hcarry).symm
      _ ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
          sum_le_sum_of_subset hsub
  have hp1 : p ^ 1 ∣ n.centralBinom :=
    (hp.pow_dvd_iff_le_factorization hcb_ne).mpr h1le
  simpa only [pow_one] using hp1

private lemma dvd_centralBinom_of_cofactor_carry {n p i j : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hip : i < p) (hni : i ≤ n) (hdvd : p ∣ n - i) (hj : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (((n - i) / p) % p ^ j)) :
    p ∣ n.centralBinom := by
  let q := (n - i) / p
  have hnq : n = p * q + i := by
    have hmul : p * q = n - i := Nat.mul_div_cancel' hdvd
    omega
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hq_mod_lt : q % p ^ j < p ^ j := Nat.«mod_lt» q hpj_pos
  have hq_div : p ^ j * (q / p ^ j) + q % p ^ j = q := Nat.div_add_mod q (p ^ j)
  have hn_decomp : n = (p * (q % p ^ j) + i) + p ^ (j + 1) * (q / p ^ j) := by
    calc n = p * q + i := hnq
      _ = p * (p ^ j * (q / p ^ j) + q % p ^ j) + i := by rw [hq_div]
      _ = (p * (q % p ^ j) + i) + (p * p ^ j) * (q / p ^ j) := by ring
      _ = (p * (q % p ^ j) + i) + p ^ (j + 1) * (q / p ^ j) := by rw [pow_succ']
  have hrem_lt : p * (q % p ^ j) + i < p ^ (j + 1) := by
    have hle : q % p ^ j + 1 ≤ p ^ j := by omega
    calc p * (q % p ^ j) + i
        < p * (q % p ^ j) + p := by omega
      _ = p * (q % p ^ j + 1) := by ring
      _ ≤ p * p ^ j := Nat.mul_le_mul_left p hle
      _ = p ^ (j + 1) := (pow_succ' p j).symm
  have hn_mod : n % p ^ (j + 1) = p * (q % p ^ j) + i := by
    rw [hn_decomp, Nat.add_mul_mod_self_left, Nat.«mod_eq_of_lt» hrem_lt]
  have hcarry_next : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
    rw [hn_mod, pow_succ']
    have hmul : p * p ^ j ≤ p * (2 * (q % p ^ j)) := Nat.mul_le_mul_left p hcarry
    linarith
  exact dvd_centralBinom_of_carry hp hn (by omega) hcarry_next

private lemma digit_mul_pow_le_mod (u p s : ℕ) (hp : 0 < p) :
    ((u / p ^ s) % p) * p ^ s ≤ u % p ^ (s + 1) := by
  have hps : 0 < p ^ s := pow_pos hp s
  have hmod1 : u % p ^ s < p ^ s := Nat.«mod_lt» u hps
  have hmod2 : (u / p ^ s) % p < p := Nat.«mod_lt» (u / p ^ s) hp
  have hlt : ((u / p ^ s) % p) * p ^ s + u % p ^ s < p ^ (s + 1) := by
    have hle : ((u / p ^ s) % p + 1) * p ^ s ≤ p * p ^ s :=
      Nat.mul_le_mul_right (p ^ s) (by omega)
    have hps1 : p * p ^ s = p ^ (s + 1) := by rw [pow_succ]; ring
    nlinarith
  have hu : u = p ^ (s + 1) * ((u / p ^ s) / p) +
      (((u / p ^ s) % p) * p ^ s + u % p ^ s) := by
    have h1 := (Nat.div_add_mod u (p ^ s)).symm
    have h2 := (Nat.div_add_mod (u / p ^ s) p).symm
    calc u = p ^ s * (u / p ^ s) + u % p ^ s := h1
      _ = p ^ s * (p * ((u / p ^ s) / p) + (u / p ^ s) % p) + u % p ^ s := by
        nth_rw 1 [h2]
      _ = p ^ (s + 1) * ((u / p ^ s) / p) + (((u / p ^ s) % p) * p ^ s + u % p ^ s) := by
        rw [pow_succ]; ring
  have hmod_eq : u % p ^ (s + 1) = ((u / p ^ s) % p) * p ^ s + u % p ^ s := by
    conv_lhs => rw [hu]
    rw [Nat.mul_add_mod, Nat.«mod_eq_of_lt» hlt]
  rw [hmod_eq]
  exact Nat.«le_add_right» _ _

private lemma dvd_centralBinom_of_cofactor_digit {n p i idx : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hip : i < p) (hni : i ≤ n) (hdvd : p ∣ n - i)
    (hdig : p ≤ 2 * ((((n - i) / p) / p ^ idx) % p)) :
    p ∣ n.centralBinom := by
  let q := (n - i) / p
  have hle_mod := digit_mul_pow_le_mod q p idx hp.pos
  have hcarry : p ^ (idx + 1) ≤ 2 * (q % p ^ (idx + 1)) := by
    calc p ^ (idx + 1) = p * p ^ idx := by rw [pow_succ']
      _ ≤ (2 * ((q / p ^ idx) % p)) * p ^ idx := Nat.mul_le_mul_right (p ^ idx) hdig
      _ = 2 * (((q / p ^ idx) % p) * p ^ idx) := by ring
      _ ≤ 2 * (q % p ^ (idx + 1)) := Nat.mul_le_mul_left 2 hle_mod
  exact dvd_centralBinom_of_cofactor_carry hp hn hip hni hdvd (by omega) hcarry

private lemma small_digits_mod {p : ℕ} (_hp : 0 < p) (w h i : ℕ) (hi : i < h) :
    w % p ^ h / p ^ i % p = w / p ^ i % p := by
  obtain ⟨z, eq⟩ : ∃ z, h = i + (1 + z) := ⟨h - i - 1, by omega⟩
  rw [eq, pow_add, Nat.«mod_mul_right_div_self», pow_add, pow_one, Nat.«mod_mul_right_mod»]

private lemma low_digits_card_le {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ m : ℕ, ((range (p ^ m)).filter (fun u => ∀ s < m, 2 * ((u / p ^ s) % p) < p)).card ≤
      ((p + 1) / 2) ^ m
  | 0 => by
    simpa only [pow_zero, card_range] using
      card_filter_le (range 1) (fun u => ∀ s < 0, 2 * ((u / p ^ s) % p) < p)
  | m + 1 => by
    let prev := (range (p ^ m)).filter (fun u => ∀ s < m, 2 * ((u / p ^ s) % p) < p)
    have hbound :
        ((range (p ^ (m + 1))).filter (fun u => ∀ s < m + 1, 2 * ((u / p ^ s) % p) < p)).card ≤
          (prev ×ˢ range ((p + 1) / 2)).card := by
      apply card_le_card_of_injOn (fun u : ℕ => (u / p, u % p))
      · intro u hu
        obtain ⟨hr, hdig⟩ := mem_filter.«mp» hu
        have hult : u < p ^ (m + 1) := mem_range.«mp» hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
          simpa only [pow_succ] using hult
        · intro s hs
          have h1 := hdig (s + 1) (by omega)
          have heq : (u / p) / p ^ s = u / p ^ (s + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (p ^ s) p]
          rwa [heq]
        · have h0 := hdig 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h0
          change u % p < (p + 1) / 2
          omega
      · intro a _ b _ hab
        have hdiv : a / p = b / p := congrArg Prod.«fst» hab
        have hmod : a % p = b % p := congrArg Prod.snd hab
        rw [← Nat.«mod_add_div» a p, hdiv, hmod, Nat.«mod_add_div»]
    rw [card_product, card_range] at hbound
    exact hbound.trans (by
      simpa only [pow_succ] using Nat.mul_le_mul_right ((p + 1) / 2) (low_digits_card_le hp2 m))

private lemma three_pow_mul_half_pow_le {p : ℕ} (hp3 : 3 ≤ p) (m : ℕ) :
    3 ^ m * ((p + 1) / 2) ^ m ≤ 2 ^ m * p ^ m := by
  have hbase : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  calc 3 ^ m * ((p + 1) / 2) ^ m
      = (3 * ((p + 1) / 2)) ^ m := (Nat.mul_pow 3 ((p + 1) / 2) m).symm
    _ ≤ (2 * p) ^ m := Nat.pow_le_pow_left hbase m
    _ = 2 ^ m * p ^ m := Nat.mul_pow 2 p m

private lemma eq_of_cofactor_mod_and_div {n i p r : ℕ} (hp : 0 < p) (hr : 1 ≤ r)
    (hip : i < p) (hni : i ≤ n) (hdvd : p ∣ n - i) :
    n = p ^ r * (n / p ^ r) + (p * (((n - i) / p) % p ^ (r - 1)) + i) := by
  let q := (n - i) / p
  let w := q % p ^ (r - 1)
  let k := q / p ^ (r - 1)
  have hnq : n = p * q + i := by
    have hmul : p * q = n - i := Nat.mul_div_cancel' hdvd
    omega
  have hq_div : p ^ (r - 1) * k + w = q := Nat.div_add_mod q (p ^ (r - 1))
  have hpr_eq : p * p ^ (r - 1) = p ^ r := by
    rw [← pow_succ', Nat.«sub_add_cancel» hr]
  have hn_eq : n = (p * w + i) + p ^ r * k := by
    calc n = p * q + i := hnq
      _ = p * (p ^ (r - 1) * k + w) + i := by rw [hq_div]
      _ = (p * w + i) + (p * p ^ (r - 1)) * k := by ring
      _ = (p * w + i) + p ^ r * k := by rw [hpr_eq]
  have hw_lt : w < p ^ (r - 1) := Nat.«mod_lt» q (pow_pos hp (r - 1))
  have hrem_lt : p * w + i < p ^ r := by
    have hle : w + 1 ≤ p ^ (r - 1) := by omega
    calc p * w + i < p * w + p := by omega
      _ = p * (w + 1) := by ring
      _ ≤ p * p ^ (r - 1) := Nat.mul_le_mul_left p hle
      _ = p ^ r := hpr_eq
  have hdiv_eq : n / p ^ r = k := by
    rw [hn_eq, Nat.add_mul_div_left _ _ (pow_pos hp r), Nat.div_eq_of_lt hrem_lt, zero_add]
  rw [hdiv_eq]
  change n = p ^ r * k + (p * w + i)
  omega

private lemma choose_le_two_pow : ∀ n k : ℕ, n.choose k ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, 0 => by simpa using Nat.«one_le_pow» (n + 1) 2 (by decide)
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ, pow_succ, mul_two]
    exact Nat.add_le_add (choose_le_two_pow n k) (choose_le_two_pow n (k + 1))

private lemma prime_le_of_dvd_factorial {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, p ∣ n.factorial → p ≤ n
  | 0, h => by
    rw [Nat.factorial_zero] at h
    have := Nat.«le_of_dvd» (by omega) h
    have := hp.two_le
    omega
  | n + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.«mp» h with h1 | h2
    · exact Nat.«le_of_dvd» (by omega) h1
    · exact Nat.«le_succ_of_le» (prime_le_of_dvd_factorial hp n h2)

private lemma prime_dvd_central_binom {p B : ℕ} (hp : p.Prime) (hgt : B < p) (hle : p ≤ 2 * B) :
    p ∣ (2 * B).choose B := by
  have hfact := Nat.choose_mul_factorial_mul_factorial (show B ≤ 2 * B by omega)
  have hsub : 2 * B - B = B := by omega
  rw [hsub] at hfact
  have hp2B : p ∣ (2 * B).factorial := Nat.dvd_factorial hp.pos hle
  rw [← hfact] at hp2B
  have hnot : ¬ p ∣ B.factorial := fun hd => by
    have := prime_le_of_dvd_factorial hp B hd
    omega
  rcases hp.dvd_mul.«mp» hp2B with h1 | h2
  · rcases hp.dvd_mul.«mp» h1 with h3 | h4
    · exact h3
    · exact False.elim (hnot h4)
  · exact False.elim (hnot h2)

private lemma coprime_prod_primes {a : ℕ} (ha : a.Prime) (S : Finset ℕ)
    (hpr : ∀ p ∈ S, p.Prime) (hne : ∀ p ∈ S, a ≠ p) :
    a.Coprime (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.«prod_insert» hb]
    have hpb : b.Prime := hpr b (mem_insert_self b s)
    have hab : a ≠ b := hne b (mem_insert_self b s)
    have hcop_b : a.Coprime b := (Nat.coprime_primes ha hpb).mpr hab
    have hcop_s : a.Coprime (∏ p ∈ s, p) :=
      ih (fun p hp => hpr p (mem_insert_of_mem hp)) (fun p hp => hne p (mem_insert_of_mem hp))
    exact hcop_b.mul_right hcop_s

private lemma prod_primes_dvd (S : Finset ℕ) (M : ℕ)
    (hpr : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ M) :
    (∏ p ∈ S, p) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.«prod_insert» ha]
    have hpa : a.Prime := hpr a (mem_insert_self a s)
    have hda : a ∣ M := hdvd a (mem_insert_self a s)
    have hds : (∏ p ∈ s, p) ∣ M :=
      ih (fun p hp => hpr p (mem_insert_of_mem hp)) (fun p hp => hdvd p (mem_insert_of_mem hp))
    have hcop : a.Coprime (∏ p ∈ s, p) :=
      coprime_prod_primes hpa s (fun p hp => hpr p (mem_insert_of_mem hp))
        (fun p hp heq => ha (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd hda hds

private lemma dyadic_prime_card (m : ℕ) :
    m * ((Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card ≤ 2 ^ (m + 1) := by
  cases m with
  | zero => simp
  | succ n =>
    let m := n + 1
    change m * ((Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime).card ≤ 2 ^ (m + 1)
    let B := 2 ^ m
    let D := (Ioc B (2 * B)).filter Nat.Prime
    have h2B : 2 ^ (m + 1) = 2 * B := pow_succ' 2 m
    rw [h2B]
    change m * D.card ≤ 2 * B
    have hdvd : (∏ p ∈ D, p) ∣ (2 * B).choose B := by
      apply prod_primes_dvd D _ (fun p hp => (mem_filter.«mp» hp).2)
      intro p hp
      obtain ⟨hpIoc, hpr⟩ := mem_filter.«mp» hp
      obtain ⟨hgt, hle⟩ := mem_Ioc.«mp» hpIoc
      exact prime_dvd_central_binom hpr hgt hle
    have hpos : 0 < (2 * B).choose B := Nat.choose_pos (by omega)
    have hprod_le : (∏ p ∈ D, p) ≤ 2 ^ (2 * B) :=
      (Nat.«le_of_dvd» hpos hdvd).trans (choose_le_two_pow (2 * B) B)
    have hpow_le : B ^ D.card ≤ ∏ p ∈ D, p := by
      rw [← Finset.«prod_const»]
      exact Finset.«prod_le_prod'» (fun p hp => (mem_Ioc.«mp» (mem_filter.«mp» hp).1).1.«le»)
    have hcomb : 2 ^ (m * D.card) ≤ 2 ^ (2 * B) := by
      calc 2 ^ (m * D.card) = B ^ D.card := pow_mul 2 m D.card
        _ ≤ ∏ p ∈ D, p := hpow_le
        _ ≤ 2 ^ (2 * B) := hprod_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).«mp» hcomb

private lemma sum_biUnion_le_nat (S : Finset ℕ) (g : ℕ → Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ S.«biUnion» g, f x) ≤ ∑ a ∈ S, ∑ x ∈ g a, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.«biUnion_insert», Finset.sum_insert ha]
    have hunion : (g a) ∪ (s.«biUnion» g) = (g a) ∪ ((s.«biUnion» g) \ (g a)) :=
      (union_sdiff_self_eq_union).symm
    rw [hunion, Finset.sum_union disjoint_sdiff_self_right]
    exact Nat.add_le_add_left ((sum_le_sum_of_subset sdiff_subset).trans ih) _

private lemma band_recip_sum_le {u N r : ℕ} (hu : 2 ≤ u) (hN : 1 ≤ N) (hr : 1 ≤ r) :
    ∑ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ 2 ^ u < p ∧ p ^ r ≤ N ∧ N < p ^ (r + 1)),
      N / p ≤ 4 * N := by
  let Band := (range (N + 1)).filter (fun p => p.Prime ∧ 2 ^ u < p ∧ p ^ r ≤ N ∧ N < p ^ (r + 1))
  let K := Nat.«log» 2 N
  let a := K / r
  let b := K / (r + 1)
  let m₀ := max u b
  let D (m : ℕ) := (Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have h2K : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hK1 : N < 2 ^ (K + 1) := Nat.«lt_pow_succ_log_self» (by norm_num : 1 < 2) N
  have hsub : Band ⊆ (Icc m₀ a).«biUnion» D := by
    intro p hpB
    obtain ⟨_, hp, h2up, hprN, hNpr1⟩ := mem_filter.«mp» hpB
    let m := Nat.«log» 2 p
    have h2m_le : 2 ^ m ≤ p := Nat.pow_log_le_self 2 hp.«ne_zero»
    have hp_lt_2m1 : p < 2 ^ (m + 1) := Nat.«lt_pow_succ_log_self» (by norm_num : 1 < 2) p
    have hu_le_m : u ≤ m := Nat.«le_log_of_pow_le» (by norm_num : 1 < 2) (by omega : 2 ^ u ≤ p)
    have h2m_lt : 2 ^ m < p := by
      by_contra hge
      have heq : 2 ^ m = p := by omega
      have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega : m ≠ 0)
      rw [heq] at h2dvd
      rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
      · omega
      · have h4 : 4 ≤ 2 ^ u := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hu
        omega
    have hb_le_m : b ≤ m := by
      have hpow : 2 ^ K < 2 ^ ((m + 1) * (r + 1)) := by
        calc 2 ^ K ≤ N := h2K
          _ < p ^ (r + 1) := hNpr1
          _ ≤ (2 ^ (m + 1)) ^ (r + 1) := Nat.pow_le_pow_left (by omega) (r + 1)
          _ = 2 ^ ((m + 1) * (r + 1)) := (pow_mul 2 (m + 1) (r + 1)).symm
      have hK_lt : K < (m + 1) * (r + 1) :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).«mp» hpow
      have hb_lt : b < m + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < r + 1)).mpr hK_lt
      omega
    have hm_le_a : m ≤ a := by
      have hpow : 2 ^ (m * r) < 2 ^ (K + 1) := by
        calc 2 ^ (m * r) = (2 ^ m) ^ r := pow_mul 2 m r
          _ ≤ p ^ r := Nat.pow_le_pow_left h2m_le r
          _ ≤ N := hprN
          _ < 2 ^ (K + 1) := hK1
      have hmr_lt : m * r < K + 1 :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).«mp» hpow
      exact (Nat.«le_div_iff_mul_le» (by omega : 0 < r)).mpr (by omega : m * r ≤ K)
    refine mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨max_le hu_le_m hb_le_m, hm_le_a⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2m_lt, hp_lt_2m1.«le»⟩, hp⟩
  have hm_row : ∀ m ∈ Icc m₀ a, m₀ * ∑ p ∈ D m, N / p ≤ 2 * N := by
    intro m hmIcc
    have hm0_le : m₀ ≤ m := (mem_Icc.«mp» hmIcc).1
    have hp_div : ∀ p ∈ D m, N / p ≤ N / 2 ^ m := by
      intro p hpD
      have hgt := (mem_Ioc.«mp» (mem_filter.«mp» hpD).1).1
      exact Nat.div_le_div_left hgt.«le» (pow_pos (by omega : 0 < 2) m)
    have hsum_Dm : ∑ p ∈ D m, N / p ≤ (D m).card * (N / 2 ^ m) := by
      calc ∑ p ∈ D m, N / p
          ≤ ∑ _p ∈ D m, N / 2 ^ m := sum_le_sum hp_div
        _ = (D m).card * (N / 2 ^ m) := by simp
    calc m₀ * ∑ p ∈ D m, N / p
        ≤ m * ((D m).card * (N / 2 ^ m)) := Nat.mul_le_mul hm0_le hsum_Dm
      _ = (m * (D m).card) * (N / 2 ^ m) := by ring
      _ ≤ 2 ^ (m + 1) * (N / 2 ^ m) := Nat.mul_le_mul_right _ (dyadic_prime_card m)
      _ = 2 * (2 ^ m * (N / 2 ^ m)) := by rw [pow_succ']; ring
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.mul_div_le N (2 ^ m))
  have hcard_Icc : (Icc m₀ a).card ≤ 2 * m₀ := by
    rw [Nat.card_Icc]
    have hu_m0 : 2 ≤ m₀ := le_trans hu (le_max_left u b)
    have hb_m0 : b ≤ m₀ := le_max_right u b
    by_cases hma : m₀ ≤ a
    · have hra : r * a ≤ K := Nat.mul_div_le K r
      have hKb : K = (r + 1) * b + K % (r + 1) := (Nat.div_add_mod K (r + 1)).symm
      have hKrem : K % (r + 1) < r + 1 := Nat.«mod_lt» K (by omega)
      have hK_le : K ≤ r * b + b + r := by nlinarith
      have h1 : r * (a + 1 - m₀) + r * m₀ = r * a + r := by
        have hsub : (a + 1 - m₀) + m₀ = a + 1 := by omega
        calc r * (a + 1 - m₀) + r * m₀ = r * ((a + 1 - m₀) + m₀) := (Nat.mul_add _ _ _).symm
          _ = r * (a + 1) := by rw [hsub]
          _ = r * a + r := by ring
      have hrm0 : m₀ ≤ r * m₀ := Nat.«le_mul_of_pos_left» m₀ hr
      have h2r : 2 * r ≤ r * m₀ := by nlinarith
      have hrmul : r * b ≤ r * m₀ := Nat.mul_le_mul_left r hb_m0
      have h2 : r * (a + 1 - m₀) ≤ r * (2 * m₀) := by nlinarith
      exact Nat.«le_of_mul_le_mul_left» h2 hr
    · omega
  have hm0_pos : 0 < m₀ := lt_of_lt_of_le (by omega : 0 < 2) (le_trans hu (le_max_left u b))
  have hscaled : m₀ * ∑ p ∈ Band, N / p ≤ m₀ * (4 * N) := by
    calc m₀ * ∑ p ∈ Band, N / p
        ≤ m₀ * ∑ p ∈ (Icc m₀ a).«biUnion» D, N / p :=
          Nat.mul_le_mul_left m₀ (sum_le_sum_of_subset hsub)
      _ ≤ m₀ * ∑ m ∈ Icc m₀ a, ∑ p ∈ D m, N / p :=
          Nat.mul_le_mul_left m₀ (sum_biUnion_le_nat _ _ _)
      _ = ∑ m ∈ Icc m₀ a, m₀ * ∑ p ∈ D m, N / p := Finset.mul_sum _ _ _
      _ ≤ ∑ _m ∈ Icc m₀ a, 2 * N := sum_le_sum hm_row
      _ = (Icc m₀ a).card * (2 * N) := by simp
      _ ≤ (2 * m₀) * (2 * N) := Nat.mul_le_mul_right _ hcard_Icc
      _ = m₀ * (4 * N) := by ring
  exact Nat.«le_of_mul_le_mul_left» hscaled hm0_pos

private lemma geom_two_three_sum (R : ℕ) :
    ∀ d : ℕ, (∑ s ∈ range (d + 1), 3 ^ (d - s) * 2 ^ (R + s)) + 2 ^ (R + d + 1) =
      3 ^ (d + 1) * 2 ^ R
  | 0 => by
    simp only [zero_add, range_one, sum_singleton, Nat.«sub_zero», pow_zero, one_mul, pow_one]
    rw [pow_succ]
    ring
  | d + 1 => by
    have ih := geom_two_three_sum R d
    rw [sum_range_succ]
    have hsum : ∑ s ∈ range (d + 1), 3 ^ (d + 1 - s) * 2 ^ (R + s) =
        3 * ∑ s ∈ range (d + 1), 3 ^ (d - s) * 2 ^ (R + s) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro s hs
      have hsd : s ≤ d := by have := mem_range.«mp» hs; omega
      have hexp : d + 1 - s = (d - s) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hsum, Nat.«sub_self», pow_zero, one_mul]
    have hpow : 2 ^ (R + (d + 1) + 1) = 2 * 2 ^ (R + d + 1) := by
      have : R + (d + 1) + 1 = (R + d + 1) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hpow]
    calc 3 * (∑ s ∈ range (d + 1), 3 ^ (d - s) * 2 ^ (R + s)) + 2 ^ (R + (d + 1)) +
          2 * 2 ^ (R + d + 1)
        = 3 * ((∑ s ∈ range (d + 1), 3 ^ (d - s) * 2 ^ (R + s)) + 2 ^ (R + d + 1)) := by
          have : R + (d + 1) = R + d + 1 := by omega
          rw [this]
          ring
      _ = 3 * (3 ^ (d + 1) * 2 ^ R) := by rw [ih]
      _ = 3 ^ (d + 1 + 1) * 2 ^ R := by rw [pow_succ]; ring

private lemma med_bands_cover {s D_len N : ℕ}
    (hN_2u : 2 ^ (2 * (s + 24)) ≤ N) :
    ∃ E_med : Finset ℕ,
      2 * (2 ^ s) * E_med.card ≤ N ∧
      ∀ n < N, 18 ≤ n → ∀ i < 18, ∀ r : ℕ,
        2 * (2 * (s + 24) + 1) ≤ r → r ≤ 2 * (2 * (s + 24) + 1) + D_len →
        ∀ p : ℕ, p.Prime → 2 ^ (2 * (s + 24)) < p → p ^ r ≤ N → N < p ^ (r + 1) →
          p ∣ n - i → (∀ idx < r - 1, 2 * ((((n - i) / p) / p ^ idx) % p) < p) →
          n ∈ E_med := by
  let h := 2 ^ s
  let u := 2 * (s + 24)
  let R₀ := 2 * (u + 1)
  let Band (r : ℕ) := (range (N + 1)).filter
    (fun p => p.Prime ∧ 2 ^ u < p ∧ p ^ r ≤ N ∧ N < p ^ (r + 1))
  let FailM (i r p : ℕ) := (range N).filter (fun n =>
    18 ≤ n ∧ p ∣ n - i ∧
    ∀ idx < r - 1, 2 * ((((n - i) / p) / p ^ idx) % p) < p)
  let E_med := (range 18).«biUnion» (fun i =>
    (range (D_len + 1)).«biUnion» (fun k => (Band (R₀ + k)).«biUnion» (FailM i (R₀ + k))))
  let M_exp := s + 24
  have hu_ge : 48 ≤ u := by dsimp [u]; omega
  have h2u_gt_R0 : R₀ < 2 ^ u := by
    have h16 : 16 ≤ 2 ^ M_exp := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ M_exp := Nat.pow_le_pow_right (by omega) (by dsimp [M_exp]; omega)
    have hM_lt : M_exp < 2 ^ M_exp := Nat.«lt_pow_self» (by norm_num : 1 < 2)
    have h2u_split : 2 ^ u = 2 ^ M_exp * 2 ^ M_exp := by
      have : u = M_exp + M_exp := by dsimp [u, M_exp]; ring
      rw [this, pow_add]
    have hR0_lt_16M : R₀ < 16 * M_exp := by dsimp [R₀, u, M_exp]; omega
    calc R₀ < 16 * M_exp := hR0_lt_16M
      _ ≤ 2 ^ M_exp * M_exp := Nat.mul_le_mul_right M_exp h16
      _ ≤ 2 ^ M_exp * 2 ^ M_exp := Nat.mul_le_mul_left _ hM_lt.«le»
      _ = 2 ^ u := h2u_split.symm
  have hN_gt_R0 : R₀ < N := lt_of_lt_of_le h2u_gt_R0 hN_2u
  have hp_hit : ∀ i ∈ range 18, ∀ r : ℕ, R₀ ≤ r → ∀ p ∈ Band r,
      3 ^ (r - 1) * (FailM i r p).card ≤ 2 ^ r * (N / p) := by
    intro i hi r hrR p hpB
    have hi18 : i < 18 := mem_range.«mp» hi
    obtain ⟨_, hp, h2up, hprN, _⟩ := mem_filter.«mp» hpB
    have hp_gt_R0 : R₀ < p := lt_trans h2u_gt_R0 h2up
    have hip : i < p := by dsimp [R₀, u] at hp_gt_R0; omega
    have hp3 : 3 ≤ p := by dsimp [R₀, u] at hp_gt_R0; omega
    have hr1 : (r - 1) + 1 = r := by dsimp [R₀] at hrR; omega
    let LowR := (range (p ^ (r - 1))).filter
      (fun w => ∀ idx < r - 1, 2 * ((w / p ^ idx) % p) < p)
    have hinj : (FailM i r p).card ≤ (LowR ×ˢ range (N / p ^ r + 1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (((n - i) / p) % p ^ (r - 1), n / p ^ r))
      · intro n hn
        obtain ⟨hnN, _, _, hlow⟩ := mem_filter.«mp» hn
        have hn_lt : n < N := mem_range.«mp» hnN
        let q := (n - i) / p
        let w := q % p ^ (r - 1)
        have hw_lt : w < p ^ (r - 1) := Nat.«mod_lt» q (pow_pos hp.pos (r - 1))
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hw_lt, ?_⟩, ?_⟩
        · intro idx hidx
          have hdig := small_digits_mod hp.pos q (r - 1) idx hidx
          change w / p ^ idx % p = q / p ^ idx % p at hdig
          rw [hdig]
          exact hlow idx hidx
        · exact mem_range.mpr (Nat.«lt_succ_of_le» (Nat.div_le_div_right hn_lt.«le»))
      · intro a ha b hb heq
        have h1 := congrArg Prod.«fst» heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        obtain ⟨_, ha18, hadvd, _⟩ := mem_filter.«mp» ha
        obtain ⟨_, hb18, hbdvd, _⟩ := mem_filter.«mp» hb
        have eq_a := eq_of_cofactor_mod_and_div hp.pos (by omega : 1 ≤ r) hip (by omega) hadvd
        have eq_b := eq_of_cofactor_mod_and_div hp.pos (by omega : 1 ≤ r) hip (by omega) hbdvd
        rw [eq_a, eq_b, h1, h2]
    rw [card_product, card_range] at hinj
    have hcard1 : (FailM i r p).card ≤ ((p + 1) / 2) ^ (r - 1) * (N / p ^ r + 1) :=
      hinj.trans (Nat.mul_le_mul_right _ (low_digits_card_le hp.two_le (r - 1)))
    have hdiv1 : 1 ≤ N / p ^ r := Nat.div_pos hprN (pow_pos hp.pos r)
    have h3pow := three_pow_mul_half_pow_le hp3 (r - 1)
    have hdiv_p : p ^ (r - 1) * (N / p ^ r) ≤ N / p := by
      rw [Nat.«le_div_iff_mul_le» hp.pos]
      calc p ^ (r - 1) * (N / p ^ r) * p
          = (N / p ^ r) * (p ^ (r - 1) * p) := by ring
        _ = (N / p ^ r) * p ^ r := by rw [← pow_succ, hr1]
        _ ≤ N := Nat.div_mul_le_self N (p ^ r)
    have hdiv_two : N / p ^ r + 1 ≤ 2 * (N / p ^ r) := by
      rw [two_mul]
      exact Nat.add_le_add_left hdiv1 _
    calc 3 ^ (r - 1) * (FailM i r p).card
        ≤ 3 ^ (r - 1) * (((p + 1) / 2) ^ (r - 1) * (N / p ^ r + 1)) :=
          Nat.mul_le_mul_left _ hcard1
      _ ≤ 3 ^ (r - 1) * (((p + 1) / 2) ^ (r - 1) * (2 * (N / p ^ r))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdiv_two)
      _ = (3 ^ (r - 1) * ((p + 1) / 2) ^ (r - 1)) * (2 * (N / p ^ r)) := by ring
      _ ≤ (2 ^ (r - 1) * p ^ (r - 1)) * (2 * (N / p ^ r)) := Nat.mul_le_mul_right _ h3pow
      _ = (2 ^ (r - 1) * 2) * (p ^ (r - 1) * (N / p ^ r)) := by ring
      _ = 2 ^ r * (p ^ (r - 1) * (N / p ^ r)) := by rw [← pow_succ, hr1]
      _ ≤ 2 ^ r * (N / p) := Nat.mul_le_mul_left (2 ^ r) hdiv_p
  have hband_sum : ∀ i ∈ range 18, ∀ r : ℕ, R₀ ≤ r →
      3 ^ (r - 1) * ((Band r).«biUnion» (FailM i r)).card ≤ 2 ^ r * (4 * N) := by
    intro i hi r hrR
    calc 3 ^ (r - 1) * ((Band r).«biUnion» (FailM i r)).card
        ≤ 3 ^ (r - 1) * ∑ p ∈ Band r, (FailM i r p).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Band r, 3 ^ (r - 1) * (FailM i r p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ Band r, 2 ^ r * (N / p) := sum_le_sum (fun p hp => hp_hit i hi r hrR p hp)
      _ = 2 ^ r * ∑ p ∈ Band r, (N / p) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 ^ r * (4 * N) :=
          Nat.mul_le_mul_left (2 ^ r)
            (band_recip_sum_le (by omega : 2 ≤ u) (by dsimp [R₀] at hN_gt_R0; omega : 1 ≤ N)
              (by dsimp [R₀] at hrR; omega))
  have hi_sum : ∀ i ∈ range 18,
      3 ^ (R₀ - 1) * ((range (D_len + 1)).«biUnion»
        (fun k => (Band (R₀ + k)).«biUnion» (FailM i (R₀ + k)))).card ≤
        24 * 2 ^ (R₀ - 1) * N := by
    intro i hi
    let Row (k : ℕ) := ((Band (R₀ + k)).«biUnion» (FailM i (R₀ + k))).card
    have hscaled : 3 ^ D_len * (3 ^ (R₀ - 1) * ∑ k ∈ range (D_len + 1), Row k) ≤
        3 ^ D_len * (24 * 2 ^ (R₀ - 1) * N) := by
      calc 3 ^ D_len * (3 ^ (R₀ - 1) * ∑ k ∈ range (D_len + 1), Row k)
          = ∑ k ∈ range (D_len + 1), (3 ^ D_len * 3 ^ (R₀ - 1)) * Row k := by
            rw [← Nat.mul_assoc, Finset.mul_sum]
        _ = ∑ k ∈ range (D_len + 1), 3 ^ (D_len - k) * (3 ^ (R₀ + k - 1) * Row k) := by
            apply sum_congr rfl
            intro k hk
            have hkd : k ≤ D_len := by have := mem_range.«mp» hk; omega
            have hexp : D_len + (R₀ - 1) = (D_len - k) + (R₀ + k - 1) := by
              dsimp [R₀]; omega
            rw [← pow_add, hexp, pow_add, Nat.mul_assoc]
        _ ≤ ∑ k ∈ range (D_len + 1), 3 ^ (D_len - k) * (2 ^ (R₀ + k) * (4 * N)) :=
            sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (hband_sum i hi (R₀ + k) (by omega)))
        _ = (∑ k ∈ range (D_len + 1), 3 ^ (D_len - k) * 2 ^ (R₀ + k)) * (4 * N) := by
            rw [Finset.sum_mul]
            apply sum_congr rfl
            intro k _
            ring
        _ ≤ (3 ^ (D_len + 1) * 2 ^ R₀) * (4 * N) :=
            Nat.mul_le_mul_right _ ((Nat.«le_add_right» _ _).trans (geom_two_three_sum R₀ D_len).«le»)
        _ = 3 ^ D_len * (24 * 2 ^ (R₀ - 1) * N) := by
            have hR1 : R₀ = (R₀ - 1) + 1 := by dsimp [R₀]; omega
            conv_lhs => rw [pow_succ, hR1, pow_succ]
            ring
    have hsum_le := Nat.«le_of_mul_le_mul_left» hscaled (pow_pos (by norm_num : 0 < 3) D_len)
    exact (Nat.mul_le_mul_left (3 ^ (R₀ - 1)) card_biUnion_le).trans hsum_le
  have hbudget : 48 * h * 18 * 2 ^ (R₀ - 1) ≤ 3 ^ (R₀ - 1) := by
    have h18_pow : 18 ≤ 2 ^ 18 := by norm_num
    have h64_eq : (64 : ℕ) = 2 ^ 6 := by norm_num
    have h48 : 48 * h * 18 ≤ 2 ^ M_exp := by
      calc 48 * h * 18 ≤ 64 * h * 18 := Nat.mul_le_mul_right 18 (Nat.mul_le_mul_right h (by norm_num))
        _ = (64 * 2 ^ s) * 18 := rfl
        _ ≤ (64 * 2 ^ s) * 2 ^ 18 := Nat.mul_le_mul_left _ h18_pow
        _ = 2 ^ M_exp := by
          dsimp [M_exp]
          have : s + 24 = (s + 18) + 6 := by omega
          rw [this, pow_add 2 (s + 18) 6, pow_add 2 s 18, ← h64_eq]
          ring
    have hR0_sub : R₀ - 1 = 4 * M_exp + 1 := by dsimp [R₀, u, M_exp]; omega
    calc 48 * h * 18 * 2 ^ (R₀ - 1)
        ≤ 2 ^ M_exp * 2 ^ (4 * M_exp + 1) := by
          rw [hR0_sub]
          exact Nat.mul_le_mul_right _ h48
      _ = 2 * (2 ^ 5) ^ M_exp := by
          rw [← pow_add, ← pow_mul]
          have hexp : M_exp + (4 * M_exp + 1) = (5 * M_exp) + 1 := by omega
          rw [hexp, pow_succ']
      _ ≤ 3 * (3 ^ 4) ^ M_exp :=
          Nat.mul_le_mul (by norm_num : 2 ≤ 3)
            (Nat.pow_le_pow_left (by norm_num : 2 ^ 5 ≤ 3 ^ 4) M_exp)
      _ = 3 ^ (R₀ - 1) := by
          rw [hR0_sub, ← pow_mul, ← pow_succ']
  have htot : 3 ^ (R₀ - 1) * (2 * h * E_med.card) ≤ 3 ^ (R₀ - 1) * N := by
    have hbi : 3 ^ (R₀ - 1) * E_med.card ≤ 18 * (24 * 2 ^ (R₀ - 1) * N) := by
      calc 3 ^ (R₀ - 1) * E_med.card
          ≤ 3 ^ (R₀ - 1) * ∑ i ∈ range 18,
              ((range (D_len + 1)).«biUnion» (fun k =>
                (Band (R₀ + k)).«biUnion» (FailM i (R₀ + k)))).card :=
            Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ i ∈ range 18, 3 ^ (R₀ - 1) *
              ((range (D_len + 1)).«biUnion» (fun k =>
                (Band (R₀ + k)).«biUnion» (FailM i (R₀ + k)))).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ range 18, 24 * 2 ^ (R₀ - 1) * N := sum_le_sum hi_sum
        _ = 18 * (24 * 2 ^ (R₀ - 1) * N) := by simp
    calc 3 ^ (R₀ - 1) * (2 * h * E_med.card)
        = 2 * h * (3 ^ (R₀ - 1) * E_med.card) := by ring
      _ ≤ 2 * h * (18 * (24 * 2 ^ (R₀ - 1) * N)) := Nat.mul_le_mul_left _ hbi
      _ = (48 * h * 18 * 2 ^ (R₀ - 1)) * N := by ring
      _ ≤ 3 ^ (R₀ - 1) * N := Nat.mul_le_mul_right N hbudget
  refine ⟨E_med, Nat.«le_of_mul_le_mul_left» htot (pow_pos (by norm_num : 0 < 3) (R₀ - 1)), ?_⟩
  intro n hn_lt hn18 i hi18 r hr_lo hr_hi p hp h2u_lt hp_r_le hN_lt_pr1 hpdvd hlow
  let k := r - R₀
  have hRk : R₀ + k = r := by dsimp [R₀, u, k] at *; omega
  have hk_lt : k < D_len + 1 := by dsimp [R₀, u, k] at *; omega
  have hp_le_N : p ≤ N := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ N := hp_r_le
  refine mem_biUnion.mpr ⟨i, mem_range.mpr hi18, ?_⟩
  refine mem_biUnion.mpr ⟨k, mem_range.mpr hk_lt, ?_⟩
  refine mem_biUnion.mpr ⟨p, ?_, ?_⟩
  · rw [hRk]
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, h2u_lt, hp_r_le, hN_lt_pr1⟩
  · rw [hRk]
    exact mem_filter.mpr ⟨mem_range.mpr hn_lt, hn18, hpdvd, hlow⟩

private lemma bad_large_prime_cover (B N : ℕ) :
    ∃ E_top : Finset ℕ,
      E_top.card ≤ 18 * B * ((range N).filter Nat.Prime).card ∧
      ∀ n < N, 18 ≤ n → ∀ i < 18, ∀ p : ℕ, p.Prime → N < B * p → p ∣ n - i → n ∈ E_top := by
  let Pr := (range N).filter Nat.Prime
  let E_top := Pr.«biUnion» (fun p => (Icc 1 B).«biUnion»
      (fun q => (range 18).image (fun i => p * q + i)))
  have hcard : E_top.card ≤ 18 * B * Pr.card := by
    calc E_top.card
        ≤ ∑ p ∈ Pr, ((Icc 1 B).«biUnion»
            (fun q => (range 18).image (fun i => p * q + i))).card := card_biUnion_le
      _ ≤ ∑ _p ∈ Pr, 18 * B := by
          apply sum_le_sum
          intro p _
          calc ((Icc 1 B).«biUnion»
                (fun q => (range 18).image (fun i => p * q + i))).card
              ≤ ∑ q ∈ Icc 1 B, ((range 18).image (fun i => p * q + i)).card := card_biUnion_le
            _ ≤ ∑ _q ∈ Icc 1 B, 18 :=
                sum_le_sum (fun _ _ => le_trans card_image_le (by simp))
            _ = 18 * B := by simp [Nat.card_Icc, Nat.mul_comm]
      _ = 18 * B * Pr.card := by simp [Nat.mul_comm]
  refine ⟨E_top, hcard, ?_⟩
  intro n hn_lt hn18 i hi18 p hp hBp hpdvd
  obtain ⟨q, hq⟩ := hpdvd
  have hpos : 0 < n - i := by omega
  have hq1 : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hqB : q ≤ B := by
    have hlt : p * q < p * B := by
      calc p * q = n - i := hq.symm
        _ < N := by omega
        _ < B * p := hBp
        _ = p * B := Nat.mul_comm B p
    have := (Nat.mul_lt_mul_left hp.pos).«mp» hlt
    omega
  have hpN : p < N := by
    have : p ≤ p * q := Nat.«le_mul_of_pos_right» p hq1
    omega
  refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr hpN, hp⟩, ?_⟩
  refine mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq1, hqB⟩, ?_⟩
  exact mem_image.mpr ⟨i, mem_range.mpr hi18, by omega⟩

end

/-- Positive-density high-digit cofactor carries for interior primes `N ^ (1 / r₀) < p ≤ N / B`
at fixed exponent `r₀ = 4 * c + 102`. -/
def H1 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ B₀ : ℕ, ∃ B ≥ max B₀ 1,
    let r₀ := 4 * c + 102
    ∀ L : ℕ, ∃ N ≥ L, ∃ S : Finset ℕ,
      S ⊆ range N ∧ N < c * S.card ∧
      ∀ n ∈ S, 18 ≤ n ∧
        ∀ i < 18, ∀ p : ℕ, p.Prime → N < p ^ r₀ → B * p ≤ N → p ∣ n - i →
          ∃ idx < r₀ - 1, p ≤ 2 * ((((n - i) / p) / p ^ idx) % p)

/-- Sublinear prime-counting bound `π(X) = o(X)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ X₀ : ℕ, ∀ X ≥ X₀, m * ((range X).filter Nat.Prime).card ≤ X

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 _h_win _h_leg d₀
  obtain ⟨c, hc1, hB_all⟩ := h1
  obtain ⟨B, hBge, hN_all⟩ := hB_all 2
  have hB1 : 1 ≤ B := le_trans (le_max_right 2 1) hBge
  let s := c + 1
  let h := 2 ^ s
  let u := 2 * (s + 24)
  let r₀ := 4 * c + 102
  have hr₀_eq : 2 * (u + 1) = r₀ := by dsimp [u, s, r₀]; ring
  let d := max d₀ (max (2 * c) r₀)
  have hd_d₀ : d₀ ≤ d := le_max_left _ _
  have hd_2c : 2 * c ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd_r₀ : r₀ ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
  have hd_pos : 1 ≤ d := by dsimp [r₀] at hd_r₀; omega
  refine ⟨d, hd_d₀, ?_⟩
  intro L
  have hm_pos : 1 ≤ 4 * c * 18 * B :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hc1) (by omega)) hB1
  obtain ⟨X₀, hX₀⟩ := h2 (4 * c * 18 * B) hm_pos
  let L₁ := max (max L X₀) ((2 ^ u) ^ d)
  obtain ⟨N, hNL₁, S₁, hS₁_sub, hS₁_card, hS₁_prop⟩ := hN_all L₁
  have hNL : L ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNL₁
  have hNX₀ : X₀ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNL₁
  have hN_pow : (2 ^ u) ^ d ≤ N := le_trans (le_max_right _ _) hNL₁
  have hN_2u : 2 ^ u ≤ N := by
    calc 2 ^ u = (2 ^ u) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ u) ^ d := Nat.pow_le_pow_right (pow_pos (by omega : 0 < 2) u) hd_pos
      _ ≤ N := hN_pow
  let D_len := d - r₀
  obtain ⟨E_med, hMed_raw, hMed_mem⟩ := med_bands_cover (s := s) (D_len := D_len) hN_2u
  obtain ⟨E_top, hTop_raw, hTop_mem⟩ := bad_large_prime_cover B N
  let S := (S₁ \ E_med) \ E_top
  have h2c_h : 4 * c ≤ 2 * h := by
    have hc_pow : c < 2 ^ c := Nat.«lt_two_pow_self»
    have h_eq : h = 2 * 2 ^ c := by dsimp [h, s]; rw [pow_succ']
    omega
  have hMed_bound : 4 * c * E_med.card ≤ N :=
    (Nat.mul_le_mul_right E_med.card h2c_h).trans hMed_raw
  have hTop_bound : 4 * c * E_top.card ≤ N := by
    have hb2 := hX₀ N hNX₀
    calc 4 * c * E_top.card
        ≤ 4 * c * (18 * B * ((range N).filter Nat.Prime).card) :=
          Nat.mul_le_mul_left (4 * c) hTop_raw
      _ = (4 * c * 18 * B) * ((range N).filter Nat.Prime).card := by ring
      _ ≤ N := hb2
  have hS₁_split : S₁.card ≤ S.card + E_top.card + E_med.card := by
    have hu_sub : S₁ ⊆ (S ∪ E_top) ∪ E_med := by
      intro x hx
      by_cases hxm : x ∈ E_med
      · exact mem_union_right _ hxm
      · apply mem_union_left
        by_cases hxt : x ∈ E_top
        · exact mem_union_right _ hxt
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, hxm⟩, hxt⟩)
    have hc_u1 := (card_le_card hu_sub).trans (card_union_le _ _)
    have hc_u2 := card_union_le S E_top
    omega
  have hS_card : N < 2 * c * S.card := by
    have h4S₁ : 4 * N + 4 ≤ 4 * c * S₁.card := by
      have hle : N + 1 ≤ c * S₁.card := hS₁_card
      nlinarith
    have h4split : 4 * c * S₁.card ≤
        4 * c * S.card + 4 * c * E_top.card + 4 * c * E_med.card := by
      have := Nat.mul_le_mul_left (4 * c) hS₁_split
      linarith
    have h2S : 4 * c * S.card = 2 * (2 * c * S.card) := by ring
    omega
  let Good := (range N).filter (fun n => 18 ≤ n ∧
    ∀ p : ℕ, p.Prime → N < p ^ d → p ∣ n.«descFactorial» 18 → p ∣ n.centralBinom)
  have hS_sub_Good : S ⊆ Good := by
    intro n hnS
    have hn1 : n ∈ S₁ \ E_med := (mem_sdiff.«mp» hnS).1
    have hn_not_top : n ∉ E_top := (mem_sdiff.«mp» hnS).2
    have hnS₁ : n ∈ S₁ := (mem_sdiff.«mp» hn1).1
    have hn_not_med : n ∉ E_med := (mem_sdiff.«mp» hn1).2
    have hn_range : n ∈ range N := hS₁_sub hnS₁
    have hn_lt : n < N := mem_range.«mp» hn_range
    obtain ⟨hn18, hn_int⟩ := hS₁_prop n hnS₁
    refine mem_filter.mpr ⟨hn_range, hn18, ?_⟩
    intro p hp hN_pd hpdvd_desc
    obtain ⟨i, hi18, hpdvd⟩ := divisor_offset hp 18 hpdvd_desc
    have h2u_lt_p : 2 ^ u < p := by
      by_contra hle
      have hp_le : p ≤ 2 ^ u := by omega
      have hpow_le : p ^ d ≤ (2 ^ u) ^ d := Nat.pow_le_pow_left hp_le d
      omega
    have hip : i < p := by
      have h18_lt_2u : 18 < 2 ^ u := by
        calc 18 < 2 ^ 5 := by norm_num
          _ ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by dsimp [u, s]; omega)
      omega
    by_cases hp_r₀ : p ^ r₀ ≤ N
    · let r := Nat.«log» p N
      have hp_r_le : p ^ r ≤ N := Nat.pow_log_le_self p (by omega : N ≠ 0)
      have hN_lt_pr1 : N < p ^ (r + 1) := Nat.«lt_pow_succ_log_self» hp.«one_lt» N
      have hr₀_le_r : r₀ ≤ r := Nat.«le_log_of_pow_le» hp.«one_lt» hp_r₀
      have hr_lt_d : r < d :=
        (Nat.pow_lt_pow_iff_right hp.«one_lt»).«mp» (lt_of_le_of_lt hp_r_le hN_pd)
      have hr_lo : 2 * (2 * (s + 24) + 1) ≤ r := by
        change 2 * (u + 1) ≤ r
        rw [hr₀_eq]
        exact hr₀_le_r
      have hr_hi : r ≤ 2 * (2 * (s + 24) + 1) + D_len := by
        change r ≤ 2 * (u + 1) + D_len
        rw [hr₀_eq]
        dsimp [D_len]
        omega
      have hex_dig : ∃ idx < r - 1, p ≤ 2 * ((((n - i) / p) / p ^ idx) % p) := by
        by_contra hno
        have hlow : ∀ idx < r - 1, 2 * ((((n - i) / p) / p ^ idx) % p) < p := by
          intro idx hidx
          by_contra hge
          exact hno ⟨idx, hidx, by omega⟩
        exact hn_not_med (hMed_mem n hn_lt hn18 i hi18 r hr_lo hr_hi p hp
          h2u_lt_p hp_r_le hN_lt_pr1 hpdvd hlow)
      obtain ⟨idx, _, hdig⟩ := hex_dig
      exact dvd_centralBinom_of_cofactor_digit hp (by omega) hip (by omega) hpdvd hdig
    · have hN_lt_pr₀ : N < p ^ r₀ := by omega
      by_cases hBp : B * p ≤ N
      · obtain ⟨idx, _, hdig⟩ := hn_int i hi18 p hp hN_lt_pr₀ hBp hpdvd
        exact dvd_centralBinom_of_cofactor_digit hp (by omega) hip (by omega) hpdvd hdig
      · exact False.elim (hn_not_top (hTop_mem n hn_lt hn18 i hi18 p hp (by omega) hpdvd))
  refine ⟨N, hNL, ?_⟩
  calc N < 2 * c * S.card := hS_card
    _ ≤ d * S.card := Nat.mul_le_mul_right S.card hd_2c
    _ ≤ d * Good.card := Nat.mul_le_mul_left d (card_le_card hS_sub_Good)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3
