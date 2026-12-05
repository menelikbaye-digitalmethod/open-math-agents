import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Exclude all odd-square friends with at most six distinct primes. -/

-- Credit: @alexbesp18
-- Known bound of Chatterjee, Mandal, and Mandal (arXiv:2404.00624), checked
-- using a finite divisibility test on the prime supports.
/-
Prime-factor reduction from Jeffrey Ward, “Does Ten Have a Friend?” (2008), Theorem 1.
https://arxiv.org/abs/0806.1001
The small-prime comparison uses this proof's kernel-checked finite rational table.

The parity lemmas adapt Left to Solve contributions. Copyright 2026 Guillaume Baud
and the Left to Solve contributors. Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Even-friend lemma and strict abundancy on proper multiples by GitHub @ivillar.
https://github.com/lefttosolve2/open-math-agents/blob/85e08060fe08a3233b86d08123638a2bb5584f5d/proofs/SolitaryNumber.is_ten_solitary.R1.H1.lean
Odd-square lemma by GitHub @JamesSlash.
https://github.com/lefttosolve2/open-math-agents/blob/85e08060fe08a3233b86d08123638a2bb5584f5d/proofs/SolitaryNumber.is_ten_solitary.R1.H2.lean
Adaptation uses Open Proof Network's original Friendly predicate, extracts the reusable
odd-square lemma, and adds the remaining divisibility and distinct-prime arguments.
-/


open ArithmeticFunction SolitaryNumber
open scoped ArithmeticFunction.sigma

namespace OpnTen

-- The parity lemmas adapt the Apache-2.0 LeftToSolve contributions
-- SolitaryNumber.is_ten_solitary.R1.H1 (ivillar) and .R1.H2.
/-- A proper multiple has strictly larger abundancy: `σ(a) c < σ(a c)` for `c ≥ 2`. -/
lemma sigma_mul_lt (a c : ℕ) (ha : 0 < a) (hc : 2 ≤ c) : σ 1 a * c < σ 1 (a * c) := by
  rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
  have hac : a * c ≠ 0 := by positivity
  have hinj : Set.InjOn (fun d => d * c) (a.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right (by omega) hxy
  rw [← Finset.sum_image (f := fun x => x) hinj]
  apply Finset.sum_lt_sum_of_subset (i := 1)
  · exact Nat.one_mem_divisors.mpr hac
  · intro h1
    obtain ⟨d, _, hd1⟩ := Finset.mem_image.mp h1
    have := Nat.eq_one_of_mul_eq_one_left hd1
    omega
  · norm_num
  · intro j _ _
    exact Nat.zero_le j
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hda, _⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hda c, hac⟩

lemma sigma_ten : σ 1 10 = 18 := by
  rw [sigma_one_apply]
  decide

theorem even_friend : ∀ m : ℕ, 0 < m → Even m → σ 1 m * 10 = 18 * m → m = 10 := by
  intro m hm hev h
  obtain ⟨k, hk⟩ := hev
  obtain ⟨c, rfl⟩ : ∃ c, m = 10 * c := ⟨m / 10, by omega⟩
  have hc : 1 ≤ c := by omega
  by_contra hne
  have hc2 : 2 ≤ c := by omega
  have := sigma_mul_lt 10 c (by norm_num) hc2
  rw [sigma_ten] at this
  omega


theorem square_of_odd_sigma {n : ℕ} : Odd n → Odd (σ 1 n) → IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    intro hn hσ
    have h (i : ℕ) : Odd (p ^ i) := ((Nat.odd_pow_iff hk.ne').1 hn).pow
    rw [sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd] at hσ
    simp [h, Nat.odd_iff] at hσ
    exact ⟨p ^ (k / 2), by rw [← pow_add]; congr 1; omega⟩
  | coprime a b ha hb hab ihA ihB =>
    intro hn hσ
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hσ
    exact (ihA (Nat.odd_mul.1 hn).1 (Nat.odd_mul.1 hσ).1).mul (ihB (Nat.odd_mul.1 hn).2 (Nat.odd_mul.1 hσ).2)

lemma pow_even_dvd_of_square {n p k : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (hp : p.Prime) (h : p ^ (2*k+1) ∣ n) : p ^ (2*k+2) ∣ n := by
  obtain ⟨r, rfl⟩ := hs
  have hr : r ≠ 0 := by aesop
  rw [hp.pow_dvd_iff_le_factorization hn, Nat.factorization_mul hr hr,
    Finsupp.add_apply] at h ⊢
  omega

lemma square_dvd {n p : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (hp : p.Prime) (h : p ∣ n) : p ^ 2 ∣ n :=
  pow_even_dvd_of_square (k := 0) hn hs hp (by simpa using h)

lemma divisor_abundancy_le {a n : ℕ} (ha : 0 < a) (hna : 0 < n)
    (hd : a ∣ n) (h : σ 1 n * 10 = 18 * n) : σ 1 a * 10 ≤ 18 * a := by
  obtain ⟨c, rfl⟩ := hd
  have hc : 0 < c := Nat.pos_of_ne_zero (by aesop)
  have hm : σ 1 a * c ≤ σ 1 (a*c) := by
    by_cases he : c = 1
    · simp [he]
    · exact (sigma_mul_lt a c ha (by omega)).le
  apply Nat.le_of_mul_le_mul_right (c := c) _ hc
  calc
    σ 1 a * 10 * c = σ 1 a * c * 10 := by ac_rfl
    _ ≤ σ 1 (a*c) * 10 := Nat.mul_le_mul_right _ hm
    _ = 18 * a * c := h.trans (by ac_rfl)

lemma prime_dvd_of_dvd_sigma {p n : ℕ} (hp : p.Prime) (hp18 : ¬ p ∣ 18)
    (h : σ 1 n * 10 = 18 * n) (hd : p ∣ σ 1 n) : p ∣ n :=
  (hp.dvd_mul.mp (h ▸ dvd_mul_of_dvd_left hd 10)).resolve_left hp18

private lemma sigma_power_eval {p e v : ℕ} (hp : p.Prime)
    (hv : ∑ i ∈ Finset.range (e+1), p^i = v) : σ 1 (p^e) = v :=
  (sigma_one_apply_prime_pow hp).trans hv

private lemma sigma_product_eval {a b x y : ℕ} (hc : Nat.Coprime a b)
    (ha : σ 1 a = x) (hb : σ 1 b = y) : σ 1 (a*b) = x*y :=
  (isMultiplicative_sigma.map_mul_of_coprime hc).trans (congrArg₂ (· * ·) ha hb)

private lemma three_four_five_two_abundant :
    18 * (3^4 * 5^2) < σ 1 (3^4 * 5^2) * 10 := by
  have h : σ 1 (3^4*5^2) = 121*31 :=
    (sigma_product_eval
      (by decide : Nat.Coprime (3^4) (5^2))
      (sigma_power_eval (p := 3) (e := 4) (v := 121) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 5) (e := 2) (v := 31) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [h]
  norm_num

private lemma three_two_five_four_abundant :
    18 * (3^2 * 5^4) < σ 1 (3^2 * 5^4) * 10 := by
  have h : σ 1 (3^2*5^4) = 13*781 :=
    (sigma_product_eval
      (by decide : Nat.Coprime (3^2) (5^4))
      (sigma_power_eval (p := 3) (e := 2) (v := 13) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 5) (e := 4) (v := 781) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [h]
  norm_num

private lemma two_two_subindex : σ 1 (3^2 * 5^2) = 403 := by
  have h : σ 1 (3^2*5^2) = 13*31 :=
    (sigma_product_eval
      (by decide : Nat.Coprime (3^2) (5^2))
      (sigma_power_eval (p := 3) (e := 2) (v := 13) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 5) (e := 2) (v := 31) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [h]

private lemma forced_subindex_abundant :
    18 * (3^2*5^2*13^2*31^2) < σ 1 (3^2*5^2*13^2*31^2) * 10 := by
  have h : σ 1 (3^2*5^2*13^2*31^2) = 13*31*183*993 :=
    (sigma_product_eval
      (by decide : Nat.Coprime (3^2*5^2*13^2) (31^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (3^2*5^2) (13^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (3^2) (5^2))
      (sigma_power_eval (p := 3) (e := 2) (v := 13) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 5) (e := 2) (v := 31) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 13) (e := 2) (v := 183) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 31) (e := 2) (v := 993) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [h]
  norm_num

lemma three_not_dvd {n : ℕ} (hn : 0 < n) (hs : IsSquare n) (h5 : 5 ∣ n)
    (h : σ 1 n * 10 = 18 * n) : ¬ 3 ∣ n := by
  intro h3
  have h32 := square_dvd hn.ne' hs (by decide : Nat.Prime 3) h3
  have h52 := square_dvd hn.ne' hs (by decide : Nat.Prime 5) h5
  have h34 : ¬ 3^4 ∣ n := by
    intro hd
    have hm := (by decide : Nat.Coprime (3^4) (5^2)).mul_dvd_of_dvd_of_dvd hd h52
    exact (not_lt_of_ge (divisor_abundancy_le (by decide) hn hm h))
      three_four_five_two_abundant
  have h54 : ¬ 5^4 ∣ n := by
    intro hd
    have hm := (by decide : Nat.Coprime (3^2) (5^4)).mul_dvd_of_dvd_of_dvd h32 hd
    exact (not_lt_of_ge (divisor_abundancy_le (by decide) hn hm h))
      three_two_five_four_abundant
  have h225 := (by decide : Nat.Coprime (3^2) (5^2)).mul_dvd_of_dvd_of_dvd h32 h52
  obtain ⟨k, hk⟩ := h225
  have hk3 : ¬ 3 ∣ k := by
    intro hkd
    have hd : 3^3 ∣ n := hk ▸ (show 3^3 ∣ 3^2 * 5^2 * k from by
      obtain ⟨j, rfl⟩ := hkd
      exact ⟨25*j, by ring⟩)
    exact h34 (pow_even_dvd_of_square (k := 1) hn.ne' hs (by decide) hd)
  have hk5 : ¬ 5 ∣ k := by
    intro hkd
    have hd : 5^3 ∣ n := hk ▸ (show 5^3 ∣ 3^2 * 5^2 * k from by
      obtain ⟨j, rfl⟩ := hkd
      exact ⟨9*j, by ring⟩)
    exact h54 (pow_even_dvd_of_square (k := 1) hn.ne' hs (by decide) hd)
  have hcop : Nat.Coprime (3^2 * 5^2) k :=
    (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hk3).pow_left 2).mul_left
      (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hk5).pow_left 2)
  have hsig : σ 1 n = 403 * σ 1 k := by
    rw [hk, isMultiplicative_sigma.map_mul_of_coprime hcop, two_two_subindex]
  have h13 : 13^2 ∣ n := square_dvd hn.ne' hs (by decide)
    (prime_dvd_of_dvd_sigma (by decide) (by decide) h (by rw [hsig]; exact dvd_mul_of_dvd_left (by decide) _))
  have h31 : 31^2 ∣ n := square_dvd hn.ne' hs (by decide)
    (prime_dvd_of_dvd_sigma (by decide) (by decide) h (by rw [hsig]; exact dvd_mul_of_dvd_left (by decide) _))
  have hd := (by decide : Nat.Coprime (3^2*5^2*13^2) (31^2)).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime (3^2*5^2) (13^2)).mul_dvd_of_dvd_of_dvd
      ⟨k, hk⟩ h13) h31
  exact (not_lt_of_ge (divisor_abundancy_le (by decide) hn hd h)) forced_subindex_abundant


private def envelope (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private lemma envelope_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ envelope p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold envelope
  exact div_nonneg (by linarith) (by linarith)

private lemma index_le_envelope (n : ℕ) : (σ 1 n : ℚ) / (n : ℚ)
    ≤ ∏ p ∈ n.primeFactors, envelope p := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => norm_num
  | one => norm_num
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton]
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℚ) < p := by positivity
    rw [Nat.cast_pow, envelope, div_le_div_iff₀ (pow_pos hp0 _) (sub_pos.mpr hp')]
    have hgeom : (σ 1 (p^k) : ℚ) * ((p : ℚ) - 1) + 1 = (p : ℚ)^(k+1) := by
      have he : (p : ℚ) - 1 + 1 = (p : ℚ) := by ring
      simpa only [he, sigma_one_apply_prime_pow hp, Nat.cast_sum, Nat.cast_pow] using
        geom_sum_mul_add ((p : ℚ)-1) (k+1)
    rw [pow_succ, mul_comm ((p : ℚ)^k)] at hgeom
    linarith
  | coprime a b ha hb hab iha ihb =>
    rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors,
      isMultiplicative_sigma.map_mul_of_coprime hab, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
    have hpa : 0 ≤ ∏ p ∈ a.primeFactors, envelope p :=
      Finset.prod_nonneg fun p hp => envelope_nonneg (Nat.prime_of_mem_primeFactors hp).two_le
    exact mul_le_mul iha ihb (by positivity) hpa

private def small : Finset ℕ := {5, 7, 11, 13, 17, 19, 23}
private def case17 : Finset ℕ := {5, 7, 11, 13, 17}
private def case19 : Finset ℕ := {5, 7, 11, 13, 19}
private def case23 : Finset ℕ := {5, 7, 11, 13, 23}

-- Every subset of the seven small primes has a safe bound or is one of three exceptions.
private lemma small_table :
    ∀ a ∈ small.powerset, 5 ∈ a → a.card ≤ 5 →
      (∏ p ∈ a, envelope p) * (29/28 : ℚ)^(5-a.card) < 9/5 ∨
        a = case17 ∨ a = case19 ∨ a = case23 := by
  decide +kernel

private lemma small_prime_or_large {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    p ∈ small ∨ 29 ≤ p := by
  by_cases h : 29 ≤ p
  · exact Or.inr h
  · have hlow := hp.two_le
    interval_cases p <;> norm_num [small] at *

private lemma envelope_le_of_ge_29 {p : ℕ} (hp : 29 ≤ p) : envelope p ≤ (29/28 : ℚ) := by
  have hp' : (29 : ℚ) ≤ p := by exact_mod_cast hp
  rw [envelope, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma few_prime_cases {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h5 : 5 ∈ s) (hc : s.card ≤ 5)
    (hprod : (9/5 : ℚ) ≤ ∏ p ∈ s, envelope p) :
    s = case17 ∨ s = case19 ∨ s = case23 := by
  let a := s ∩ small
  have has : a ⊆ s := Finset.inter_subset_left
  have h5a : 5 ∈ a := Finset.mem_inter.mpr ⟨h5, by decide⟩
  have hca : a.card ≤ 5 := (Finset.card_le_card has).trans hc
  have hbcard : (s \ a).card ≤ 5 - a.card := by
    have := Finset.card_sdiff_add_card_eq_card has
    omega
  have hb : (∏ p ∈ s \ a, envelope p) ≤ (29/28 : ℚ)^(s \ a).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      exact envelope_nonneg (hs p (Finset.mem_sdiff.mp hp).1).1.two_le
    · intro p hp
      obtain ⟨hps, hpna⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpprime, hp2, hp3⟩ := hs p hps
      exact envelope_le_of_ge_29
        ((small_prime_or_large hpprime hp2 hp3).resolve_left
          (fun hpm => hpna (Finset.mem_inter.mpr ⟨hps, hpm⟩)))
  have hpa : 0 ≤ ∏ p ∈ a, envelope p :=
    Finset.prod_nonneg fun p hp => envelope_nonneg (hs p (has hp)).1.two_le
  have hle : (∏ p ∈ s, envelope p) ≤ (∏ p ∈ a, envelope p) * (29/28 : ℚ)^(5-a.card) := by
    rw [← Finset.prod_sdiff has, mul_comm]
    exact mul_le_mul_of_nonneg_left (hb.trans (pow_le_pow_right₀ (by norm_num) hbcard)) hpa
  obtain h | h | h | h := small_table a (Finset.mem_powerset.mpr Finset.inter_subset_right) h5a hca
  · exact False.elim (not_lt_of_ge (hprod.trans hle) h)
  · left
    have hac : a.card = 5 := h ▸ (by decide)
    exact (Finset.eq_of_subset_of_card_le has (by omega)).symm.trans h
  · right; left
    have hac : a.card = 5 := h ▸ (by decide)
    exact (Finset.eq_of_subset_of_card_le has (by omega)).symm.trans h
  · right; right
    have hac : a.card = 5 := h ▸ (by decide)
    exact (Finset.eq_of_subset_of_card_le has (by omega)).symm.trans h


private lemma case17_abundant : 18 * (5^2*7^2*11^2*13^2*17^2) < σ 1 (5^2*7^2*11^2*13^2*17^2) * 10 := by
  have h : σ 1 (5^2*7^2*11^2*13^2*17^2) = 31*57*133*183*307 :=
    (sigma_product_eval
      (by decide : Nat.Coprime (5^2*7^2*11^2*13^2) (17^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (5^2*7^2*11^2) (13^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (5^2*7^2) (11^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (5^2) (7^2))
      (sigma_power_eval (p := 5) (e := 2) (v := 31) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 7) (e := 2) (v := 57) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 11) (e := 2) (v := 133) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 13) (e := 2) (v := 183) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 17) (e := 2) (v := 307) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [h]
  norm_num

private lemma case19_abundant : 18 * (5^2*7^2*11^2*13^2*19^2) < σ 1 (5^2*7^2*11^2*13^2*19^2) * 10 := by
  have h : σ 1 (5^2*7^2*11^2*13^2*19^2) = 31*57*133*183*381 :=
    (sigma_product_eval
      (by decide : Nat.Coprime (5^2*7^2*11^2*13^2) (19^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (5^2*7^2*11^2) (13^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (5^2*7^2) (11^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (5^2) (7^2))
      (sigma_power_eval (p := 5) (e := 2) (v := 31) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 7) (e := 2) (v := 57) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 11) (e := 2) (v := 133) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 13) (e := 2) (v := 183) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 19) (e := 2) (v := 381) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [h]
  norm_num

private lemma case23_four_abundant : 18 * (5^4*7^2*11^2*13^2*23^2) < σ 1 (5^4*7^2*11^2*13^2*23^2) * 10 := by
  have h : σ 1 (5^4*7^2*11^2*13^2*23^2) = 781*57*133*183*553 :=
    (sigma_product_eval
      (by decide : Nat.Coprime (5^4*7^2*11^2*13^2) (23^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (5^4*7^2*11^2) (13^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (5^4*7^2) (11^2))
      (sigma_product_eval
      (by decide : Nat.Coprime (5^4) (7^2))
      (sigma_power_eval (p := 5) (e := 4) (v := 781) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 7) (e := 2) (v := 57) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 11) (e := 2) (v := 133) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 13) (e := 2) (v := 183) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 23) (e := 2) (v := 553) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [h]
  norm_num

private lemma p31_of_five_square {n : ℕ} (hn : 0 < n) (hs : IsSquare n)
    (h5 : 5^2 ∣ n) (h54 : ¬ 5^4 ∣ n) (h : σ 1 n * 10 = 18 * n) : 31 ∣ n := by
  obtain ⟨k, hk⟩ := h5
  have hk5 : ¬ 5 ∣ k := by
    intro hkd
    have hd : 5^3 ∣ n := by
      rw [hk]
      obtain ⟨j, rfl⟩ := hkd
      exact ⟨j, by ring⟩
    exact h54 (pow_even_dvd_of_square (k := 1) hn.ne' hs (by decide) hd)
  have hcop : Nat.Coprime (5^2) k :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hk5).pow_left 2
  have h25 : σ 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  apply prime_dvd_of_dvd_sigma (by decide) (by decide) h
  rw [hk, isMultiplicative_sigma.map_mul_of_coprime hcop, h25]
  exact dvd_mul_right _ _

lemma six_factors {n : ℕ} (hn : 0 < n) (hs : IsSquare n) (hc : Nat.Coprime n 6)
    (h5 : 5 ∣ n) (h : σ 1 n * 10 = 18 * n) : 6 ≤ n.primeFactors.card := by
  by_contra! hcard
  have hindex : (σ 1 n : ℚ) / (n : ℚ) = 9/5 := by
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have hq : (σ 1 n : ℚ)*10 = 18*(n : ℚ) := by exact_mod_cast h
    apply (div_eq_iff hnq.ne').2
    linarith
  have hp5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn.ne'⟩
  have hp {p : ℕ} (hm : p ∈ n.primeFactors) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpp, ?_, ?_⟩
    · rintro rfl
      have h2 : Nat.Coprime 2 6 := hc.coprime_dvd_left hpd
      exact (by decide : ¬ Nat.Coprime 2 6) h2
    · rintro rfl
      have h3 : Nat.Coprime 3 6 := hc.coprime_dvd_left hpd
      exact (by decide : ¬ Nat.Coprime 3 6) h3
  have hupper := index_le_envelope n
  rw [hindex] at hupper
  obtain h17 | h19 | h23 := few_prime_cases (fun _ hm => hp hm) hp5 (by omega) hupper
  all_goals
    have hsq {p : ℕ} (hm : p ∈ n.primeFactors) : p^2 ∣ n :=
      square_dvd hn.ne' hs (Nat.mem_primeFactors.mp hm).1 (Nat.mem_primeFactors.mp hm).2.1
  · have hm {p : ℕ} (hx : p ∈ case17) : p^2 ∣ n := hsq (h17 ▸ hx)
    have hd : 5^2*7^2*11^2*13^2*17^2 ∣ n :=
      (by decide : Nat.Coprime (5^2*7^2*11^2*13^2) (17^2)).mul_dvd_of_dvd_of_dvd
        ((by decide : Nat.Coprime (5^2*7^2*11^2) (13^2)).mul_dvd_of_dvd_of_dvd
          ((by decide : Nat.Coprime (5^2*7^2) (11^2)).mul_dvd_of_dvd_of_dvd
            ((by decide : Nat.Coprime (5^2) (7^2)).mul_dvd_of_dvd_of_dvd
              (hm (by decide)) (hm (by decide))) (hm (by decide))) (hm (by decide))) (hm (by decide))
    exact (not_lt_of_ge (divisor_abundancy_le (by decide) hn hd h)) case17_abundant
  · have hm {p : ℕ} (hx : p ∈ case19) : p^2 ∣ n := hsq (h19 ▸ hx)
    have hd : 5^2*7^2*11^2*13^2*19^2 ∣ n :=
      (by decide : Nat.Coprime (5^2*7^2*11^2*13^2) (19^2)).mul_dvd_of_dvd_of_dvd
        ((by decide : Nat.Coprime (5^2*7^2*11^2) (13^2)).mul_dvd_of_dvd_of_dvd
          ((by decide : Nat.Coprime (5^2*7^2) (11^2)).mul_dvd_of_dvd_of_dvd
            ((by decide : Nat.Coprime (5^2) (7^2)).mul_dvd_of_dvd_of_dvd
              (hm (by decide)) (hm (by decide))) (hm (by decide))) (hm (by decide))) (hm (by decide))
    exact (not_lt_of_ge (divisor_abundancy_le (by decide) hn hd h)) case19_abundant
  · have hm {p : ℕ} (hx : p ∈ case23) : p^2 ∣ n := hsq (h23 ▸ hx)
    have h54 : ¬ 5^4 ∣ n := by
      intro h54
      have hd : 5^4*7^2*11^2*13^2*23^2 ∣ n :=
        (by decide : Nat.Coprime (5^4*7^2*11^2*13^2) (23^2)).mul_dvd_of_dvd_of_dvd
          ((by decide : Nat.Coprime (5^4*7^2*11^2) (13^2)).mul_dvd_of_dvd_of_dvd
            ((by decide : Nat.Coprime (5^4*7^2) (11^2)).mul_dvd_of_dvd_of_dvd
              ((by decide : Nat.Coprime (5^4) (7^2)).mul_dvd_of_dvd_of_dvd
                h54 (hm (by decide))) (hm (by decide))) (hm (by decide))) (hm (by decide))
      exact (not_lt_of_ge (divisor_abundancy_le (by decide) hn hd h)) case23_four_abundant
    have h31 : 31 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, p31_of_five_square hn hs (hsq hp5) h54 h, hn.ne'⟩
    exact (by decide : 31 ∉ case23) (h23 ▸ h31)

theorem ward_reduction : ∀ n : ℕ, Friendly n 10 → n = 10 ∨
    (Odd n ∧ IsSquare n ∧ Nat.Coprime n 6 ∧ 5 ∣ n ∧ 6 ≤ n.primeFactors.card) := by
  intro n hf
  obtain ⟨hn, _, h⟩ := hf
  rw [sigma_ten] at h
  by_cases he : Even n
  · exact Or.inl (even_friend n hn he h)
  · right
    have hodd := Nat.not_even_iff_odd.mp he
    have hsig : Odd (σ 1 n) := Nat.odd_iff.mpr (by obtain ⟨k, hk⟩ := hodd; omega)
    have hs := square_of_odd_sigma hodd hsig
    have h5 : 5 ∣ n := by omega
    have h3 := three_not_dvd hn hs h5 h
    have h2 : ¬ 2 ∣ n := by simpa [← even_iff_two_dvd] using he
    have hc : Nat.Coprime n 6 := by
      rw [show (6 : ℕ) = 2*3 by decide, Nat.coprime_mul_iff_right]
      exact ⟨((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr h2).symm,
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm⟩
    exact ⟨hodd, hs, hc, h5, six_factors hn hs hc h5 h⟩

/-- The remaining case is equivalent to the original conjecture under the original Friendly definition. -/
theorem ward_residual_iff :
    IsSolitary 10 ↔ ∀ n : ℕ, Odd n → IsSquare n → Nat.Coprime n 6 → 5 ∣ n →
      6 ≤ n.primeFactors.card → Friendly n 10 = False := by
  constructor
  · intro h n hn _ _ _ _
    refine propext (iff_false_intro fun hf => ?_)
    have he := h.2 n hf
    exact (by decide : ¬ Odd 10) (he ▸ hn)
  · intro h
    refine ⟨by decide, fun n hf => ?_⟩
    obtain he | ⟨hodd, hs, hc, h5, h6⟩ := ward_reduction n hf
    · exact he
    · exact False.elim ((h n hodd hs hc h5 h6) ▸ hf)

end OpnTen


/-!
Prime support constraints for the friend-of-10 search. These implement the
odd-exponent source and closure conditions used by Chatterjee–Mandal–Mandal
(arXiv:2404.00624) and Fifka (arXiv:2611.28126). The numerical search is kept
outside these algebraic lemmas.
-/

namespace TenPrimeSupply

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def geometric (p k : ℕ) : ℕ := ∑ i ∈ Finset.range k, p ^ i

theorem square_even_factorization {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n) (p : ℕ) :
    Even (n.factorization p) := by
  obtain ⟨a, rfl⟩ := hs
  have ha : a ≠ 0 := by intro he; subst a; simp at hn
  rw [Nat.factorization_mul ha ha, Finsupp.add_apply]
  exact ⟨_, rfl⟩

private theorem incoming_target {n r : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (h5 : 5 ∣ n) (heq : 5 * σ 1 n = 9 * n)
    (hrp : r.Prime) (hr : r ∈ insert 3 n.primeFactors) : r ∣ σ 1 n := by
  rcases Finset.mem_insert.mp hr with rfl | hr
  · omega
  by_cases hr5 : r = 5
  · subst r
    have hd : 25 ∣ n := by
      obtain ⟨a,rfl⟩ := hs
      have ha : 5 ∣ a := by
        rcases (by decide : Nat.Prime 5).dvd_mul.mp h5 with h | h <;> exact h
      obtain ⟨q,rfl⟩ := ha
      use q * q
      ring
    omega
  · have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) 9
    rw [← heq] at hd
    refine (hrp.dvd_mul.mp hd).resolve_left ?_
    exact fun h => hr5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h |>.resolve_left hrp.ne_one)

theorem outgoing_support {n r : ℕ} (hn : n ≠ 0) (heq : 5 * σ 1 n = 9 * n)
    (hr : r.Prime) (hd : r ∣ σ 1 n) : r ∈ insert 3 n.primeFactors := by
  have hh := dvd_mul_of_dvd_right hd 5
  rw [heq] at hh
  rcases hr.dvd_mul.mp hh with h9 | hN
  · have h3 : r ∣ 3 := by
      rw [show (9 : ℕ) = 3 * 3 by decide] at h9
      exact (hr.dvd_mul.mp h9).elim id id
    have he := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3).resolve_left hr.ne_one
    simp [he]
  · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hr,hN,hn⟩)

theorem incoming_supply {n r : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (h5 : 5 ∣ n) (heq : 5 * σ 1 n = 9 * n)
    (hrp : r.Prime) (hr : r ∈ insert 3 n.primeFactors) :
    ∃ p ∈ n.primeFactors, ∃ k : ℕ, Odd k ∧ r ∣ geometric p k ∧
      ∀ t : ℕ, t.Prime → t ∣ geometric p k → t ∈ insert 3 n.primeFactors := by
  have hd := incoming_target hn hs h5 heq hrp hr
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn] at hd
  obtain ⟨p,hp,hpr⟩ := (hrp.prime.dvd_finsetProd_iff _).mp hd
  refine ⟨p,hp,n.factorization p+1, ?_, ?_, ?_⟩
  · rw [Nat.odd_iff]
    obtain ⟨k,hk⟩ := square_even_factorization hn hs p
    omega
  · simpa [geometric] using hpr
  · intro t ht hd
    apply outgoing_support hn heq ht
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    apply hd.trans
    simpa only [geometric, Nat.mul_one] using
      (Finset.dvd_prod_of_mem (fun q => geometric q (n.factorization q + 1)) hp)

theorem geometric_pow_eq_one {p k r : ℕ} (hd : r ∣ geometric p k) :
    (p : ZMod r) ^ k = 1 := by
  have hz : (geometric p k : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hg := geom_sum_mul (p : ZMod r) k
  have hcast : (geometric p k : ZMod r) = ∑ i ∈ Finset.range k, (p : ZMod r)^i := by
    simp [geometric]
  rw [← hcast,hz,zero_mul] at hg
  exact sub_eq_zero.mp hg.symm

theorem mod_one_of_geometric_dvd_of_two_power {p r k a : ℕ} (hr : r.Prime)
    (hk : Odd k) (ha : r - 1 = 2 ^ a) (hd : r ∣ geometric p k) :
    p % r = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hpow := geometric_pow_eq_one hd
  have hpn : (p : ZMod r) ≠ 0 := by
    intro hp
    have hk0 : k ≠ 0 := by obtain ⟨j,hj⟩ := hk; omega
    rw [hp, zero_pow hk0] at hpow
    exact zero_ne_one hpow
  have horderK := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have horderR := ZMod.orderOf_dvd_card_sub_one hpn
  have ho := hk.of_dvd_nat horderK
  rw [ha] at horderR
  have hcop := ho.coprime_two_right.pow_right a
  have horder : orderOf (p : ZMod r) = 1 := by
    have he : Nat.gcd (orderOf (p : ZMod r)) (2 ^ a) = orderOf (p : ZMod r) :=
      Nat.gcd_eq_left horderR
    exact he.symm.trans hcop
  have hp1 : (p : ZMod r) = 1 := orderOf_eq_one_iff.mp horder
  have hm := (ZMod.natCast_eq_natCast_iff' p 1 r).mp (by simpa using hp1)
  simpa [Nat.mod_eq_of_lt hr.one_lt] using hm

theorem primes_one_mod_three_and_five {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (h5 : 5 ∣ n) (heq : 5 * σ 1 n = 9 * n) :
    (∃ p ∈ n.primeFactors, p % 3 = 1) ∧ (∃ p ∈ n.primeFactors, p % 5 = 1) := by
  obtain ⟨p,hp,k,hk,hgeom,_⟩ := incoming_supply hn hs h5 heq
    (by decide : Nat.Prime 3) (Finset.mem_insert_self _ _)
  have hp5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h5,hn⟩
  obtain ⟨q,hq,l,hl,hgeom',_⟩ := incoming_supply hn hs h5 heq
    (by decide : Nat.Prime 5) (Finset.mem_insert_of_mem hp5)
  exact ⟨⟨p,hp,mod_one_of_geometric_dvd_of_two_power (by decide) hk
    (by decide : 3 - 1 = 2 ^ 1) hgeom⟩,
    ⟨q,hq,mod_one_of_geometric_dvd_of_two_power (by decide) hl
      (by decide : 5 - 1 = 2 ^ 2) hgeom'⟩⟩

end TenPrimeSupply

namespace TenPrimeSupply

theorem geometric_dvd_of_dvd {p a b : ℕ} (h : a ∣ b) :
    geometric p a ∣ geometric p b := by
  obtain ⟨m,rfl⟩ := h
  induction m with
  | zero => simp [geometric]
  | succ m ih =>
    have he : geometric p (a * (m+1)) =
        geometric p a + p^a * geometric p (a*m) := by
      rw [Nat.mul_succ, Nat.add_comm (a*m) a]
      simp only [geometric, Finset.sum_range_add, Finset.mul_sum, pow_add]
    rw [he]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

theorem length_dvd_of_mod_one {p k r : ℕ} (hp : (p : ZMod r) = 1)
    (hd : r ∣ geometric p k) : r ∣ k := by
  have hzero : (geometric p k : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he : (geometric p k : ZMod r) = (k : ZMod r) := by
    simp [geometric,hp]
  rw [he] at hzero
  exact (ZMod.natCast_eq_zero_iff _ _).mp hzero

theorem length_dvd_of_prime_order {p k r d : ℕ} (hdp : d.Prime)
    (hp : (p : ZMod r) ≠ 1) (hpow : (p : ZMod r)^d = 1)
    (hd : r ∣ geometric p k) : d ∣ k := by
  have hord : orderOf (p : ZMod r) ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have he := ((Nat.dvd_prime hdp).mp hord).resolve_left
    (fun h => hp (orderOf_eq_one_iff.mp h))
  rw [← he]
  exact orderOf_dvd_iff_pow_eq_one.mpr (geometric_pow_eq_one hd)

theorem odd_part_pow_eq_one {p k r a b : ℕ} (hr : r.Prime)
    (hk : Odd k) (hrb : r-1 = 2^a*b) (hd : r ∣ geometric p k) :
    (p : ZMod r) ^ b = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hpow := geometric_pow_eq_one hd
  have hpn : (p : ZMod r) ≠ 0 := by
    intro hp
    have hk0 : k ≠ 0 := by obtain ⟨i,hi⟩ := hk; omega
    rw [hp, zero_pow hk0] at hpow
    exact zero_ne_one hpow
  have hkord := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hford := ZMod.orderOf_dvd_card_sub_one hpn
  rw [hrb] at hford
  have hcop := (hk.of_dvd_nat hkord).coprime_two_right.pow_right a
  exact orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_left hford)

theorem forbidden_cofactor {S : Finset ℕ} {p d k c : ℕ} (hc : 1 < c)
    (hcd : c ∣ geometric p d) (hcop : c.Coprime (∏ q ∈ S, q))
    (hdk : d ∣ k) :
    ¬ (∀ q : ℕ, q.Prime → q ∣ geometric p k → q ∈ S) := by
  intro h
  obtain ⟨q,hqp,hqd⟩ := Nat.exists_prime_and_dvd (n := c) (by omega)
  have hqs := h q hqp (hqd.trans (hcd.trans (geometric_dvd_of_dvd hdk)))
  have hprod : q ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hqs
  have hq1 := Nat.dvd_gcd hqd hprod
  change Nat.gcd c (∏ q ∈ S, q) = 1 at hcop
  rw [hcop] at hq1
  exact hqp.ne_one (Nat.dvd_one.mp hq1)

end TenPrimeSupply

namespace TenPrimeSupply

private def powResidueAux (p m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => p^k % m
  | fuel+1, k =>
    if k = 0 then 1 % m else
      let x := powResidueAux p m fuel (k/2)
      if k % 2 = 0 then (x*x) % m else ((x*x) % m * (p%m)) % m

private theorem powResidueAux_eq (p m fuel k : ℕ) :
    powResidueAux p m fuel k = p^k % m := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    rw [powResidueAux]
    by_cases h : k = 0
    · simp [h]
    rw [if_neg h, ih]
    by_cases hk : k % 2 = 0
    · rw [if_pos hk, ← Nat.mul_mod,
        show p^k = p^(k/2) * p^(k/2) by
          conv_lhs => rw [show k = k/2 + k/2 by omega]
          rw [pow_add]]
    · rw [if_neg hk, ← Nat.mul_mod (p^(k/2)) (p^(k/2)) m,
        ← Nat.mul_mod (p^(k/2) * p^(k/2)) p m,
        show p^k = p^(k/2) * p^(k/2) * p by
          conv_lhs => rw [show k = k/2 + k/2 + 1 by omega]
          rw [pow_succ, pow_add]]

def powResidue (p k m : ℕ) : ℕ := powResidueAux p m (k.log2+1) k

theorem powResidue_eq (p k m : ℕ) : powResidue p k m = p^k % m :=
  powResidueAux_eq _ _ _ _

end TenPrimeSupply

namespace TenPrimeSupply

private def outsideCofactor (allowed value : ℕ) : ℕ :=
  value / Nat.gcd value (allowed ^ value.log2)

private def outsideCheck (allowed p d : ℕ) : Bool :=
  let value := geometric p d
  let c := outsideCofactor allowed value
  decide (1 < c ∧ c ∣ value ∧ Nat.Coprime c allowed)

def ruledOut (allowed p r : ℕ) : Bool :=
  decide (powResidue p (Nat.divMaxPow (r - 1) 2) r ≠ 1) ||
    ((p % r == 1) && (r ≤ 7) && outsideCheck allowed p r) ||
    ([3,5,7].any fun d =>
      decide (d.Prime ∧ p % r ≠ 1 ∧ powResidue p d r = 1) && outsideCheck allowed p d)

private theorem cast_pow_eq_iff {p d r : ℕ} (hr : 1 < r) :
    (p : ZMod r) ^ d = 1 ↔ (p ^ d) % r = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hr]

private theorem cast_eq_iff {p r : ℕ} (hr : 1 < r) :
    (p : ZMod r) = 1 ↔ p % r = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]

private theorem outsideCheck_sound {S : Finset ℕ} {p d k : ℕ}
    (h : outsideCheck (∏ q ∈ S, q) p d = true) (hdk : d ∣ k) :
    ¬ (∀ q : ℕ, q.Prime → q ∣ geometric p k → q ∈ S) := by
  have hh := of_decide_eq_true h
  exact forbidden_cofactor hh.1 hh.2.1 hh.2.2 hdk

theorem ruledOut_sound {S : Finset ℕ} {p r k : ℕ}
    (hr : r.Prime) (hk : Odd k) (hd : r ∣ geometric p k)
    (h : ruledOut (∏ q ∈ S, q) p r = true) :
    ¬ (∀ q : ℕ, q.Prime → q ∣ geometric p k → q ∈ S) := by
  simp only [ruledOut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true, powResidue_eq] at h
  rcases h with (h | ⟨⟨hm, _⟩, hcheck⟩) | ⟨d, _, ⟨hdp, hp, hm⟩, hcheck⟩
  · have he := Nat.pow_padicValNat_mul_divMaxPow 2 (r-1)
    exact False.elim (h ((cast_pow_eq_iff hr.one_lt).mp (odd_part_pow_eq_one hr hk he.symm hd)))
  · exact outsideCheck_sound hcheck (length_dvd_of_mod_one ((cast_eq_iff hr.one_lt).mpr hm) hd)
  · exact outsideCheck_sound hcheck (length_dvd_of_prime_order hdp
      (fun hh => hp ((cast_eq_iff hr.one_lt).mp hh)) ((cast_pow_eq_iff hr.one_lt).mpr hm) hd)

def closedSupport (s : Finset ℕ) : Bool :=
  let allowed := insert 3 s
  let product := ∏ q ∈ allowed, q
  decide (¬ ∃ r ∈ allowed, ∀ p ∈ s, ruledOut product p r = true)

theorem closedSupport_of_friend {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (h5 : 5 ∣ n) (heq : 5 * ArithmeticFunction.sigma 1 n = 9 * n) :
    closedSupport n.primeFactors = true := by
  unfold closedSupport
  apply decide_eq_true
  rintro ⟨r, hr, hbad⟩
  have hp : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl | h
    · decide
    · exact Nat.prime_of_mem_primeFactors h
  obtain ⟨p, hpm, k, hk, hd, hclosure⟩ := incoming_supply hn hs h5 heq hp hr
  exact ruledOut_sound hp hk hd (hbad p hpm) hclosure

end TenPrimeSupply

namespace TenPrimeSupply

def envelope (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def prefixEnvelope (a b c d : ℕ) : ℚ :=
  envelope 5 * envelope a * envelope b * envelope c * envelope d

def support (a b c d e : ℕ) : Finset ℕ := {5,a,b,c,d,e}

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  cap : ℕ

def rows (i : Fin 17) : Row :=
  ![⟨7,11,13,29,20736⟩,⟨7,11,13,31,426⟩,⟨7,11,13,37,129⟩,
    ⟨7,11,13,41,96⟩,⟨7,11,13,43,86⟩,⟨7,11,13,47,73⟩,
    ⟨7,11,13,53,62⟩,⟨7,11,17,19,2039⟩,⟨7,11,17,23,99⟩,
    ⟨7,11,17,29,51⟩,⟨7,11,17,31,46⟩,⟨7,11,19,23,60⟩,
    ⟨7,11,19,29,38⟩,⟨7,11,19,31,35⟩,⟨7,13,17,19,63⟩,
    ⟨7,13,17,23,39⟩,⟨7,13,19,23,31⟩] i

private def possible2 : Finset ℕ := {7,11,13}
private def possible3 : Finset ℕ := {11,13,17,19}
private def possible4 : Finset ℕ := {13,17,19,23}
private def possible5 : Finset ℕ := {17,19,23,29,31,37,41,43,47,53}

def exceptional (a b c d : ℕ) : Prop :=
  a = 7 ∧ b = 11 ∧ c = 13 ∧ (d = 17 ∨ d = 19 ∨ d = 23)
deriving Decidable

theorem possible2_mem {p : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hhi : p < 15) :
    p ∈ possible2 :=
  (by decide +kernel : ∀ p : Fin 15, p.val.Prime → 7 ≤ p.val → p.val ∈ possible2)
    ⟨p,hhi⟩ hp hlo

theorem possible3_mem {p : ℕ} (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p < 20) :
    p ∈ possible3 :=
  (by decide +kernel : ∀ p : Fin 20, p.val.Prime → 11 ≤ p.val → p.val ∈ possible3)
    ⟨p,hhi⟩ hp hlo

theorem possible4_mem {p : ℕ} (hp : p.Prime) (hlo : 13 ≤ p) (hhi : p < 27) :
    p ∈ possible4 :=
  (by decide +kernel : ∀ p : Fin 27, p.val.Prime → 13 ≤ p.val → p.val ∈ possible4)
    ⟨p,hhi⟩ hp hlo

theorem possible5_mem {p : ℕ} (hp : p.Prime) (hlo : 17 ≤ p) (hhi : p < 58) :
    p ∈ possible5 :=
  (by decide +kernel : ∀ p : Fin 58, p.val.Prime → 17 ≤ p.val → p.val ∈ possible5)
    ⟨p,hhi⟩ hp hlo

theorem prefix_cover :
    ∀ a ∈ possible2, ∀ b ∈ possible3, ∀ c ∈ possible4, ∀ d ∈ possible5,
      a < b → b < c → c < d →
      9/5 ≤ prefixEnvelope a b c d * envelope (d+2) →
      exceptional a b c d ∨ ∃ i : Fin 17,
        let r := rows i
        (a,b,c,d) = (r.a,r.b,r.c,r.d) ∧
        prefixEnvelope a b c d * envelope (r.cap+1) < 9/5 := by
  decide +kernel

private def blockWidth : ℕ := 64

def rowCheck (r : Row) : Bool :=
  (List.range (r.cap / blockWidth + 1)).all fun j =>
    (List.range blockWidth).all fun i =>
      let q := j * blockWidth + i
      if r.d < q ∧ q ≤ r.cap ∧ q.Prime then
        !closedSupport (support r.a r.b r.c r.d q)
      else true

theorem rowCheck_sound {r : Row} (hr : rowCheck r = true) {q : ℕ}
    (hqd : r.d < q) (hqc : q ≤ r.cap) (hp : q.Prime) :
    closedSupport (support r.a r.b r.c r.d q) = false := by
  have hj : q / blockWidth ∈ List.range (r.cap / blockWidth + 1) := by
    apply List.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hqc)
  have hi : q % blockWidth ∈ List.range blockWidth :=
    List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hr _ hj) _ hi
  have he : q / blockWidth * blockWidth + q % blockWidth = q := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div q blockWidth
  have hcond : r.d < q ∧ q ≤ r.cap ∧ q.Prime := ⟨hqd,hqc,hp⟩
  simpa only [he, if_pos hcond, Bool.not_eq_true'] using hh

end TenPrimeSupply

namespace TenPrimeSupply

theorem envelope_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ envelope p := by
  have h : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold envelope
  exact div_nonneg (by linarith) (by linarith)

theorem envelope_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    envelope q ≤ envelope p := by
  have h1 : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h2 : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold envelope
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem prefixEnvelope_nonneg {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    0 ≤ prefixEnvelope a b c d := by
  unfold prefixEnvelope
  have h5 := envelope_nonneg (show 2 ≤ 5 by decide)
  have h1 := envelope_nonneg ha
  have h2 := envelope_nonneg hb
  have h3 := envelope_nonneg hc
  have h4 := envelope_nonneg hd
  positivity

private theorem ratio_antitone {a b c d e a' b' c' d' e' : ℕ}
    (ha : 2 ≤ a') (hb : 2 ≤ b') (hc : 2 ≤ c') (hd : 2 ≤ d') (he : 2 ≤ e')
    (haa : a' ≤ a) (hbb : b' ≤ b) (hcc : c' ≤ c) (hdd : d' ≤ d) (hee : e' ≤ e) :
    prefixEnvelope a b c d * envelope e ≤ prefixEnvelope a' b' c' d' * envelope e' := by
  have h5 : 0 ≤ envelope 5 := envelope_nonneg (by decide)
  have hna := envelope_nonneg (ha.trans haa)
  have hnb := envelope_nonneg (hb.trans hbb)
  have hnc := envelope_nonneg (hc.trans hcc)
  have hnd := envelope_nonneg (hd.trans hdd)
  have hne := envelope_nonneg (he.trans hee)
  have hna' := envelope_nonneg ha
  have hnb' := envelope_nonneg hb
  have hnc' := envelope_nonneg hc
  have hnd' := envelope_nonneg hd
  have hne' := envelope_nonneg he
  have ha' := envelope_antitone ha haa
  have hb' := envelope_antitone hb hbb
  have hc' := envelope_antitone hc hcc
  have hd' := envelope_antitone hd hdd
  have he' := envelope_antitone he hee
  unfold prefixEnvelope
  gcongr

theorem numerical_support_cover {a b c d e : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime) (he : e.Prime)
    (h1 : 5 < a) (h2 : a < b) (h3 : b < c) (h4 : c < d) (h5 : d < e)
    (hu : 9/5 ≤ prefixEnvelope a b c d * envelope e) :
    exceptional a b c d ∨ ∃ i : Fin 17,
      let r := rows i
      (a,b,c,d) = (r.a,r.b,r.c,r.d) ∧ e ≤ r.cap := by
  have oa : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have ob : b % 2 = 1 := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  have oc : c % 2 = 1 := Nat.odd_iff.mp (hc.odd_of_ne_two (by omega))
  have od : d % 2 = 1 := Nat.odd_iff.mp (hd.odd_of_ne_two (by omega))
  have oe : e % 2 = 1 := Nat.odd_iff.mp (he.odd_of_ne_two (by omega))
  have a7 : 7 ≤ a := by omega
  have b11 : 11 ≤ b := by
    by_contra! h
    have he9 : b = 9 := by omega
    subst b
    exact (by decide : ¬ Nat.Prime 9) hb
  have c13 : 13 ≤ c := by omega
  have d17 : 17 ≤ d := by
    by_contra! h
    have he15 : d = 15 := by omega
    subst d
    exact (by decide : ¬ Nat.Prime 15) hd
  have a15 : a < 15 := by
    by_contra! h
    have hle := ratio_antitone (a' := 15) (b' := 15) (c' := 15) (d' := 15) (e' := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      h (by omega : 15 ≤ b) (by omega : 15 ≤ c) (by omega : 15 ≤ d) (by omega : 15 ≤ e)
    exact (by decide +kernel : ¬ 9/5 ≤ prefixEnvelope 15 15 15 15 * envelope 15) (hu.trans hle)
  have b20 : b < 20 := by
    by_contra! h
    have hle := ratio_antitone (a' := 7) (b' := 20) (c' := 20) (d' := 20) (e' := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      a7 h (by omega : 20 ≤ c) (by omega : 20 ≤ d) (by omega : 20 ≤ e)
    exact (by decide +kernel : ¬ 9/5 ≤ prefixEnvelope 7 20 20 20 * envelope 20) (hu.trans hle)
  have c27 : c < 27 := by
    by_contra! h
    have hle := ratio_antitone (a' := 7) (b' := 11) (c' := 27) (d' := 27) (e' := 27)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      a7 b11 h (by omega : 27 ≤ d) (by omega : 27 ≤ e)
    exact (by decide +kernel : ¬ 9/5 ≤ prefixEnvelope 7 11 27 27 * envelope 27) (hu.trans hle)
  have d58 : d < 58 := by
    by_contra! h
    have hle := ratio_antitone (a' := 7) (b' := 11) (c' := 13) (d' := 58) (e' := 58)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      a7 b11 c13 h (by omega : 58 ≤ e)
    exact (by decide +kernel : ¬ 9/5 ≤ prefixEnvelope 7 11 13 58 * envelope 58) (hu.trans hle)
  have hprenon := prefixEnvelope_nonneg (by omega : 2 ≤ a) (by omega : 2 ≤ b)
    (by omega : 2 ≤ c) (by omega : 2 ≤ d)
  have hup : 9/5 ≤ prefixEnvelope a b c d * envelope (d+2) := hu.trans
    (mul_le_mul_of_nonneg_left (envelope_antitone (by omega) (by omega : d+2 ≤ e)) hprenon)
  rcases prefix_cover a (possible2_mem ha a7 a15) b (possible3_mem hb b11 b20)
    c (possible4_mem hc c13 c27) d (possible5_mem hd d17 d58) h2 h3 h4 hup with h | ⟨i, hi⟩
  · exact Or.inl h
  · dsimp only at hi
    obtain ⟨hcoords, hcut⟩ := hi
    simp only [Prod.mk.injEq] at hcoords
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hcoords
    have hcapPos : 0 < (rows i).cap := (by decide +kernel : ∀ i : Fin 17, 0 < (rows i).cap) i
    have hcap : e ≤ (rows i).cap := by
      by_contra! hh
      have hle := envelope_antitone (by omega : 2 ≤ (rows i).cap + 1)
        (by omega : (rows i).cap + 1 ≤ e)
      exact (not_le_of_gt hcut) (hu.trans (mul_le_mul_of_nonneg_left hle hprenon))
    exact Or.inr ⟨i,rfl,hcap⟩

end TenPrimeSupply

namespace TenPrimeSupply

private def directedCheck (r : Row) (q target : ℕ) : Bool :=
  let product := 3 * 5 * r.a * r.b * r.c * r.d * q
  [5,r.a,r.b,r.c,r.d,q].all fun p => ruledOut product p target

private theorem directedCheck_sound {r : Row} {q target : ℕ}
    (htarget : target ∈ insert 3 (support r.a r.b r.c r.d q))
    (ha : 5 < r.a) (hab : r.a < r.b) (hbc : r.b < r.c) (hcd : r.c < r.d) (hdq : r.d < q)
    (hcheck : directedCheck r q target = true) :
    closedSupport (support r.a r.b r.c r.d q) = false := by
  unfold closedSupport
  apply decide_eq_false
  intro hc
  apply hc
  refine ⟨target, htarget, fun p hp => ?_⟩
  have hn3 : 3 ∉ support r.a r.b r.c r.d q := by simp [support]; omega
  have hn5 : 5 ∉ ({r.a,r.b,r.c,r.d,q} : Finset ℕ) := by simp; omega
  have hna : r.a ∉ ({r.b,r.c,r.d,q} : Finset ℕ) := by simp; omega
  have hnb : r.b ∉ ({r.c,r.d,q} : Finset ℕ) := by simp; omega
  have hnc : r.c ∉ ({r.d,q} : Finset ℕ) := by simp; omega
  have hnd : r.d ∉ ({q} : Finset ℕ) := by simp; omega
  rw [Finset.prod_insert hn3, support, Finset.prod_insert hn5, Finset.prod_insert hna,
    Finset.prod_insert hnb, Finset.prod_insert hnc, Finset.prod_insert hnd,
    Finset.prod_singleton, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply List.all_eq_true.mp hcheck
  simpa [support] using hp

private def smallDivisor (q : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29].any fun p => decide (p < q) && (q % p == 0)

private theorem smallDivisor_false {q : ℕ} (hq : q.Prime) :
    smallDivisor q = false := by
  rw [Bool.eq_false_iff, smallDivisor]
  intro h
  obtain ⟨p, hmem, hpm⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hpm
  obtain ⟨hlt,hmod⟩ := hpm
  have hp : p ∈ ([2,3,5,7,11,13,17,19,23,29] : List ℕ) → 2 ≤ p ∧ p ≤ 29 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  obtain ⟨hlo,hhi⟩ := hp hmem
  exact (Nat.prime_def_lt'.mp hq).2 p hlo (of_decide_eq_true hlt) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod))

private def majorCheck (r : Row) (target window : ℕ) : Bool :=
  (List.range 64).all fun i => 
    let q := window * 64 + i
    if q ≤ r.d ∨ r.cap < q then true else
      smallDivisor q || directedCheck r q target

private theorem majorCheck_sound {r : Row} {q target : ℕ}
    (htarget : target ∈ insert 3 (support r.a r.b r.c r.d q))
    (ha : 5 < r.a) (hab : r.a < r.b) (hbc : r.b < r.c) (hcd : r.c < r.d)
    (hdq : r.d < q) (hcap : q ≤ r.cap) (hq : q.Prime)
    (hcheck : majorCheck r target (q/64) = true) :
    closedSupport (support r.a r.b r.c r.d q) = false := by
  have hi : q % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hh := List.all_eq_true.mp hcheck _ hi
  have he : q / 64 * 64 + q % 64 = q := by omega
  simp only [he, not_le_of_gt hdq, not_lt_of_ge hcap, or_self, if_false,
    smallDivisor_false hq, Bool.false_or] at hh
  exact directedCheck_sound htarget ha hab hbc hcd hdq hh

private def major0 : Row := rows 0

private def major7 : Row := rows 7

-- A short interval check for batches of windows. Each window contains 64 candidates.
private def batch0 (b : ℕ) : Bool :=
  (List.range 8).all fun w => majorCheck major0 7 (b*8+w)

private def batch7 (b : ℕ) : Bool :=
  (List.range 8).all fun w => majorCheck major7 5 (b*8+w)

private theorem batch0_0 : batch0 0 = true := by decide +kernel
private theorem batch0_1 : batch0 1 = true := by decide +kernel
private theorem batch0_2 : batch0 2 = true := by decide +kernel
private theorem batch0_3 : batch0 3 = true := by decide +kernel
private theorem batch0_4 : batch0 4 = true := by decide +kernel
private theorem batch0_5 : batch0 5 = true := by decide +kernel
private theorem batch0_6 : batch0 6 = true := by decide +kernel
private theorem batch0_7 : batch0 7 = true := by decide +kernel
private theorem batch0_8 : batch0 8 = true := by decide +kernel
private theorem batch0_9 : batch0 9 = true := by decide +kernel
private theorem batch0_10 : batch0 10 = true := by decide +kernel
private theorem batch0_11 : batch0 11 = true := by decide +kernel
private theorem batch0_12 : batch0 12 = true := by decide +kernel
private theorem batch0_13 : batch0 13 = true := by decide +kernel
private theorem batch0_14 : batch0 14 = true := by decide +kernel
private theorem batch0_15 : batch0 15 = true := by decide +kernel
private theorem batch0_16 : batch0 16 = true := by decide +kernel
private theorem batch0_17 : batch0 17 = true := by decide +kernel
private theorem batch0_18 : batch0 18 = true := by decide +kernel
private theorem batch0_19 : batch0 19 = true := by decide +kernel
private theorem batch0_20 : batch0 20 = true := by decide +kernel
private theorem batch0_21 : batch0 21 = true := by decide +kernel
private theorem batch0_22 : batch0 22 = true := by decide +kernel
private theorem batch0_23 : batch0 23 = true := by decide +kernel
private theorem batch0_24 : batch0 24 = true := by decide +kernel
private theorem batch0_25 : batch0 25 = true := by decide +kernel
private theorem batch0_26 : batch0 26 = true := by decide +kernel
private theorem batch0_27 : batch0 27 = true := by decide +kernel
private theorem batch0_28 : batch0 28 = true := by decide +kernel
private theorem batch0_29 : batch0 29 = true := by decide +kernel
private theorem batch0_30 : batch0 30 = true := by decide +kernel
private theorem batch0_31 : batch0 31 = true := by decide +kernel
private theorem batch0_32 : batch0 32 = true := by decide +kernel
private theorem batch0_33 : batch0 33 = true := by decide +kernel
private theorem batch0_34 : batch0 34 = true := by decide +kernel
private theorem batch0_35 : batch0 35 = true := by decide +kernel
private theorem batch0_36 : batch0 36 = true := by decide +kernel
private theorem batch0_37 : batch0 37 = true := by decide +kernel
private theorem batch0_38 : batch0 38 = true := by decide +kernel
private theorem batch0_39 : batch0 39 = true := by decide +kernel
private theorem batch0_40 : batch0 40 = true := by decide +kernel

private theorem batch0_complete (b : Fin 41) : batch0 b.val = true := by
  fin_cases b
  · exact batch0_0
  · exact batch0_1
  · exact batch0_2
  · exact batch0_3
  · exact batch0_4
  · exact batch0_5
  · exact batch0_6
  · exact batch0_7
  · exact batch0_8
  · exact batch0_9
  · exact batch0_10
  · exact batch0_11
  · exact batch0_12
  · exact batch0_13
  · exact batch0_14
  · exact batch0_15
  · exact batch0_16
  · exact batch0_17
  · exact batch0_18
  · exact batch0_19
  · exact batch0_20
  · exact batch0_21
  · exact batch0_22
  · exact batch0_23
  · exact batch0_24
  · exact batch0_25
  · exact batch0_26
  · exact batch0_27
  · exact batch0_28
  · exact batch0_29
  · exact batch0_30
  · exact batch0_31
  · exact batch0_32
  · exact batch0_33
  · exact batch0_34
  · exact batch0_35
  · exact batch0_36
  · exact batch0_37
  · exact batch0_38
  · exact batch0_39
  · exact batch0_40

private theorem batch7_0 : batch7 0 = true := by decide +kernel
private theorem batch7_1 : batch7 1 = true := by decide +kernel
private theorem batch7_2 : batch7 2 = true := by decide +kernel
private theorem batch7_3 : batch7 3 = true := by decide +kernel

private theorem batch7_complete (b : Fin 4) : batch7 b.val = true := by
  fin_cases b
  · exact batch7_0
  · exact batch7_1
  · exact batch7_2
  · exact batch7_3

private theorem major0_excluded {q : ℕ} (hdq : major0.d < q) (hcap : q ≤ major0.cap)
    (hq : q.Prime) : closedSupport (support major0.a major0.b major0.c major0.d q) = false := by
  apply majorCheck_sound (target := 7) (by simp [major0,rows,support])
    (by decide) (by decide) (by decide) (by decide) hdq hcap hq
  change q ≤ 20736 at hcap
  let b : Fin 41 := ⟨q / 64 / 8, by omega⟩
  have hm : q / 64 % 8 ∈ List.range 8 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (batch0_complete b) _ hm
  exact (show b.val * 8 + q / 64 % 8 = q / 64 by dsimp [b]; omega) ▸ h

private theorem major7_excluded {q : ℕ} (hdq : major7.d < q) (hcap : q ≤ major7.cap)
    (hq : q.Prime) : closedSupport (support major7.a major7.b major7.c major7.d q) = false := by
  apply majorCheck_sound (target := 5) (by simp [major7,rows,support])
    (by decide) (by decide) (by decide) (by decide) hdq hcap hq
  change q ≤ 2039 at hcap
  let b : Fin 4 := ⟨q / 64 / 8, by omega⟩
  have hm : q / 64 % 8 ∈ List.range 8 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (batch7_complete b) _ hm
  exact (show b.val * 8 + q / 64 % 8 = q / 64 by dsimp [b]; omega) ▸ h

theorem bounded_support_excluded_fast (i : Fin 17) {q : ℕ} {r : Row}
    (he : rows i = r) (hqd : r.d < q) (hqc : q ≤ r.cap) (hp : q.Prime) :
    closedSupport (support r.a r.b r.c r.d q) = false := by
  subst r
  fin_cases i
  · exact major0_excluded hqd hqc hp
  case «7» => exact major7_excluded hqd hqc hp
  all_goals apply rowCheck_sound (by decide +kernel) hqd hqc hp

end TenPrimeSupply

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace TenPrimeSupply

private theorem index_le_envelope (n : ℕ) : (σ 1 n : ℚ) / (n : ℚ)
    ≤ ∏ p ∈ n.primeFactors, envelope p := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => norm_num
  | one => norm_num
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton]
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℚ) < p := by positivity
    rw [Nat.cast_pow, envelope, div_le_div_iff₀ (pow_pos hp0 _) (sub_pos.mpr hp')]
    have hgeom : (σ 1 (p^k) : ℚ) * ((p : ℚ) - 1) + 1 = (p : ℚ)^(k+1) := by
      have he : (p : ℚ) - 1 + 1 = (p : ℚ) := by ring
      simpa only [he, sigma_one_apply_prime_pow hp, Nat.cast_sum, Nat.cast_pow] using
        geom_sum_mul_add ((p : ℚ)-1) (k+1)
    rw [pow_succ, mul_comm ((p : ℚ)^k)] at hgeom
    linarith
  | coprime a b ha hb hab iha ihb =>
    rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors,
      isMultiplicative_sigma.map_mul_of_coprime hab, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
    have hpa : 0 ≤ ∏ p ∈ a.primeFactors, envelope p :=
      Finset.prod_nonneg fun p hp => envelope_nonneg (Nat.prime_of_mem_primeFactors hp).two_le
    exact mul_le_mul iha ihb (by positivity) hpa

private theorem factors_sorted {s : Finset ℕ} (hcard : s.card = 6)
    (h5 : 5 ∈ s) (hmin : ∀ p ∈ s, 5 ≤ p) :
    ∃ a b c d e : ℕ, 5 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      s = support a b c d e := by
  let f := s.orderEmbOfFin hcard
  have hmem (i : Fin 6) : f i ∈ s := s.orderEmbOfFin_mem hcard i
  have hf0 : f 0 = 5 := by
    apply le_antisymm ?_ (hmin _ (hmem _))
    have hm : 5 ∈ Set.range f := by simpa [f] using h5
    obtain ⟨i,hi⟩ := hm
    exact (f.monotone (Fin.zero_le i)).trans_eq hi
  have h01 : 5 < f 1 :=
    hf0.symm.trans_lt (f.strictMono (by decide : (0 : Fin 6) < 1))
  have h12 := f.strictMono (by decide : (1 : Fin 6) < 2)
  have h23 := f.strictMono (by decide : (2 : Fin 6) < 3)
  have h34 := f.strictMono (by decide : (3 : Fin 6) < 4)
  have h45 := f.strictMono (by decide : (4 : Fin 6) < 5)
  refine ⟨f 1,f 2,f 3,f 4,f 5,h01,h12,h23,h34,h45,?_⟩
  calc
    s = Finset.image f Finset.univ := (s.image_orderEmbOfFin_univ hcard).symm
    _ = support (f 1) (f 2) (f 3) (f 4) (f 5) := by
      rw [show (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide +kernel]
      simp [support, hf0]

private theorem factorization_ge_two {n p : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (hp : p ∈ n.primeFactors) : 2 ≤ n.factorization p := by
  have hp0 := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k,hk⟩ := square_even_factorization hn hs p
  omega

private theorem power_product_dvd {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ) (e : ℕ → ℕ)
    (hS : s ⊆ n.primeFactors) (he : ∀ p ∈ s, e p ≤ n.factorization p) :
    (∏ p ∈ s, p ^ e p) ∣ n := by
  calc
    (∏ p ∈ s, p ^ e p) ∣ ∏ p ∈ s, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow _ (he p hp)
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset _ _ _ hS
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem sigma_power_eval {p e v : ℕ} (hp : p.Prime)
    (hv : ∑ i ∈ Finset.range (e+1), p^i = v) : σ 1 (p^e) = v :=
  (sigma_one_apply_prime_pow hp).trans hv

private theorem sigma_product_eval {p q a b : ℕ} (hc : Nat.Coprime p q)
    (hp : σ 1 p = a) (hq : σ 1 q = b) : σ 1 (p*q) = a*b :=
  (isMultiplicative_sigma.map_mul_of_coprime hc).trans (congrArg₂ (· * ·) hp hq)

private theorem abundant17 :
    18 * ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(17^2 : ℕ)) < σ 1 ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(17^2 : ℕ)) * 10 := by
  have hσ : σ 1 ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(17^2 : ℕ)) = 31*57*133*183*307 :=
    (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)) (17^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)) (13^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)) (11^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)) (7^2 : ℕ))
      (sigma_power_eval (p := 5) (e := 2) (v := 31) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 7) (e := 2) (v := 57) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 11) (e := 2) (v := 133) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 13) (e := 2) (v := 183) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 17) (e := 2) (v := 307) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [hσ]
  norm_num

private theorem abundant19 :
    18 * ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(19^2 : ℕ)) < σ 1 ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(19^2 : ℕ)) * 10 := by
  have hσ : σ 1 ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(19^2 : ℕ)) = 31*57*133*183*381 :=
    (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)) (19^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)) (13^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)) (11^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)) (7^2 : ℕ))
      (sigma_power_eval (p := 5) (e := 2) (v := 31) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 7) (e := 2) (v := 57) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 11) (e := 2) (v := 133) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 13) (e := 2) (v := 183) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 19) (e := 2) (v := 381) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [hσ]
  norm_num

private theorem abundant23higher :
    18 * ((5^4 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(23^2 : ℕ)) < σ 1 ((5^4 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(23^2 : ℕ)) * 10 := by
  have hσ : σ 1 ((5^4 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(23^2 : ℕ)) = 781*57*133*183*553 :=
    (sigma_product_eval (by decide : Nat.Coprime ((5^4 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)) (23^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^4 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)) (13^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^4 : ℕ)*(7^2 : ℕ)) (11^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^4 : ℕ)) (7^2 : ℕ))
      (sigma_power_eval (p := 5) (e := 4) (v := 781) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 7) (e := 2) (v := 57) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 11) (e := 2) (v := 133) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 13) (e := 2) (v := 183) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 23) (e := 2) (v := 553) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [hσ]
  norm_num

private theorem abundant23with31 :
    18 * ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(23^2 : ℕ)*(31^2 : ℕ)) < σ 1 ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(23^2 : ℕ)*(31^2 : ℕ)) * 10 := by
  have hσ : σ 1 ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(23^2 : ℕ)*(31^2 : ℕ)) = 31*57*133*183*553*993 :=
    (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)*(23^2 : ℕ)) (31^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)*(13^2 : ℕ)) (23^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)*(11^2 : ℕ)) (13^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)*(7^2 : ℕ)) (11^2 : ℕ))
      (sigma_product_eval (by decide : Nat.Coprime ((5^2 : ℕ)) (7^2 : ℕ))
      (sigma_power_eval (p := 5) (e := 2) (v := 31) (by decide) (by norm_num [Finset.sum_range_succ]))
      (sigma_power_eval (p := 7) (e := 2) (v := 57) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 11) (e := 2) (v := 133) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 13) (e := 2) (v := 183) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 23) (e := 2) (v := 553) (by decide) (by norm_num [Finset.sum_range_succ])))
      (sigma_power_eval (p := 31) (e := 2) (v := 993) (by decide) (by norm_num [Finset.sum_range_succ])))
  rw [hσ]
  norm_num

private theorem divisor_excluded {n t : ℕ} (hn : n ≠ 0) (ht : 0 < t)
    (heq : 5 * σ 1 n = 9 * n) (hdiv : t ∣ n) (habund : 18*t < σ 1 t*10) :
    False :=
  (not_lt_of_ge (OpnTen.divisor_abundancy_le ht (Nat.pos_of_ne_zero hn) hdiv (by omega))) habund

private theorem exceptional_excluded {n d e : ℕ} (hn : n ≠ 0) (hs : IsSquare n)
    (heq : 5 * σ 1 n = 9 * n) (hS : n.primeFactors = support 7 11 13 d e)
    (hd : d = 17 ∨ d = 19 ∨ d = 23) : False := by
  have divSquares (s : Finset ℕ) (hsub : s ⊆ n.primeFactors) : (∏ p ∈ s, p^2) ∣ n :=
    power_product_dvd hn s (fun _ => 2) hsub fun p hp => factorization_ge_two hn hs (hsub hp)
  rcases hd with rfl | rfl | rfl
  · have hdiv := divSquares {5,7,11,13,17} (by rw [hS]; simp [support,Finset.insert_subset_iff])
    apply divisor_excluded hn (by decide) heq _ abundant17
    simpa [Finset.prod_insert] using hdiv
  · have hdiv := divSquares {5,7,11,13,19} (by rw [hS]; simp [support,Finset.insert_subset_iff])
    apply divisor_excluded hn (by decide) heq _ abundant19
    simpa [Finset.prod_insert] using hdiv
  · have h5 : 5 ∈ n.primeFactors := by rw [hS]; simp [support]
    have hlower := factorization_ge_two hn hs h5
    have hnotFour : ¬ 4 ≤ n.factorization 5 := by
      intro hfour
      have hsub : ({5,7,11,13,23} : Finset ℕ) ⊆ n.primeFactors := by
        rw [hS]; simp [support,Finset.insert_subset_iff]
      have hdiv := power_product_dvd hn {5,7,11,13,23} (fun p => if p = 5 then 4 else 2) hsub
        (fun p hp => by
          split
          next he => subst p; exact hfour
          next _ => exact factorization_ge_two hn hs (hsub hp))
      apply divisor_excluded hn (by decide) heq _ abundant23higher
      simpa [Finset.prod_insert] using hdiv
    have he2 : n.factorization 5 = 2 := by
      obtain ⟨k,hk⟩ := square_even_factorization hn hs 5
      omega
    have h31sig : 31 ∣ σ 1 n := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
      have hd := Finset.dvd_prod_of_mem
        (fun p : ℕ => ∑ i ∈ Finset.range (n.factorization p+1), p^(i*1)) h5
      simpa [he2,Finset.sum_range_succ] using hd
    have h31 : 31 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨by decide, OpnTen.prime_dvd_of_dvd_sigma (by decide) (by decide) (by omega) h31sig, hn⟩
    have hdiv := divSquares {5,7,11,13,23,31} (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact h31 | rw [hS]; simp [support])
    apply divisor_excluded hn (by decide) heq _ abundant23with31
    simpa [Finset.prod_insert] using hdiv

theorem six_factors_impossible {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n) (hco : Nat.Coprime n 6)
    (h5 : 5 ∣ n) (heq : 5 * σ 1 n = 9 * n) :
    n.primeFactors.card ≠ 6 := by
  intro hcard
  have hp5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h5,hn⟩
  have hmin (p : ℕ) (hp : p ∈ n.primeFactors) : 5 ≤ p := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    by_contra! h
    interval_cases p
    · norm_num at hp'
    · norm_num at hp'
    · have hh := Nat.dvd_gcd hd (by decide : 2 ∣ 6)
      rw [show Nat.gcd n 6 = 1 from hco] at hh
      norm_num at hh
    · have hh := Nat.dvd_gcd hd (by decide : 3 ∣ 6)
      rw [show Nat.gcd n 6 = 1 from hco] at hh
      norm_num at hh
    · norm_num at hp'
  obtain ⟨a,b,c,d,e,h1,h2,h3,h4,h5',hS⟩ := factors_sorted hcard hp5 hmin
  have hp (p : ℕ) (hpm : p ∈ support a b c d e) := Nat.prime_of_mem_primeFactors (hS ▸ hpm)
  have hu := index_le_envelope n
  have heqR : (σ 1 n : ℚ) / (n : ℚ) = 9/5 := by
    have hq : (5 : ℚ) * (σ 1 n : ℚ) = 9 * (n : ℚ) := by exact_mod_cast heq
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    apply (div_eq_iff hnq).mpr
    linarith
  rw [heqR,hS] at hu
  have huProd : (∏ p ∈ support a b c d e, envelope p) =
      prefixEnvelope a b c d * envelope e := by
    have hn0 : (5 : ℕ) ∉ ({a,b,c,d,e} : Finset ℕ) := by simp; omega
    have hn1 : a ∉ ({b,c,d,e} : Finset ℕ) := by simp; omega
    have hn2 : b ∉ ({c,d,e} : Finset ℕ) := by simp; omega
    have hn3 : c ∉ ({d,e} : Finset ℕ) := by simp; omega
    have hn4 : d ∉ ({e} : Finset ℕ) := by simp; omega
    rw [support, Finset.prod_insert hn0, Finset.prod_insert hn1, Finset.prod_insert hn2,
      Finset.prod_insert hn3, Finset.prod_insert hn4, Finset.prod_singleton]
    simp [prefixEnvelope,mul_assoc]
  have hup : 9/5 ≤ prefixEnvelope a b c d * envelope e := hu.trans_eq huProd
  rcases numerical_support_cover (hp a (by simp [support])) (hp b (by simp [support]))
    (hp c (by simp [support])) (hp d (by simp [support])) (hp e (by simp [support]))
    h1 h2 h3 h4 h5' hup with hex | ⟨i, hi⟩
  · obtain ⟨rfl,rfl,rfl,hd⟩ := hex
    exact exceptional_excluded hn hs heq hS hd
  · dsimp only at hi
    obtain ⟨hcoords,hcap⟩ := hi
    simp only [Prod.mk.injEq] at hcoords
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hcoords
    have hclosed := bounded_support_excluded_fast i rfl h5' hcap (hp e (by simp [support]))
    rw [← hS] at hclosed
    have hh := closedSupport_of_friend hn hs h5 heq
    rw [hh] at hclosed
    contradiction

/-- An odd-square candidate in Ward's branch has at least seven distinct primes. -/
theorem seven_factors {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n) (hco : Nat.Coprime n 6)
    (h5 : 5 ∣ n) (heq : 5 * σ 1 n = 9 * n) :
    7 ≤ n.primeFactors.card := by
  have h6 := OpnTen.six_factors (Nat.pos_of_ne_zero hn) hs hco h5 (by omega)
  have hne := six_factors_impossible hn hs hco h5 heq
  omega

/-- A number sharing 10's abundancy, other than 10 itself, has at least seven primes. -/
theorem friends_have_seven_factors {n : ℕ}
    (hf : SolitaryNumber.Friendly n 10) (hn : n ≠ 10) :
    7 ≤ n.primeFactors.card := by
  obtain ⟨_, hs, hc, h5, _⟩ := (OpnTen.ward_reduction n hf).resolve_left hn
  obtain ⟨hnpos, _, heq⟩ := hf
  rw [OpnTen.sigma_ten] at heq
  exact seven_factors hnpos.ne' hs hc h5 (by omega)

/-- The residual condition after Ward can assume seven distinct primes. -/
theorem residual_six_iff_seven :
    (∀ n : ℕ, Odd n → IsSquare n → Nat.Coprime n 6 → 5 ∣ n →
      6 ≤ n.primeFactors.card → SolitaryNumber.Friendly n 10 = False) ↔
    (∀ n : ℕ, Odd n → IsSquare n → Nat.Coprime n 6 → 5 ∣ n →
      7 ≤ n.primeFactors.card → SolitaryNumber.Friendly n 10 = False) := by
  constructor
  · intro h n hodd hs hc h5 h7
    exact h n hodd hs hc h5 (by omega)
  · intro h n hodd hs hc h5 _
    apply propext
    constructor
    · intro hf
      have hn : n ≠ 10 := by
        intro hn
        subst n
        norm_num at hodd
      have h7 := friends_have_seven_factors hf hn
      exact (h n hodd hs hc h5 h7) ▸ hf
    · exact False.elim

end TenPrimeSupply


open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n odd square hsmall heq
  have hn : 0 < n := by obtain ⟨k, hk⟩ := odd; omega
  have h5 : 5 ∣ n := by omega
  have h3 := OpnTen.three_not_dvd hn square h5 heq
  have h2 : ¬ 2 ∣ n := by simpa [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr odd
  have hc : Nat.Coprime n 6 := by
    rw [show (6 : ℕ) = 2*3 by decide, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm,
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm⟩
  have h7 := TenPrimeSupply.seven_factors hn.ne' square hc h5 (by omega)
  omega
