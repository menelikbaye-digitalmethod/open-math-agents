import OMAStatements.S_oeis_a305237
import Mathlib

-- Reduction oeis-a305237.R1 of A305237: Numbers m such that m, m+1 and m+2 all have primitive roots.
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A305237: three consecutive integers with primitive roots

Target: for `m > 241`, if `m`, `m + 1`, `m + 2` all have primitive roots, then the triple is
`(3^i, 3^i+1, 3^i+2)`, `(3^j-2, 3^j-1, 3^j)` or `(2*3^k-1, 2*3^k, 2*3^k+1)` with the stated
numbers prime.

Proved here, with no hypothesis:

* By the classification of cyclic unit groups (`ZMod.isCyclic_units_iff`), `m` is odd, so
  `m = p^a`, `m + 1 = 2 q^b`, `m + 2 = r^c` with odd primes `p, q, r`, and `m = 1 (mod 4)`.
* Exactly one of the three numbers is divisible by 3, which fixes the case.
* Middle case `m + 1 = 2 * 3^b`: settled completely. `2*3^b + 1 = r^c` forces `c = 1` (`LB1`)
  and `2*3^b - 1 = p^a` forces `a = 1` (`LB2`): even exponents die modulo 8 or 3. For an odd
  exponent prime to 3 the cofactor `(r^c-1)/(r-1)` (resp. `(p^a+1)/(p+1)`) is prime to 6 and
  divides `2*3^b`, so it is 1, which is absurd; when 3 divides the exponent, the factorisation
  of `R^3 - 1` (resp. `P^3 + 1`) with `R = 1` (resp. `P = 2`) mod 3 finishes it.
* Case `m = 3^a`: `a` is even (`m = 1 mod 4`), and the even exponents in `3^a + 1 = 2 q^b`,
  `3^a + 2 = r^c` are impossible modulo 3.
* Case `m + 2 = 3^c`: `c >= 6` since `m > 241`; an even exponent in `3^c - 2 = p^a` is the
  equation `x^2 + 2 = 3^c` (H4).

Left as hypotheses: the exponential Diophantine equations behind the remaining cases. According
to a desk note on this problem, H1-H3 follow from the determination of all perfect powers that
are sums of two `{2,3}`-units by Bennett and Billerey (Sums of two S-units via Frey-Hellegouarch
curves, Math. Comp. 86 (2017), arXiv:1603.07922, Theorem 7.1; modular method); that deduction is
not checked here. Only H4 has a known elementary proof. A direct search finds no solution of
H1-H3 with exponent of 3 below 400.

* `H1` (Pillai type): no power of 3 differs by 2 from `p^e` with `p` prime and `e` odd, `e >= 3`.
* `H2`: `9^k + 1 = 2 q^e` has no solution with `q` prime and `e` odd, `e >= 3`
  (the equation `x^2 + 1 = 2 y^e` with `x` a power of 3).
* `H3`: `3^j = 2 q^e + 1` has no solution with `j >= 6`, `q` prime, `e >= 2` (for `e = 2` this is
  Ljunggren's theorem: `(3^j - 1)/2` is a square only for `j = 1, 2, 5`).
* `H4` (classical): `x^2 + 2 = 3^j` only for `j = 1, 3`. It has an elementary proof by descent
  in `Z[sqrt(-2)]` and a 2-adic argument on `Im (1 + sqrt(-2))^j`.
-/

namespace OMA.R_oeis_a305237_R1

open OMA.S_oeis_a305237

/-- Pillai type: a power of 3 never differs by 2 from `p^e` with `p` prime and `e >= 3` odd. -/
def H1 : Prop :=
  ∀ x p e : ℕ, p.Prime → Odd e → 3 ≤ e → 3 ^ x + 2 ≠ p ^ e ∧ 3 ^ x ≠ p ^ e + 2

/-- `x^2 + 1 = 2 y^e` with `x = 3^k`, `y` prime, `e >= 3` odd, has no solution. -/
def H2 : Prop :=
  ∀ k q e : ℕ, q.Prime → Odd e → 3 ≤ e → 9 ^ k + 1 ≠ 2 * q ^ e

/-- For `j >= 6`, `(3^j - 1)/2` is not a prime power `q^e` with `e >= 2`. -/
def H3 : Prop :=
  ∀ j q e : ℕ, 6 ≤ j → q.Prime → 2 ≤ e → 3 ^ j ≠ 2 * q ^ e + 1

/-- `x^2 + 2 = 3^j` has only the solutions `j = 1` (`x = 1`) and `j = 3` (`x = 5`). -/
def H4 : Prop :=
  ∀ x j : ℕ, x ^ 2 + 2 = 3 ^ j → j ≤ 3

-- Elementary lemmas used by the reduction.

theorem form_of_hasPrimitiveRoot {n : ℕ} (hn : 4 < n) (h : HasPrimitiveRoot n) :
    ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ a ∧ (n = p ^ a ∨ n = 2 * p ^ a) := by
  unfold HasPrimitiveRoot at h
  rw [ZMod.isCyclic_units_iff] at h
  rcases h with h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · exact h

theorem sq_mod_three (y : ℕ) : y ^ 2 % 3 = 0 ∨ y ^ 2 % 3 = 1 := by
  have h := Nat.mod_lt y (by norm_num : 3 > 0)
  rw [Nat.pow_mod]
  interval_cases (y % 3) <;> simp

theorem odd_sq_mod_eight {y : ℕ} (hy : Odd y) : y ^ 2 % 8 = 1 := by
  obtain ⟨t, rfl⟩ := hy
  have h := Nat.mod_lt t (by norm_num : 4 > 0)
  have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
  rw [this]
  have h2 : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
  obtain ⟨s, hs⟩ := h2
  rw [hs]; omega

theorem nine_pow_mod_three {k : ℕ} (hk : 1 ≤ k) : 9 ^ k % 3 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]; simp [Nat.mul_mod]

theorem nine_pow_mod_four (k : ℕ) : 9 ^ k % 4 = 1 := by
  rw [Nat.pow_mod]; norm_num

theorem nine_pow_mod_eight (k : ℕ) : 9 ^ k % 8 = 1 := by
  rw [Nat.pow_mod]; norm_num

theorem three_pow_mod_four (a : ℕ) : 3 ^ a % 4 = 1 ∨ 3 ^ a % 4 = 3 := by
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · left; rw [pow_mul]; exact nine_pow_mod_four k
  · right; rw [pow_succ, pow_mul, show (3:ℕ) ^ 2 = 9 by norm_num, Nat.mul_mod, nine_pow_mod_four k]

theorem three_pow_mod_four_even {a : ℕ} (h : 3 ^ a % 4 = 1) : ∃ k, a = 2 * k := by
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · exact ⟨k, rfl⟩
  · rw [pow_succ, pow_mul, show (3:ℕ) ^ 2 = 9 by norm_num, Nat.mul_mod, nine_pow_mod_four k] at h
    norm_num at h

theorem three_pow_mod_eight (b : ℕ) : 3 ^ b % 8 = 1 ∨ 3 ^ b % 8 = 3 := by
  rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
  · left; rw [pow_mul]; exact nine_pow_mod_eight k
  · right; rw [pow_succ, pow_mul, show (3:ℕ) ^ 2 = 9 by norm_num, Nat.mul_mod, nine_pow_mod_eight k]

theorem prime_eq_three_of_dvd_pow {p a : ℕ} (hp : p.Prime) (h : 3 ∣ p ^ a) : p = 3 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h)).symm

theorem eq_one_of_dvd_two_three_pow {Q b : ℕ} (hQ : Q ∣ 2 * 3 ^ b) (h2 : Q % 2 = 1)
    (h3 : Q % 3 ≠ 0) : Q = 1 := by
  have c2 : Nat.Coprime Q 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h2)
  have c3 : Nat.Coprime Q 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)).symm
  exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right c2 (Nat.Coprime.pow_right b c3)) hQ

theorem geom_aux (r : ℕ) (hr : 1 ≤ r) : ∀ c : ℕ, 1 ≤ c → ∃ Q : ℕ, r ^ c = (r - 1) * Q + 1 ∧
    (r % 3 = 1 → Q % 3 = c % 3) ∧ 1 ≤ Q ∧ (2 ≤ c → r + 1 ≤ Q) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => exact ⟨1, by simp; omega, fun _ => rfl, le_rfl, fun h => absurd h (by norm_num)⟩
  | succ c hc ih =>
    obtain ⟨Q, hQ, hQ3, hQ1, hQb⟩ := ih
    refine ⟨r * Q + 1, ?_, ?_, by omega, ?_⟩
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hQ ⊢
      rw [pow_succ, hQ]; ring
    · intro h1
      have := hQ3 h1
      rw [Nat.add_mod, Nat.mul_mod, h1, this]; omega
    · intro _
      nlinarith

theorem LB1 {r b c : ℕ} (hr : r.Prime) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : r ^ c = 2 * 3 ^ b + 1) : c = 1 := by
  by_contra hne
  have hc2 : 2 ≤ c := by omega
  have h3b : 3 ^ b % 3 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [pow_succ]; simp
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ c := dvd_pow_self 2 (by omega)
    omega
  have hr3 : r ≠ 3 := by
    rintro rfl
    have : 3 ∣ 3 ^ c := dvd_pow_self 3 (by omega)
    omega
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  rcases Nat.even_or_odd' c with ⟨t, rfl | rfl⟩
  · -- even exponent: an odd square is 1 mod 8
    have hy : Odd (r ^ t) := hrodd.pow
    have h8 := odd_sq_mod_eight hy
    rw [← pow_mul, mul_comm t 2, h] at h8
    rcases three_pow_mod_eight b with h' | h' <;> omega
  · -- odd exponent
    have hr13 : r % 3 = 1 := by
      have hlt := Nat.mod_lt r (by norm_num : 3 > 0)
      have hr0 : r % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
        exact hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp this).symm
      have hmod : r ^ (2 * t + 1) % 3 = 1 := by rw [h]; omega
      interval_cases hrr : r % 3
      · exact absurd rfl hr0
      · rfl
      · exfalso
        rw [Nat.pow_mod, hrr, pow_succ, pow_mul] at hmod
        norm_num [Nat.mul_mod, Nat.pow_mod] at hmod
    by_cases h3c : 3 ∣ 2 * t + 1
    · obtain ⟨d, hd⟩ := h3c
      have hd1 : 1 ≤ d := by omega
      set R := r ^ d with hR
      have hR3 : R % 3 = 1 := by rw [hR, Nat.pow_mod, hr13]; simp
      have hR2 : 2 ≤ R := by
        have := Nat.one_lt_pow (by omega : d ≠ 0) hr.one_lt
        omega
      obtain ⟨s, hs⟩ : ∃ s, R = 3 * s + 1 := ⟨R / 3, by omega⟩
      have hcube : R ^ 3 = 2 * 3 ^ b + 1 := by rw [hR, ← pow_mul, mul_comm, ← hd, h]
      rw [hs] at hcube
      have key : 9 * s * (3 * s ^ 2 + 3 * s + 1) = 2 * 3 ^ b := by nlinarith
      have hdvd : 3 * s ^ 2 + 3 * s + 1 ∣ 2 * 3 ^ b := ⟨9 * s, by rw [← key]; ring⟩
      have h1 := eq_one_of_dvd_two_three_pow hdvd (by
          have : (3 * s ^ 2 + 3 * s + 1) % 2 = 1 := by
            have : 2 ∣ s ^ 2 + s := by
              have := Nat.even_mul_succ_self s
              rw [show s ^ 2 + s = s * (s + 1) by ring]; exact this.two_dvd
            omega
          exact this) (by omega)
      have : s = 0 := by nlinarith
      omega
    · obtain ⟨Q, hQ, hQ3, -, hQb⟩ := geom_aux r hr.one_lt.le (2 * t + 1) (by omega)
      have hQ3' := hQ3 hr13
      have hQb' := hQb hc2
      have key : (r - 1) * Q = 2 * 3 ^ b := by omega
      have hdvd : Q ∣ 2 * 3 ^ b := ⟨r - 1, by rw [← key]; ring⟩
      have hQodd : Q % 2 = 1 := by
        by_contra hev
        have hQe : 2 ∣ Q := by omega
        have hre : 2 ∣ r - 1 := by
          obtain ⟨u, hu⟩ := hrodd; omega
        have h4 : 4 ∣ 2 * 3 ^ b := by
          rw [← key]; exact Nat.mul_dvd_mul hre hQe
        have : 3 ^ b % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
        omega
      have := eq_one_of_dvd_two_three_pow hdvd hQodd (by omega)
      have : 2 ≤ r := hr.two_le
      omega

theorem alt_aux (p : ℕ) (hp : 2 ≤ p) : ∀ t : ℕ, ∃ T : ℕ, p ^ (2 * t + 1) + 1 = (p + 1) * T ∧
    (p % 3 = 2 → T % 3 = (2 * t + 1) % 3) ∧ 1 ≤ T ∧ (1 ≤ t → 2 ≤ T) := by
  intro t
  induction t with
  | zero => exact ⟨1, by simp, fun _ => by simp, le_rfl, fun h => absurd h (by norm_num)⟩
  | succ t ih =>
    obtain ⟨T, hT, hT3, hT1, -⟩ := ih
    have hX : p ^ 2 ≤ p ^ 2 * T := Nat.le_mul_of_pos_right _ hT1
    have hX2 : 2 * p ≤ p ^ 2 := by nlinarith
    have hle : p ≤ p ^ 2 * T + 1 := by omega
    refine ⟨p ^ 2 * T + 1 - p, ?_, ?_, by omega, fun _ => by omega⟩
    · have hT' : ((p : ℤ)) ^ (2 * t + 1) + 1 = (p + 1) * T := by exact_mod_cast hT
      zify [hle]
      linear_combination ((p : ℤ) ^ 2) * hT'
    · intro h2
      have hsum : p ^ 2 * T + 1 - p + p = p ^ 2 * T + 1 := by omega
      have hm : (p ^ 2 * T) % 3 = T % 3 := by
        rw [Nat.mul_mod, Nat.pow_mod, h2]; norm_num
      have := hT3 h2
      omega

theorem LB2 {p a b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (ha : 1 ≤ a)
    (h : p ^ a + 1 = 2 * 3 ^ b) : a = 1 := by
  by_contra hne
  have ha2 : 2 ≤ a := by omega
  have h3b : 3 ^ b % 3 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [pow_succ]; simp
  have hpa3 : p ^ a % 3 = 2 := by omega
  have hb2 : 3 ^ b % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
    omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  rcases Nat.even_or_odd' a with ⟨t, rfl | rfl⟩
  · have := sq_mod_three (p ^ t)
    rw [← pow_mul, mul_comm t 2] at this
    omega
  · have hp32 : p % 3 = 2 := by
      have hlt := Nat.mod_lt p (by norm_num : 3 > 0)
      have hp0 : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this).symm
      interval_cases hpp : p % 3
      · exact absurd rfl hp0
      · exfalso
        rw [Nat.pow_mod, hpp] at hpa3
        simp at hpa3
      · rfl
    by_cases h3a : 3 ∣ 2 * t + 1
    · obtain ⟨d, hd⟩ := h3a
      have hdodd : d % 2 = 1 := by omega
      set P := p ^ d with hP
      have hP3 : P % 3 = 2 := by
        rw [hP, Nat.pow_mod, hp32]
        obtain ⟨e, he⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
        rw [he, pow_succ, pow_mul]; norm_num [Nat.mul_mod, Nat.pow_mod]
      have hPodd : P % 2 = 1 := Nat.odd_iff.mp hpodd.pow
      obtain ⟨s, hs⟩ : ∃ s, P = 3 * s + 2 := ⟨P / 3, by omega⟩
      have hcube : P ^ 3 + 1 = 2 * 3 ^ b := by rw [hP, ← pow_mul, mul_comm, ← hd, h]
      rw [hs] at hcube
      have key : 9 * (s + 1) * (3 * s ^ 2 + 3 * s + 1) = 2 * 3 ^ b := by nlinarith
      have hdvd : 3 * s ^ 2 + 3 * s + 1 ∣ 2 * 3 ^ b := ⟨9 * (s + 1), by rw [← key]; ring⟩
      have h1 := eq_one_of_dvd_two_three_pow hdvd (by
          have : 2 ∣ s ^ 2 + s := by
            have := Nat.even_mul_succ_self s
            rw [show s ^ 2 + s = s * (s + 1) by ring]; exact this.two_dvd
          omega) (by omega)
      have : s = 0 := by nlinarith
      omega
    · have ht : 1 ≤ t := by omega
      obtain ⟨T, hT, hT3, -, hT2⟩ := alt_aux p hp.two_le t
      have hT3' := hT3 hp32
      have hT2' := hT2 ht
      have key : (p + 1) * T = 2 * 3 ^ b := by rw [← hT, h]
      have hdvd : T ∣ 2 * 3 ^ b := ⟨p + 1, by rw [← key]; ring⟩
      have hTodd : T % 2 = 1 := by
        by_contra hev
        have hTe : 2 ∣ T := by omega
        have hpe : 2 ∣ p + 1 := by obtain ⟨u, hu⟩ := hpodd; omega
        have h4 : 4 ∣ 2 * 3 ^ b := by
          rw [← key]; exact Nat.mul_dvd_mul hpe hTe
        omega
      have := eq_one_of_dvd_two_three_pow hdvd hTodd (by omega)
      omega


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a305237.main := by
  intro hH1 hH2 hH3 hH4 m hm hm0 hm1 hm2
  obtain ⟨p, a, hp, hpo, ha, hma⟩ := form_of_hasPrimitiveRoot (by omega) hm0
  obtain ⟨q, b, hq, hqo, hb, hmb⟩ := form_of_hasPrimitiveRoot (by omega) hm1
  obtain ⟨r, c, hr, hro, hc, hmc⟩ := form_of_hasPrimitiveRoot (by omega) hm2
  obtain ⟨u, hu⟩ := hpo.pow (n := a)
  obtain ⟨v, hv⟩ := hqo.pow (n := b)
  obtain ⟨w, hw⟩ := hro.pow (n := c)
  have hA : m = p ^ a := by rcases hma with h | h <;> rcases hmc with h' | h' <;> omega
  have hB : m + 1 = 2 * q ^ b := by rcases hmb with h | h <;> omega
  have hC : m + 2 = r ^ c := by rcases hmc with h | h <;> omega
  have h4m : m % 4 = 1 := by omega
  have h3 : m % 3 = 0 ∨ m % 3 = 2 ∨ m % 3 = 1 := by omega
  rcases h3 with h3 | h3 | h3
  · -- `m = 3^a`
    have hp3 : p = 3 := prime_eq_three_of_dvd_pow hp (by rw [← hA]; omega)
    subst hp3
    obtain ⟨k, rfl⟩ := three_pow_mod_four_even (by rw [← hA]; exact h4m)
    have h9 : (3 : ℕ) ^ (2 * k) = 9 ^ k := by rw [pow_mul]; norm_num
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hA; omega
      · exact h0
    have h9k := nine_pow_mod_three hk
    have hb1 : b = 1 := by
      by_contra hne
      rcases Nat.even_or_odd' b with ⟨t, rfl | rfl⟩
      · have hs := sq_mod_three (q ^ t)
        rw [← pow_mul, mul_comm t 2] at hs
        have : 9 ^ k + 1 = 2 * q ^ (2 * t) := by rw [← h9, ← hA, hB]
        omega
      · exact hH2 k q (2 * t + 1) hq (odd_two_mul_add_one t) (by omega)
          (by rw [← h9, ← hA, hB])
    have hc1 : c = 1 := by
      by_contra hne
      rcases Nat.even_or_odd' c with ⟨t, rfl | rfl⟩
      · have hs := sq_mod_three (r ^ t)
        rw [← pow_mul, mul_comm t 2] at hs
        have : 9 ^ k + 2 = r ^ (2 * t) := by rw [← h9, ← hA, hC]
        omega
      · exact (hH1 (2 * k) r (2 * t + 1) hr (odd_two_mul_add_one t) (by omega)).1
          (by rw [← hA, hC])
    subst hb1; subst hc1
    rw [pow_one] at hB hC
    left
    refine ⟨2 * k, hA, ?_, ?_⟩
    · have : (3 ^ (2 * k) + 1) / 2 = q := by rw [← hA]; omega
      rw [this]; exact hq
    · have : 3 ^ (2 * k) + 2 = r := by rw [← hA]; omega
      rw [this]; exact hr
  · -- `m + 1 = 2 * 3^b`
    have hq3 : q = 3 := by
      have h3d : 3 ∣ 2 * q ^ b := by rw [← hB]; omega
      have : 3 ∣ q ^ b := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h3d)
      exact prime_eq_three_of_dvd_pow hq this
    subst hq3
    have ha1 : a = 1 := LB2 hp hb ha (by rw [← hA, hB])
    have hc1 : c = 1 := LB1 hr hb hc (by rw [← hC]; omega)
    subst ha1; subst hc1
    rw [pow_one] at hA hC
    right; right
    refine ⟨b, by omega, ?_, ?_⟩
    · have : 2 * 3 ^ b - 1 = p := by omega
      rw [this]; exact hp
    · have : 2 * 3 ^ b + 1 = r := by omega
      rw [this]; exact hr
  · -- `m + 2 = 3^c`
    have hr3 : r = 3 := prime_eq_three_of_dvd_pow hr (by rw [← hC]; omega)
    subst hr3
    have hc6 : 6 ≤ c := by
      by_contra hlt
      have : (3 : ℕ) ^ c ≤ 3 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have ha1 : a = 1 := by
      by_contra hne
      rcases Nat.even_or_odd' a with ⟨t, rfl | rfl⟩
      · have := hH4 (p ^ t) c (by rw [← pow_mul, mul_comm t 2, ← hA, hC])
        omega
      · exact (hH1 c p (2 * t + 1) hp (odd_two_mul_add_one t) (by omega)).2
          (by rw [← hA, hC])
    have hb1 : b = 1 := by
      by_contra hne
      exact hH3 c q b hc6 hq (by omega) (by rw [← hC]; omega)
    subst ha1; subst hb1
    rw [pow_one] at hA hB
    right; left
    refine ⟨c, by omega, ?_, ?_⟩
    · have : 3 ^ c - 2 = p := by omega
      rw [this]; exact hp
    · have : (3 ^ c - 1) / 2 = q := by omega
      rw [this]; exact hq

end OMA.R_oeis_a305237_R1
