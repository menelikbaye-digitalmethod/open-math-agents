import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Elimination of small odd prime factors of padicValNat 2 n / 4 in the repeated-17 (43, 61) core

Orthogonal reduction `R2` of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H4.R1.H1`
(the repeated-`17` family with `64 ∣ n.factorization 17`, `padicValNat 2 n % 8 = 4`, `¬ 5 ∣ n`,
and `{3, 7, 11, 13, 31, 43, 61}` dividing `n`), decomposing by the least prime factor of the odd
quotient `padicValNat 2 n / 4`.

We prove unconditionally:
1. `twenty_le_padicValNat_two`: since `{3, 7, 11, 13, 31}` are simple odd prime divisors of `n`,
   `2 ^ 13` divides `∏ q ∈ {3, 7, 11, 13, 31}, (q + 1)`, forcing `12 <= padicValNat 2 n` and hence
   `20 <= padicValNat 2 n` (from `padicValNat 2 n % 8 = 4`), so `5 <= padicValNat 2 n / 4`.
2. `not_dvd_quarter_primes`: none of the `14` odd primes
   `{3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 59, 61, 67, 71}` can divide `padicValNat 2 n / 4`,
   via forced prime divisors of `2 ^ (4 * p) + 1` colliding with `¬ 5 ∣ n` or with the unique
   simple shift-parents `11` (of `3`), `13` (of `7`), and `43` (of `11`).
3. Consequently `p = (padicValNat 2 n / 4).minFac` is an odd prime `>= 23`, splitting into three
   disjoint arithmetic branches:
   - `H1`: `(padicValNat 2 n / 4).minFac = 23` (forcing `padicValNat 2 n % 184 = 92`),
   - `H2`: `37 <= (padicValNat 2 n / 4).minFac` with `(padicValNat 2 n / 4).minFac % 4 = 1`,
   - `H3`: `43 <= (padicValNat 2 n / 4).minFac` with `(padicValNat 2 n / 4).minFac % 4 = 3`.

Credit: @dguera
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow kernel_balance_one)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 184 = 92 →
    (padicValNat 2 n / 4).minFac = 23 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n ∧ 61 ∣ n →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 17 = d * w →
      Nat.Coprime w (1 + 17 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ (b * (1 + 17 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q * q ∣ b * (1 + 17 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    20 ≤ padicValNat 2 n →
    37 ≤ (padicValNat 2 n / 4).minFac →
    (padicValNat 2 n / 4).minFac % 4 = 1 →
    (padicValNat 2 n / 4).minFac ≠ 41 →
    (padicValNat 2 n / 4).minFac ≠ 61 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n ∧ 61 ∣ n →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 17 = d * w →
      Nat.Coprime w (1 + 17 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ (b * (1 + 17 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q * q ∣ b * (1 + 17 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    20 ≤ padicValNat 2 n →
    43 ≤ (padicValNat 2 n / 4).minFac →
    (padicValNat 2 n / 4).minFac % 4 = 3 →
    (padicValNat 2 n / 4).minFac ≠ 59 →
    (padicValNat 2 n / 4).minFac ≠ 67 →
    (padicValNat 2 n / 4).minFac ≠ 71 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n ∧ 61 ∣ n →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 17 = d * w →
      Nat.Coprime w (1 + 17 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ (b * (1 + 17 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q * q ∣ b * (1 + 17 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

theorem natCast_ne_one_zmod {P R : ℕ} (hR1 : 1 < R) (hRP : R < P) :
    ((R : ℕ) : ZMod P) ≠ 1 := by
  intro h
  have h1 : R % P = 1 % P := (ZMod.natCast_eq_natCast_iff' R 1 P).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hRP, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem prime_15790321 : Nat.Prime 15790321 := by
  refine lucas_primality 15790321 (19 : ZMod 15790321) ?_ (fun q hq hd => ?_)
  · rw [show 15790321 - 1 = 15790320 from by norm_num]; reduce_mod_char
  · have e : 15790321 - 1 = [2 ^ 4, 3 ^ 2, 5 ^ 1, 7 ^ 1, 13 ^ 1, 241 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (15790321 - 1) / 2 = 7895160 from by norm_num]
      have h2 : (19 : ZMod 15790321) ^ 7895160 = ((15790320 : ℕ) : ZMod 15790321) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (15790321 - 1) / 3 = 5263440 from by norm_num]
      have h2 : (19 : ZMod 15790321) ^ 5263440 = ((14592969 : ℕ) : ZMod 15790321) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (15790321 - 1) / 5 = 3158064 from by norm_num]
      have h2 : (19 : ZMod 15790321) ^ 3158064 = ((3519670 : ℕ) : ZMod 15790321) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (15790321 - 1) / 7 = 2255760 from by norm_num]
      have h2 : (19 : ZMod 15790321) ^ 2255760 = ((15790305 : ℕ) : ZMod 15790321) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (15790321 - 1) / 13 = 1214640 from by norm_num]
      have h2 : (19 : ZMod 15790321) ^ 1214640 = ((10370675 : ℕ) : ZMod 15790321) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (15790321 - 1) / 241 = 65520 from by norm_num]
      have h2 : (19 : ZMod 15790321) ^ 65520 = ((2608812 : ℕ) : ZMod 15790321) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem dvd_two_pow_add_one_of_eq {q d a : ℕ} (hq : 1 ≤ q)
    (h : (2 : ZMod q) ^ d = ((q - 1 : ℕ) : ZMod q))
    (ha : a % (2 * d) = d) : q ∣ 2 ^ a + 1 := by
  have hdvd : q ∣ 1 + 2 ^ d := by
    rw [add_comm, ← ZMod.natCast_eq_zero_iff]
    push_cast; rw [h]
    have eq1 : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
    rw [eq1, Nat.sub_add_cancel hq, ZMod.natCast_self]
  rw [add_comm]
  exact hdvd.trans (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := d) ha)

theorem twenty_le_padicValNat_two {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hE : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ q ∈ P, q)
    (ha : a % 8 = 4)
    (hsub : ({3, 7, 11, 13, 31, 43} : Finset ℕ) ⊆ P) :
    20 ≤ a := by
  have hdvd_sub : (∏ q ∈ ({3, 7, 11, 13, 31, 43} : Finset ℕ), (q + 1)) ∣ ∏ q ∈ P, (q + 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hval : ∏ q ∈ ({3, 7, 11, 13, 31, 43} : Finset ℕ), (q + 1) = 7569408 := by decide
  have h15 : 2 ^ 15 ∣ ∏ q ∈ P, (q + 1) :=
    (by decide : 2 ^ 15 ∣ 7569408).trans (hval ▸ hdvd_sub)
  have h15R : 2 ^ 15 ∣ 2 ^ (a + 1) * (17 ^ e * ∏ q ∈ P, q) := by
    rw [← mul_assoc, ← hE]
    exact dvd_mul_of_dvd_right h15 _
  have hcop17 : Nat.Coprime (2 ^ 15) (17 ^ e) :=
    ((by decide : Nat.Coprime 2 17).pow_left 15).pow_right e
  have hcopP : Nat.Coprime (2 ^ 15) (∏ q ∈ P, q) :=
    Nat.coprime_prod_right_iff.mpr fun q hq =>
      ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
        (hP q hq).2 (((hP q hq).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd)).pow_left 15)
  have hdvd_pow : 2 ^ 15 ∣ 2 ^ (a + 1) :=
    (hcop17.mul_right hcopP).dvd_of_dvd_mul_right h15R
  have hle : 15 ≤ a + 1 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd_pow
  omega

theorem odd_quarter_mod_of_dvd {a p : ℕ} (hp_pos : 0 < p) (ha : a % 8 = 4) (hp : p ∣ a / 4) :
    a % (2 * (4 * p)) = 4 * p := by
  obtain ⟨k, hk⟩ := hp
  have ha4_odd : (a / 4) % 2 = 1 := by omega
  have ha_eq : a = 4 * (a / 4) := by omega
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exfalso
    have hmul : a / 4 = 2 * (p * m) := by rw [hk]; ring
    omega
  · have heq : a = 4 * p + (2 * (4 * p)) * m := by rw [ha_eq, hk]; ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem not_dvd_quarter_primes {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hE : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ q ∈ P, q)
    (ha : a % 8 = 4) (hno5 : 5 ∉ P)
    (h11 : 11 ∈ P) (h13 : 13 ∈ P) (h43 : 43 ∈ P) :
    ¬ 3 ∣ a / 4 ∧ ¬ 5 ∣ a / 4 ∧ ¬ 7 ∣ a / 4 ∧ ¬ 11 ∣ a / 4 ∧
    ¬ 13 ∣ a / 4 ∧ ¬ 17 ∣ a / 4 ∧ ¬ 19 ∣ a / 4 ∧
    ¬ 29 ∣ a / 4 ∧ ¬ 31 ∣ a / 4 ∧ ¬ 41 ∣ a / 4 ∧
    ¬ 59 ∣ a / 4 ∧ ¬ 61 ∣ a / 4 ∧ ¬ 67 ∣ a / 4 ∧ ¬ 71 ∣ a / 4 := by
  obtain ⟨hStep, hRoot2, hUnique, _, _, _, _, _⟩ :=
    facts (m := a) (K := 17 ^ e) (K' := 1 + 17 ^ e) hP
      (prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 17)) hE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 241) (d := 12) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 241 (by norm_num) (by decide) (by simp) hd
    exact (by norm_num : (241 : ℕ) ≠ 43)
      (hUnique 11 (by norm_num) (by decide) (by simp) 241 hq 43 h43 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 61681) (d := 20) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 61681 (by norm_num) (by decide) (by simp) hd
    have h30841 := hStep 30841 (by norm_num) (by decide) (by simp) 61681 hq (by norm_num)
    exact (by norm_num : (30841 : ℕ) ≠ 13)
      (hUnique 7 (by norm_num) (by decide) (by simp) 30841 h30841 13 h13 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 15790321) (d := 28) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 15790321 prime_15790321 (by norm_num) (by simp) hd
    have h1361 := hStep 1361 (by norm_num) (by decide) (by simp) 15790321 hq (by norm_num)
    exact (by norm_num : (1361 : ℕ) ≠ 11)
      (hUnique 3 (by norm_num) (by decide) (by simp) 1361 h1361 11 h11 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 353) (d := 44) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 353 (by norm_num) (by decide) (by simp) hd
    exact (by norm_num : (353 : ℕ) ≠ 11)
      (hUnique 3 (by norm_num) (by decide) (by simp) 353 hq 11 h11 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 858001) (d := 52) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 858001 (by norm_num) (by norm_num) (by simp) hd
    have h19 := hStep 19 (by norm_num) (by decide) (by simp) 858001 hq (by norm_num)
    exact hno5 (hStep 5 (by norm_num) (by decide) (by simp) 19 h19 (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 354689) (d := 68) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 354689 (by norm_num) (by norm_num) (by simp) hd
    exact hno5 (hStep 5 (by norm_num) (by decide) (by simp) 354689 hq (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 1217) (d := 76) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 1217 (by norm_num) (by decide) (by simp) hd
    exact (by norm_num : (1217 : ℕ) ≠ 11)
      (hUnique 3 (by norm_num) (by decide) (by simp) 1217 hq 11 h11 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 59393) (d := 116) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 59393 (by norm_num) (by norm_num) (by simp) hd
    exact (by norm_num : (59393 : ℕ) ≠ 11)
      (hUnique 3 (by norm_num) (by decide) (by simp) 59393 hq 11 h11 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 290657) (d := 124) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 290657 (by norm_num) (by norm_num) (by simp) hd
    exact (by norm_num : (290657 : ℕ) ≠ 11)
      (hUnique 3 (by norm_num) (by decide) (by simp) 290657 hq 11 h11 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 13121) (d := 164) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 13121 (by norm_num) (by norm_num) (by simp) hd
    exact (by norm_num : (13121 : ℕ) ≠ 11)
      (hUnique 3 (by norm_num) (by decide) (by simp) 13121 hq 11 h11 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 1889) (d := 236) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 1889 (by norm_num) (by decide) (by simp) hd
    exact hno5 (hStep 5 (by norm_num) (by decide) (by simp) 1889 hq (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 977) (d := 244) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 977 (by norm_num) (by decide) (by simp) hd
    exact (by norm_num : (977 : ℕ) ≠ 11)
      (hUnique 3 (by norm_num) (by decide) (by simp) 977 hq 11 h11 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 75041) (d := 268) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 75041 (by norm_num) (by norm_num) (by simp) hd
    exact (by norm_num : (75041 : ℕ) ≠ 11)
      (hUnique 3 (by norm_num) (by decide) (by simp) 75041 hq 11 h11 (by norm_num) (by norm_num))
  · intro hdvd
    have hmod := odd_quarter_mod_of_dvd (by decide) ha hdvd
    have hd := dvd_two_pow_add_one_of_eq (q := 2273) (d := 284) (by norm_num)
      (by push_cast; reduce_mod_char) hmod
    have hq := hRoot2 2273 (by norm_num) (by decide) (by simp) hd
    exact (by norm_num : (2273 : ℕ) ≠ 11)
      (hUnique 3 (by norm_num) (by decide) (by simp) 2273 hq 11 h11 (by norm_num) (by norm_num))

theorem classify_quarter_minFac {a : ℕ} (ha : a % 8 = 4) (ha20 : 20 ≤ a)
    (h3 : ¬ 3 ∣ a / 4) (h5 : ¬ 5 ∣ a / 4) (h7 : ¬ 7 ∣ a / 4) (h11 : ¬ 11 ∣ a / 4)
    (h13 : ¬ 13 ∣ a / 4) (h17 : ¬ 17 ∣ a / 4) (h19 : ¬ 19 ∣ a / 4)
    (h29 : ¬ 29 ∣ a / 4) (h31 : ¬ 31 ∣ a / 4) (h41 : ¬ 41 ∣ a / 4)
    (h59 : ¬ 59 ∣ a / 4) (h61 : ¬ 61 ∣ a / 4) (h67 : ¬ 67 ∣ a / 4) (h71 : ¬ 71 ∣ a / 4) :
    ((a / 4).minFac = 23 ∧ a % 184 = 92) ∨
    (37 ≤ (a / 4).minFac ∧ (a / 4).minFac % 4 = 1 ∧ (a / 4).minFac ≠ 41 ∧ (a / 4).minFac ≠ 61) ∨
    (43 ≤ (a / 4).minFac ∧ (a / 4).minFac % 4 = 3 ∧ (a / 4).minFac ≠ 59 ∧
      (a / 4).minFac ≠ 67 ∧ (a / 4).minFac ≠ 71) := by
  set p := (a / 4).minFac
  have hne1 : a / 4 ≠ 1 := by omega
  have hpp : p.Prime := Nat.minFac_prime hne1
  have hpdvd : p ∣ a / 4 := Nat.minFac_dvd (a / 4)
  have hnot2 : p ≠ 2 := fun h2 => by
    have hd2 : 2 ∣ a / 4 := h2 ▸ hpdvd
    obtain ⟨k, hk⟩ := hd2
    omega
  have hp_odd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hnot2
  have hp_ge23 : 23 ≤ p := by
    by_contra hlt
    have hge2 := hpp.two_le
    have hj : p = 2 * (p / 2) + 1 := by omega
    have hjle : p / 2 ≤ 10 := by omega
    generalize p / 2 = j at hj hjle
    interval_cases j
    · omega
    · rw [hj] at hpdvd; exact h3 hpdvd
    · rw [hj] at hpdvd; exact h5 hpdvd
    · rw [hj] at hpdvd; exact h7 hpdvd
    · rw [hj] at hpp; norm_num at hpp
    · rw [hj] at hpdvd; exact h11 hpdvd
    · rw [hj] at hpdvd; exact h13 hpdvd
    · rw [hj] at hpp; norm_num at hpp
    · rw [hj] at hpdvd; exact h17 hpdvd
    · rw [hj] at hpdvd; exact h19 hpdvd
    · rw [hj] at hpp; norm_num at hpp
  by_cases hp23 : p = 23
  · left
    refine ⟨hp23, ?_⟩
    have hd23 : 23 ∣ a / 4 := hp23 ▸ hpdvd
    simpa using odd_quarter_mod_of_dvd (by decide) ha hd23
  · right
    have hp_gt23 : 23 < p := by omega
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hm1 | hm3
    · left
      have hge37 : 37 ≤ p := by
        by_contra hlt37
        have hcases : p = 25 ∨ p = 29 ∨ p = 33 := by omega
        rcases hcases with hp25 | hp29 | hp33
        · rw [hp25] at hpp; norm_num at hpp
        · exact h29 (hp29 ▸ hpdvd)
        · rw [hp33] at hpp; norm_num at hpp
      exact ⟨hge37, hm1, fun e => h41 (e ▸ hpdvd), fun e => h61 (e ▸ hpdvd)⟩
    · right
      have hge43 : 43 ≤ p := by
        by_contra hlt43
        have hcases : p = 27 ∨ p = 31 ∨ p = 35 ∨ p = 39 := by omega
        rcases hcases with hp27 | hp31 | hp35 | hp39
        · rw [hp27] at hpp; norm_num at hpp
        · exact h31 (hp31 ▸ hpdvd)
        · rw [hp35] at hpp; norm_num at hpp
        · rw [hp39] at hpp; norm_num at hpp
      exact ⟨hge43, hm3, fun e => h59 (e ▸ hpdvd), fun e => h67 (e ▸ hpdvd),
        fun e => h71 (e ▸ hpdvd)⟩

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hs he64 ha8 hno5n hCore h4361 hclean
  have h17n : 17 ∣ n := (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans ((hs 17).mpr rfl).2.2
  have hSimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 17 → n.factorization r = 1 := by
    intro r hr hr2 hr17
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn.2.ne' hrd
    by_contra hne1
    have hge2 : 2 ≤ n.factorization r := by omega
    have hsq : r ^ 2 ∣ n := (Nat.pow_dvd_pow r hge2).trans (Nat.ordProj_dvd n r)
    exact hr17 ((hs r).mp ⟨hrp, hr2, hsq⟩)
  have h17P : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17n, hn.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one hn h17P (by decide) hSimple
  rw [Nat.factorization_def n Nat.prime_two] at hE
  let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({17} : Finset ℕ))
  have memP : ∀ {q : ℕ}, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n → q ∈ P := fun hqp hq2 hq17 hqd =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqd, hn.2.ne'⟩⟩,
      by simp [hq17]⟩
  have hsub5 : ({3, 7, 11, 13, 31} : Finset ℕ) ⊆ P := by
    intro q hq
    have hqd := hCore q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact memP (by norm_num) (by decide) (by decide) hqd
    · exact memP (by norm_num) (by decide) (by decide) hqd
    · exact memP (by norm_num) (by decide) (by decide) hqd
    · exact memP (by norm_num) (by decide) (by decide) hqd
    · exact memP (by norm_num) (by decide) (by decide) hqd
  have h11P : 11 ∈ P := hsub5 (by simp)
  have h13P : 13 ∈ P := hsub5 (by simp)
  have h43P : 43 ∈ P := memP (by norm_num) (by decide) (by decide) h4361.1
  have hsub6 : ({3, 7, 11, 13, 31, 43} : Finset ℕ) ⊆ P := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsub5 (by simp)
    · exact hsub5 (by simp)
    · exact hsub5 (by simp)
    · exact hsub5 (by simp)
    · exact hsub5 (by simp)
    · exact h43P
  have hno5P : 5 ∉ P := fun h5P =>
    hno5n (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h5P).1))
  have ha20 : 20 ≤ padicValNat 2 n :=
    twenty_le_padicValNat_two (a := padicValNat 2 n) (e := n.factorization 17) hP hE ha8 hsub6
  obtain ⟨nd3, nd5, nd7, nd11, nd13, nd17, nd19, nd29, nd31, nd41, nd59, nd61, nd67, nd71⟩ :=
    not_dvd_quarter_primes (a := padicValNat 2 n) (e := n.factorization 17)
      hP hE ha8 hno5P h11P h13P h43P
  rcases classify_quarter_minFac ha8 ha20 nd3 nd5 nd7 nd11 nd13 nd17 nd19
      nd29 nd31 nd41 nd59 nd61 nd67 nd71 with
    ⟨hm23, ha184⟩ | ⟨hm37, hmod1, hne41, hne61⟩ | ⟨hm43, hmod3, hne59, hne67, hne71⟩
  · exact (h1 n hn hs he64 ha184 hm23 hno5n hCore h4361 hclean).trans (le_max_left _ _)
  · exact (h2 n hn hs he64 ha8 ha20 hm37 hmod1 hne41 hne61 hno5n hCore h4361 hclean).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 n hn hs he64 ha8 ha20 hm43 hmod3 hne59 hne67 hne71 hno5n hCore h4361 hclean).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H1_R2
