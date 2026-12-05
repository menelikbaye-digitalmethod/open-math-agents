import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16
import Mathlib

/-!
# Residual Stripping, Exact Squarefree Seed Divisibility, and Mod-4 / Prime Trichotomy at Core `3^7` (`R2.H2.R16.H2.R1`)

Reduces `Erdos1052.erdos_1052.R2.H2.R16.H2` (finiteness of even or prime binary exponents `a ≥ 5`
at the exact odd powerful core `3^7`) by proving unconditionally:

1. **Forced block `{23, 137, 547}` stripping and unconditional exponent floor `8 ≤ a`**:
   via `Core2187Seed.sigma`, `Core2187Seed.residual`, and `Core2187Seed.binary_ledger`, every
   exponent `a` in `R2.H2.R16.H2` gives a nonempty residual prime set `P = S \ {23, 137, 547}`
   satisfying `(2 ^ a + 1) * ∏ q ∈ P, ordCompl[2] (q + 1) = 243 * ∏ q ∈ P, q`, exact 2-adic ledger
   `∑ q ∈ P, (q + 1).factorization 2 = a - 7` (hence `8 ≤ a` and `1 ≤ P.card ≤ a - 7`), and
   `∏ q ∈ P, (1 + 1 / (q : ℚ)) < 2 / (256 / 243 : ℚ)`.
2. **Prime-exponent 9-adic non-divisibility and 3-cancellation (`H1`)**:
   when `a.Prime` (forcing `11 ≤ a` and `a % 6 ∈ {1, 5}`), `(2 ^ a + 1) % 9 ∈ {3, 6}`, so
   `3 ∣ 2 ^ a + 1` and `¬ 9 ∣ 2 ^ a + 1`. Setting `B = (2 ^ a + 1) / 3` gives `Nat.Coprime B 6`,
   `B * ∏ q ∈ P, ordCompl[2] (q + 1) = 81 * ∏ q ∈ P, q`, `81 ∣ ∏ q ∈ P, ordCompl[2] (q + 1)`,
   `B ∣ ∏ q ∈ P, q`, and `Squarefree B`.
3. **Even `a % 4 = 2` forced `5 ∈ P` stripping (`H2`)**:
   when `a % 4 = 2` (forcing `10 ≤ a`), `5 ∣ 2 ^ a + 1` and `Nat.Coprime (2 ^ a + 1) 243`,
   forcing `2 ^ a + 1 ∣ ∏ q ∈ P, q`, `Squarefree (2 ^ a + 1)`, and `5 ∈ P`. Stripping `5` into
   `P' = P.erase 5` cancels `5 * 3 = 15`, yielding `((2 ^ a + 1) / 5) * ∏ q ∈ P', ordCompl[2] (q + 1) = 81 * ∏ q ∈ P', q`,
   `81 ∣ ∏ q ∈ P', ordCompl[2] (q + 1)`, `(2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q`,
   `∑ q ∈ P', (q + 1).factorization 2 = a - 8`, and `∏ q ∈ P', (1 + 1 / (q : ℚ)) < 405 / 256`.
4. **Even `4 ∣ a` 30-coprime regime (`H3`)**:
   when `4 ∣ a` (`8 ≤ a`), `Nat.Coprime (2 ^ a + 1) 30`, `243 ∣ ∏ q ∈ P, ordCompl[2] (q + 1)`,
   `2 ^ a + 1 ∣ ∏ q ∈ P, q`, and `Squarefree (2 ^ a + 1)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1

open Finset
open scoped BigOperators

/-- Odd prime binary exponents `a ≥ 11` at core `3^7`: after cancelling the exact factor `3 ∥ 2^a + 1`,
`((2^a + 1) / 3) * ∏ ordCompl[2](q+1) = 81 * ∏ q`, with `Squarefree ((2^a + 1) / 3)`,
`81 ∣ ∏ ordCompl[2](q+1)`, and exact 2-adic ledger `a - 7`. -/
def H1 : Prop :=
  {a : ℕ | a.Prime ∧ 11 ≤ a ∧ 3 ∣ 2 ^ a + 1 ∧ ¬ 9 ∣ 2 ^ a + 1 ∧
    Squarefree ((2 ^ a + 1) / 3) ∧
    ∃ P : Finset ℕ, 1 ≤ P.card ∧ P.card ≤ a - 7 ∧
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 3) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P, q) ∧
      81 ∣ (∏ q ∈ P, ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 3 ∣ (∏ q ∈ P, q) ∧
      ∑ q ∈ P, (q + 1).factorization 2 = a - 7 ∧
      (∏ q ∈ P, (1 + 1 / (q : ℚ))) < 2 / (256 / 243 : ℚ)}.Finite

/-- Even binary exponents `a ≡ 2 (mod 4)` (`10 ≤ a`) at core `3^7`: `5 ∣ 2^a + 1` forces `5 ∈ P`,
and stripping `5` yields `((2^a + 1) / 5) * ∏ ordCompl[2](q+1) = 81 * ∏ q` on `P'`, with
`Squarefree (2^a + 1)`, `81 ∣ ∏ ordCompl[2](q+1)`, ledger `a - 8`, and mass `< 405 / 256`. -/
def H2 : Prop :=
  {a : ℕ | 10 ≤ a ∧ a % 4 = 2 ∧ 5 ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
    ∃ P' : Finset ℕ, 1 ≤ P'.card ∧ P'.card ≤ a - 8 ∧
      (∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q) ∧
      81 ∣ (∏ q ∈ P', ordCompl[2] (q + 1)) ∧
      (2 ^ a + 1) / 5 ∣ (∏ q ∈ P', q) ∧
      ∑ q ∈ P', (q + 1).factorization 2 = a - 8 ∧
      (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (405 / 256 : ℚ)}.Finite

/-- Even binary exponents `4 ∣ a` (`8 ≤ a`) at core `3^7`: `Nat.Coprime (2^a + 1) 30`,
`Squarefree (2^a + 1)`, `243 ∣ ∏ ordCompl[2](q+1)`, `2^a + 1 ∣ ∏ q`, and ledger `a - 7`. -/
def H3 : Prop :=
  {a : ℕ | 8 ≤ a ∧ 4 ∣ a ∧ Nat.Coprime (2 ^ a + 1) 30 ∧ Squarefree (2 ^ a + 1) ∧
    ∃ P : Finset ℕ, 1 ≤ P.card ∧ P.card ≤ a - 7 ∧
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
      (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q) ∧
      243 ∣ (∏ q ∈ P, ordCompl[2] (q + 1)) ∧
      2 ^ a + 1 ∣ (∏ q ∈ P, q) ∧
      ∑ q ∈ P, (q + 1).factorization 2 = a - 7 ∧
      (∏ q ∈ P, (1 + 1 / (q : ℚ))) < 2 / (256 / 243 : ℚ)}.Finite

/- ### Section 1: Squarefree product of distinct primes and modular arithmetic -/

lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.Coprime a b) : Squarefree (a * b) := by
  intro d hd
  rw [Nat.isUnit_iff]
  by_contra hd1
  obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hd1
  have hrr : r * r ∣ a * b := dvd_trans (mul_dvd_mul hrd hrd) hd
  have hr_ab : r ∣ a * b := dvd_trans (dvd_mul_right r r) hrr
  rcases hrp.dvd_mul.mp hr_ab with hra | hrb
  · have hr_not_b : ¬ r ∣ b := fun h =>
      hrp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hra h)
    have hcop_r : Nat.Coprime (r * r) b :=
      (hrp.coprime_iff_not_dvd.mpr hr_not_b).mul_left (hrp.coprime_iff_not_dvd.mpr hr_not_b)
    have hrra : r * r ∣ a := hcop_r.dvd_of_dvd_mul_right hrr
    exact hrp.ne_one (Nat.isUnit_iff.mp (ha r hrra))
  · have hr_not_a : ¬ r ∣ a := fun h =>
      hrp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hrb)
    have hcop_r : Nat.Coprime (r * r) a :=
      (hrp.coprime_iff_not_dvd.mpr hr_not_a).mul_left (hrp.coprime_iff_not_dvd.mpr hr_not_a)
    have hrrb : r * r ∣ b := hcop_r.dvd_of_dvd_mul_left hrr
    exact hrp.ne_one (Nat.isUnit_iff.mp (hb r hrrb))

lemma squarefree_prod_primes (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) :
    Squarefree (∏ q ∈ P, q) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hsp : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      have hne : p ≠ q := fun he => hp (he ▸ hq)
      exact (Nat.coprime_primes hpp (hsp q hq)).mpr hne
    exact squarefree_mul_of_coprime hpp.squarefree (ih hsp) hcop

lemma two_pow_six_pow_mod_nine (k : ℕ) : (2 ^ 6) ^ k % 9 = 1 := by
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

lemma two_pow_add_one_mod_nine_of_prime {a : ℕ} (haP : a.Prime) (ha11 : 11 ≤ a) :
    3 ∣ 2 ^ a + 1 ∧ ¬ 9 ∣ 2 ^ a + 1 := by
  have hnot2 : ¬ 2 ∣ a := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two haP).mp h
    omega
  have hnot3 : ¬ 3 ∣ a := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three haP).mp h
    omega
  have hmod6 : a % 6 = 1 ∨ a % 6 = 5 := by omega
  rcases hmod6 with h1 | h5
  · have ha_eq : a = 6 * (a / 6) + 1 := by omega
    have hpow : 2 ^ a % 9 = 2 := by
      rw [ha_eq, pow_add, pow_mul, Nat.mul_mod, two_pow_six_pow_mod_nine]
      norm_num
    omega
  · have ha_eq : a = 6 * (a / 6) + 5 := by omega
    have hpow : 2 ^ a % 9 = 5 := by
      rw [ha_eq, pow_add, pow_mul, Nat.mul_mod, two_pow_six_pow_mod_nine]
      norm_num
    omega

lemma two_pow_four_pow_mod_five (k : ℕ) : (2 ^ 4) ^ k % 5 = 1 := by
  induction k with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

lemma five_dvd_two_pow_add_one_of_mod4_two {a : ℕ} (ha : a % 4 = 2) :
    5 ∣ 2 ^ a + 1 := by
  have ha_eq : a = 4 * (a / 4) + 2 := by omega
  have hpow : 2 ^ a % 5 = 4 := by
    rw [ha_eq, pow_add, pow_mul, Nat.mul_mod, two_pow_four_pow_mod_five]
    norm_num
  omega

lemma not_five_dvd_two_pow_add_one_of_four_dvd {a : ℕ} (ha : 4 ∣ a) :
    ¬ 5 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hpow : 2 ^ (4 * k) % 5 = 1 := by
    rw [pow_mul]
    exact two_pow_four_pow_mod_five k
  omega

lemma two_pow_mod_three_of_even {a : ℕ} (ha : Even a) : 2 ^ a % 3 = 1 := by
  obtain ⟨m, rfl⟩ := ha
  rw [show m + m = 2 * m by omega, pow_mul]
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num

lemma coprime_two_pow_add_one_243_of_even {a : ℕ} (ha : Even a) :
    Nat.Coprime (2 ^ a + 1) 243 := by
  have hmod3 := two_pow_mod_three_of_even ha
  have hnot3 : ¬ 3 ∣ 2 ^ a + 1 := by omega
  have hcop3 : Nat.Coprime (2 ^ a + 1) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
  have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
  rw [h243]
  exact hcop3.pow_right 5

lemma coprime_two_pow_add_one_30_of_four_dvd {a : ℕ} (ha1 : 1 ≤ a) (h4 : 4 ∣ a) :
    Nat.Coprime (2 ^ a + 1) 30 := by
  have hev : Even a := by obtain ⟨k, rfl⟩ := h4; exact ⟨2 * k, by ring⟩
  have h2e : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
  have hnot2 : ¬ 2 ∣ 2 ^ a + 1 := by obtain ⟨k, hk⟩ := h2e; omega
  have hmod3 := two_pow_mod_three_of_even hev
  have hnot3 : ¬ 3 ∣ 2 ^ a + 1 := by omega
  have hnot5 : ¬ 5 ∣ 2 ^ a + 1 := not_five_dvd_two_pow_add_one_of_four_dvd h4
  have hcop2 : Nat.Coprime (2 ^ a + 1) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
  have hcop3 : Nat.Coprime (2 ^ a + 1) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm
  have hcop5 : Nat.Coprime (2 ^ a + 1) 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnot5).symm
  have h30 : (30 : ℕ) = 2 * (3 * 5) := by norm_num
  rw [h30]
  exact hcop2.mul_right (hcop3.mul_right hcop5)

/- ### Section 2: Residual extraction and unconditional `8 ≤ a` floor -/

lemma residual_extraction {a : ℕ} (ha5 : 5 ≤ a) {S : Finset ℕ} (hS4 : 4 ≤ S.card)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * 3 ^ 7)
    (hE : (∏ q ∈ (2 ^ a * 3 ^ 7 : ℕ).primeFactors,
        (1 + q ^ (2 ^ a * 3 ^ 7 : ℕ).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * 3 ^ 7)) * ∏ p ∈ S, p) :
    let P := S \ ({23, 137, 547} : Finset ℕ)
    8 ≤ a ∧ 1 ≤ P.card ∧ P.card ≤ a - 7 ∧
    (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23, 137, 547} : Finset ℕ)) ∧
    (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 243 * (∏ q ∈ P, q) ∧
    ∑ q ∈ P, (q + 1).factorization 2 = a - 7 ∧
    (∏ q ∈ P, (1 + 1 / (q : ℚ))) < 2 / (256 / 243 : ℚ) := by
  intro P
  have ha0 : 0 < a := by omega
  have h2dvd : 2 ∣ 2 ^ a * 3 ^ 7 := (dvd_pow_self 2 ha0.ne').mul_right (3 ^ 7)
  have h3dvd : 3 ∣ 2 ^ a * 3 ^ 7 := (dvd_pow_self 3 (by decide : 7 ≠ 0)).mul_left (2 ^ a)
  have hpS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p h =>
    ⟨(hp p h).1, by rintro rfl; exact (hp _ h).2 h2dvd, by rintro rfl; exact (hp _ h).2 h3dvd⟩
  have hbal : (2 ^ a + 1) * (1 + 3 ^ 7) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 7 * (∏ p ∈ S, p) := by
    rw [Core2187Seed.sigma ha0] at hE
    have hrepl : (∏ p ∈ S, (1 + p)) = ∏ p ∈ S, (p + 1) :=
      Finset.prod_congr rfl fun p _ => Nat.add_comm _ _
    rw [hrepl] at hE
    rw [hE, pow_succ (2 : ℕ) a]
    ac_rfl
  obtain ⟨hF, _, hP, hnat, hodd, hmass⟩ := Core2187Seed.residual ha0 hpS hbal
  have hled : 8 + ∑ q ∈ P, (q + 1).factorization 2 = a + 1 :=
    Core2187Seed.binary_ledger ha0 (fun q h => ⟨(hP q h).1, (hP q h).2.1⟩) hnat
  have hF_card : ({23, 137, 547} : Finset ℕ).card = 3 := by simp
  have hP_card_eq : P.card = S.card - 3 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hF
    rw [hF_card] at hadd
    exact Nat.eq_sub_of_add_eq hadd
  have hP_ge1 : 1 ≤ P.card := by
    rw [hP_card_eq]
    exact Nat.le_sub_of_add_le hS4
  have hcard_le_sum : P.card ≤ ∑ q ∈ P, (q + 1).factorization 2 := by
    have h1 : ∑ _q ∈ P, 1 ≤ ∑ q ∈ P, (q + 1).factorization 2 := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hqp := (hP q hq).1
      have hq2 := (hP q hq).2.1
      obtain ⟨k, hk⟩ := hqp.odd_of_ne_two hq2
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by linarith⟩
    simpa using h1
  have ha8 : 8 ≤ a := by linarith
  have hPle : P.card ≤ a - 7 := Nat.le_sub_of_add_le (by linarith)
  have hled_sub : ∑ q ∈ P, (q + 1).factorization 2 = a - 7 := Nat.eq_sub_of_add_eq (by linarith)
  exact ⟨ha8, hP_ge1, hPle, hP, hodd, hled_sub, hmass⟩

/- ### Section 3: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16.H2 := by
  intro h1 h2 h3
  refine ((h1.union h2).union h3).subset ?_
  rintro a ⟨hpar, ha5, S, hS4, _, hp, hE⟩
  obtain ⟨ha8, hP1, hPle, hP, hodd, hled, hmass⟩ := residual_extraction ha5 hS4 hp hE
  set P := S \ ({23, 137, 547} : Finset ℕ)
  have hsq_prodP : Squarefree (∏ q ∈ P, q) := squarefree_prod_primes P fun q hq => (hP q hq).1
  rcases Nat.even_or_odd a with hev | hodd_a
  · have hcop243 : Nat.Coprime (2 ^ a + 1) 243 := coprime_two_pow_add_one_243_of_even hev
    have h243_dvd : 243 ∣ ∏ q ∈ P, ordCompl[2] (q + 1) := by
      have hd : 243 ∣ (2 ^ a + 1) * ∏ q ∈ P, ordCompl[2] (q + 1) := ⟨∏ q ∈ P, q, hodd⟩
      exact hcop243.symm.dvd_of_dvd_mul_left hd
    have hseed_dvd : 2 ^ a + 1 ∣ ∏ q ∈ P, q := by
      have hd : 2 ^ a + 1 ∣ 243 * ∏ q ∈ P, q := ⟨∏ q ∈ P, ordCompl[2] (q + 1), hodd.symm⟩
      exact hcop243.dvd_of_dvd_mul_left hd
    have hsq_seed : Squarefree (2 ^ a + 1) := hsq_prodP.squarefree_of_dvd hseed_dvd
    have hmod4 : a % 4 = 2 ∨ 4 ∣ a := by obtain ⟨k, hk⟩ := hev; omega
    rcases hmod4 with hm2 | hd4
    · left; right
      have ha10 : 10 ≤ a := by omega
      have h5dvd : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one_of_mod4_two hm2
      have h5_prod : 5 ∣ ∏ q ∈ P, q := dvd_trans h5dvd hseed_dvd
      have h5P : Nat.Prime 5 := by decide
      obtain ⟨q0, hq0_mem, h5q0⟩ := (h5P.prime.dvd_finsetProd_iff _).mp h5_prod
      have hq0_eq : q0 = 5 := ((Nat.prime_dvd_prime_iff_eq h5P (hP q0 hq0_mem).1).mp h5q0).symm
      have h5_mem : 5 ∈ P := hq0_eq ▸ hq0_mem
      set P' := P.erase 5
      have hP'_prop : ∀ q ∈ P', q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∉ ({23, 137, 547} : Finset ℕ) := by
        intro q hq
        have hq5 : q ≠ 5 := (Finset.mem_erase.mp hq).1
        obtain ⟨h1', h2', h3', h4'⟩ := hP q (Finset.mem_erase.mp hq).2
        exact ⟨h1', h2', h3', hq5, h4'⟩
      have h5_mul : 5 * ((2 ^ a + 1) / 5) = 2 ^ a + 1 := Nat.mul_div_cancel' h5dvd
      have hv2_6 : (5 + 1 : ℕ).factorization 2 = 1 := by
        have h6 : (5 + 1 : ℕ) = 2 * 3 := by norm_num
        rw [h6, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
      have hord6 : ordCompl[2] (5 + 1) = 3 := by
        rw [hv2_6]
        norm_num
      have hbal' : ((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P', q) := by
        have h1' := hodd
        rw [← Finset.mul_prod_erase P (fun q => ordCompl[2] (q + 1)) h5_mem,
          ← Finset.mul_prod_erase P (fun q => q) h5_mem, ← h5_mul, hord6] at h1'
        have h15 : 15 * (((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1))) =
            15 * (81 * (∏ q ∈ P', q)) := by
          calc 15 * (((2 ^ a + 1) / 5) * (∏ q ∈ P', ordCompl[2] (q + 1)))
              = 5 * ((2 ^ a + 1) / 5) * (3 * ∏ q ∈ P', ordCompl[2] (q + 1)) := by ring
            _ = 243 * (5 * ∏ q ∈ P', q) := h1'
            _ = 15 * (81 * (∏ q ∈ P', q)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 15) h15
      have hcop81 : Nat.Coprime ((2 ^ a + 1) / 5) 81 := by
        have hdiv : (2 ^ a + 1) / 5 ∣ 2 ^ a + 1 := ⟨5, by rw [mul_comm, h5_mul]⟩
        have h81 : 81 ∣ 243 := by decide
        exact (hcop243.coprime_dvd_left hdiv).coprime_dvd_right h81
      have h81_dvd : 81 ∣ ∏ q ∈ P', ordCompl[2] (q + 1) := by
        have hd : 81 ∣ ((2 ^ a + 1) / 5) * ∏ q ∈ P', ordCompl[2] (q + 1) := ⟨∏ q ∈ P', q, hbal'⟩
        exact hcop81.symm.dvd_of_dvd_mul_left hd
      have hseed'_dvd : (2 ^ a + 1) / 5 ∣ ∏ q ∈ P', q := by
        have hd : (2 ^ a + 1) / 5 ∣ 81 * ∏ q ∈ P', q := ⟨∏ q ∈ P', ordCompl[2] (q + 1), hbal'.symm⟩
        exact hcop81.dvd_of_dvd_mul_left hd
      have hled' : ∑ q ∈ P', (q + 1).factorization 2 = a - 8 := by
        have hsum := Finset.add_sum_erase P (fun q => (q + 1).factorization 2) h5_mem
        change (5 + 1).factorization 2 + ∑ q ∈ P', (q + 1).factorization 2 =
          ∑ q ∈ P, (q + 1).factorization 2 at hsum
        rw [hv2_6, hled] at hsum
        omega
      have hP'_card_le : P'.card ≤ a - 8 := by
        have hcard_eq : P'.card + 1 = P.card := Finset.card_erase_add_one h5_mem
        omega
      have hP'_ge1 : 1 ≤ P'.card := by
        by_contra h0
        have hPe : P' = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hPe, Finset.sum_empty] at hled'
        omega
      have hmass' : (∏ q ∈ P', (1 + 1 / (q : ℚ))) < (405 / 256 : ℚ) := by
        have h1' := hmass
        rw [← Finset.mul_prod_erase P (fun q : ℕ => (1 + 1 / (q : ℚ))) h5_mem] at h1'
        change (1 + 1 / ((5 : ℕ) : ℚ)) * (∏ q ∈ P', (1 + 1 / (q : ℚ))) < 2 / (256 / 243 : ℚ) at h1'
        have h5q : (1 + 1 / ((5 : ℕ) : ℚ)) = 6 / 5 := by norm_num
        have h2q : (2 / (256 / 243 : ℚ)) = 243 / 128 := by norm_num
        rw [h5q, h2q] at h1'
        linarith
      exact ⟨ha10, hm2, h5dvd, hsq_seed, P', hP'_ge1, hP'_card_le, hP'_prop,
        hbal', h81_dvd, hseed'_dvd, hled', hmass'⟩
    · right
      have hcop30 : Nat.Coprime (2 ^ a + 1) 30 := coprime_two_pow_add_one_30_of_four_dvd (by omega) hd4
      exact ⟨ha8, hd4, hcop30, hsq_seed, P, hP1, hPle, hP, hodd, h243_dvd, hseed_dvd, hled, hmass⟩
  · left; left
    have haP : a.Prime := hpar.resolve_left (Nat.not_even_iff_odd.mpr hodd_a)
    have ha11 : 11 ≤ a := by
      have h9 : a ≠ 9 := fun h => absurd (h ▸ haP) (by decide)
      obtain ⟨k, hk⟩ := hodd_a
      omega
    obtain ⟨h3dvd, hnot9⟩ := two_pow_add_one_mod_nine_of_prime haP ha11
    have h3_mul : 3 * ((2 ^ a + 1) / 3) = 2 ^ a + 1 := Nat.mul_div_cancel' h3dvd
    have hbal' : ((2 ^ a + 1) / 3) * (∏ q ∈ P, ordCompl[2] (q + 1)) = 81 * (∏ q ∈ P, q) := by
      have h3eq : 3 * (((2 ^ a + 1) / 3) * (∏ q ∈ P, ordCompl[2] (q + 1))) =
          3 * (81 * (∏ q ∈ P, q)) := by
        calc 3 * (((2 ^ a + 1) / 3) * (∏ q ∈ P, ordCompl[2] (q + 1)))
            = (3 * ((2 ^ a + 1) / 3)) * (∏ q ∈ P, ordCompl[2] (q + 1)) := by ring
          _ = (2 ^ a + 1) * (∏ q ∈ P, ordCompl[2] (q + 1)) := by rw [h3_mul]
          _ = 243 * (∏ q ∈ P, q) := hodd
          _ = 3 * (81 * (∏ q ∈ P, q)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3eq
    have hnot3_B : ¬ 3 ∣ (2 ^ a + 1) / 3 := by
      intro hdiv
      obtain ⟨t, ht⟩ := hdiv
      exact hnot9 ⟨t, by rw [← h3_mul, ht]; ring⟩
    have hcop81 : Nat.Coprime ((2 ^ a + 1) / 3) 81 := by
      have hcop3 : Nat.Coprime ((2 ^ a + 1) / 3) 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3_B).symm
      have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
      rw [h81]
      exact hcop3.pow_right 4
    have h81_dvd : 81 ∣ ∏ q ∈ P, ordCompl[2] (q + 1) := by
      have hd : 81 ∣ ((2 ^ a + 1) / 3) * ∏ q ∈ P, ordCompl[2] (q + 1) := ⟨∏ q ∈ P, q, hbal'⟩
      exact hcop81.symm.dvd_of_dvd_mul_left hd
    have hB_dvd : (2 ^ a + 1) / 3 ∣ ∏ q ∈ P, q := by
      have hd : (2 ^ a + 1) / 3 ∣ 81 * ∏ q ∈ P, q := ⟨∏ q ∈ P, ordCompl[2] (q + 1), hbal'.symm⟩
      exact hcop81.dvd_of_dvd_mul_left hd
    have hsq_B : Squarefree ((2 ^ a + 1) / 3) := hsq_prodP.squarefree_of_dvd hB_dvd
    exact ⟨haP, ha11, h3dvd, hnot9, hsq_B, P, hP1, hPle, hP, hbal', h81_dvd, hB_dvd, hled, hmass⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1
