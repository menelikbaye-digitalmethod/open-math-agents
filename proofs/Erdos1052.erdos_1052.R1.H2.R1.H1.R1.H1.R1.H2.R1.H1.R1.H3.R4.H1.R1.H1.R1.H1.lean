import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R4.H1.R1.H1.R1
-- The class is empty, so A = 0 works: a mod 944 = 472, so a is an odd multiple of 472, so 2^472 + 1 divides 2^a + 1.
-- Forced simple primes of n: 25342605037666235678081 (prime factor of 2^472 + 1); 2964586199370767 <- 25342605037666235678081 (2964586199370767 divides 25342605037666235678081 + 1).
-- Contradiction: 7^2 divides 2964586199370767 + 1, while every odd prime other than 3 occurs exactly once on the left of the balance equation.
-- Primes of at least 4.3 * 10^7 are certified by Lucas certificates (lucas_primality), smaller ones by norm_num.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

def Pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => if e = 0 then 1 else Pm a m f (e / 2) ^ 2 * a ^ (e % 2) % m

theorem PmOk (a m : ℕ) : ∀ f e, e < 2 ^ f → Pm a m f e % m = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e h; simp at h; simp [h, Pm]
  | succ f ih =>
    intro e h
    rw [Pm]
    split_ifs with h0
    · simp [h0]
    rw [Nat.mod_mod, Nat.mul_mod, Nat.pow_mod (Pm a m f (e / 2)), ih _ (by rw [pow_succ] at h; omega),
      ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add, Nat.div_add_mod']

-- Lucas test with kernel-computed powers, replacing the per-factor reduce_mod_char proofs.
theorem Luc (p a : ℕ) (l : List ℕ) (e : p - 1 = l.prod) (hl : ∀ q ∈ l, q.Prime)
    (h : Pm a p p (p - 1) % p = 1 ∧ ∀ q ∈ l, Pm a p p ((p - 1) / q) % p ≠ 1) : p.Prime := by
  have hp : p ≠ 1 := by rintro rfl; have := h.1; omega
  have k : ∀ n ≤ p, ((a : ZMod p) ^ n = 1 ↔ Pm a p p n % p = 1) := by
    intro n hn
    rw [PmOk a p p n (by have : p < 2 ^ p := Nat.lt_two_pow_self; omega), ← Nat.one_mod_eq_one.2 hp,
      ← ZMod.natCast_eq_natCast_iff']
    simp
  refine lucas_primality p a ((k _ (by omega)).2 h.1) fun q hq hd => ?_
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  rw [(Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 hqx, Ne, k _ ((Nat.div_le_self _ _).trans (by omega))]
  exact h.2 x hx


theorem prime_231388057 : Nat.Prime 231388057 := Luc _ 5 [2, 2, 2, 3, 3, 3, 1071241] (by norm_num) (by norm_num) (by decide +kernel)

theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := Luc _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 59, 41771, 69439, 231388057] (by norm_num) (by simp [prime_231388057] <;> norm_num) (by decide +kernel)

theorem prime_2964586199370767 : Nat.Prime 2964586199370767 := Luc _ 10 [2, 17, 2683, 126961, 255973] (by norm_num) (by norm_num) (by decide +kernel)

/-- `a` is not an odd multiple of `472` when a power of `3` is the only repeated odd prime power. -/
theorem k_d472 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 472 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 472 = (2 ^ 200) ^ 2 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25342605037666235678081 : 25342605037666235678081 ∈ P :=
    S2 25342605037666235678081 prime_25342605037666235678081 (by norm_num) (hnz (by norm_num)) (R 25342605037666235678081 (by norm_num))
  have g2964586199370767 : 2964586199370767 ∈ P :=
    S1 2964586199370767 prime_2964586199370767 (by norm_num) (hnz (by norm_num)) 25342605037666235678081 g25342605037666235678081 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2964586199370767 g2964586199370767 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R4_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff x2 hc3 x4 x5 hc6 x7 hc8 x9 => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp this)) hpos
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 472) = 472 := by
    rw [ha, show 2 * 472 = 944 by norm_num]
    exact hc6
  exact OMA.Helpers.k_d472 hP E (two_pow_add_one_dvd_of_odd_mul (d := 472) hD)
