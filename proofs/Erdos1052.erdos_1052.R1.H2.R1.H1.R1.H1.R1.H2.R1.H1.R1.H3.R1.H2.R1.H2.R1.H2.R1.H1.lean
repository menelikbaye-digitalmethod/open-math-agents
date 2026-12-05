import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 488, so 2^488 + 1 divides 2^a + 1.
-- Forced simple primes of n: 43 <- 257 (prime factor of 2^488 + 1); 172636312987669081431188969748662793231505794059 <- 1035817877926014488587133818491976759389034764353 (prime factor of 2^488 + 1).
-- Contradiction: 11 divides both 43 + 1 and 172636312987669081431188969748662793231505794059 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- `pm a p f e = a ^ e % p` (binary powering with fuel `f`). -/
def pm (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f + 1, e => if e = 0 then 1 % p else pm a p f (e / 2) ^ 2 * a ^ (e % 2) % p

theorem pm_eq (a p f e : ℕ) (h : e < 2 ^ f) : pm a p f e = a ^ e % p := by
  induction f generalizing e with
  | zero => simp at h; simp [h, pm]
  | succ f ih =>
    have : (a ^ (e / 2)) ^ 2 * a ^ (e % 2) = a ^ e := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']
    simp only [pm]
    split_ifs with h0
    · simp [h0]
    · rw [pow_succ] at h
      rw [ih _ (by omega), ← this]
      exact ((Nat.mod_modEq _ _).pow 2).mul_right _

/-- Lucas test: `p - 1 = (S ++ B).prod` with all factors prime, checked by the kernel. -/
theorem lp {p : ℕ} (a : ℕ) (S B : List ℕ) (hS : ∀ q ∈ S, q.Prime) (hB : ∀ q ∈ B, q.Prime)
    (h : (S ++ B).prod = p - 1 ∧ pm a p p (p - 1) = 1 ∧ ∀ q ∈ S ++ B, pm a p p ((p - 1) / q) ≠ 1) :
    p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  have hQ : ∀ q ∈ S ++ B, q.Prime := List.forall_mem_append.2 ⟨hS, hB⟩
  have hp : 0 < (S ++ B).prod := List.prod_pos fun q hq => (hQ q hq).pos
  have hc : ∀ e, e < p → ((a : ZMod p) ^ e = 1 ↔ pm a p p e = 1) := by
    intro e he
    rw [pm_eq _ _ _ _ (he.trans Nat.lt_two_pow_self), ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 1 < p by omega)]
  refine lucas_primality p a ((hc _ (by omega)).2 h2) fun q hq hd => ?_
  rw [← h1] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  rw [(Nat.prime_dvd_prime_iff_eq hq (hQ x hx)).1 hqx]
  exact fun h => h3 x hx ((hc _ ((Nat.div_le_self _ _).trans_lt (by omega))).1 h)

theorem prime_41088989 : Nat.Prime 41088989 := lp 2 [2, 2, 10272247] [] (by norm_num) (by simp) (by decide +kernel)

theorem prime_23913791599 : Nat.Prime 23913791599 := lp 3 [2, 3, 97] [41088989] (by norm_num) (by simp [prime_41088989]) (by decide +kernel)

theorem prime_30003977429 : Nat.Prime 30003977429 := lp 2 [2, 2, 107, 1051, 66701] [] (by norm_num) (by simp) (by decide +kernel)

theorem prime_39654649898881 : Nat.Prime 39654649898881 := lp 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 103, 11795239] [] (by norm_num) (by simp) (by decide +kernel)

theorem prime_406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := lp 3 [2, 3, 3, 19] [30003977429, 39654649898881] (by norm_num) (by simp [prime_30003977429, prime_39654649898881]) (by decide +kernel)

theorem prime_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := lp 3 [2, 2, 2, 2, 2, 2, 23, 29, 61, 40879] [23913791599, 406910649418155548474076559] (by norm_num) (by simp [prime_23913791599, prime_406910649418155548474076559]) (by decide +kernel)

theorem prime_29039512946627 : Nat.Prime 29039512946627 := lp 2 [2, 7, 13, 13, 7043, 1742677] [] (by norm_num) (by simp) (by decide +kernel)

theorem prime_132025508897 : Nat.Prime 132025508897 := lp 3 [2, 2, 2, 2, 2, 43, 1187, 80833] [] (by norm_num) (by simp) (by decide +kernel)

theorem prime_34905874893880942231853 : Nat.Prime 34905874893880942231853 := lp 2 [2, 2, 11, 13, 20327, 22739] [132025508897] (by norm_num) (by simp [prime_132025508897]) (by decide +kernel)

theorem prime_981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := lp 2 [2, 3, 103, 1567] [29039512946627, 34905874893880942231853] (by norm_num) (by simp [prime_29039512946627, prime_34905874893880942231853]) (by decide +kernel)

theorem prime_151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := lp 11 [2, 7, 11] [981624360245576690649742817048370330199387] (by norm_num) (by simp [prime_981624360245576690649742817048370330199387]) (by decide +kernel)

theorem prime_172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := lp 2 [2, 571] [151170151477818810360060393825449030850705599] (by norm_num) (by simp [prime_151170151477818810360060393825449030850705599]) (by decide +kernel)

/-- `a` is not an odd multiple of `488` when a power of `3` is the only repeated odd prime power. -/
theorem k_d488 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 488 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 488 = (2 ^ 200) ^ 2 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g43 : 43 ∈ P :=
    S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  have g1035817877926014488587133818491976759389034764353 : 1035817877926014488587133818491976759389034764353 ∈ P :=
    S2 1035817877926014488587133818491976759389034764353 prime_1035817877926014488587133818491976759389034764353 (by norm_num) (hnz (by norm_num)) (R 1035817877926014488587133818491976759389034764353 (by norm_num))
  have g172636312987669081431188969748662793231505794059 : 172636312987669081431188969748662793231505794059 ∈ P :=
    S1 172636312987669081431188969748662793231505794059 prime_172636312987669081431188969748662793231505794059 (by norm_num) (hnz (by norm_num)) 1035817877926014488587133818491976759389034764353 g1035817877926014488587133818491976759389034764353 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 172636312987669081431188969748662793231505794059 g172636312987669081431188969748662793231505794059 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff _ _ _ _ hcls _ _ _ _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 488) = 488 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d488 hP E (two_pow_add_one_dvd_of_odd_mul (d := 488) hD)
