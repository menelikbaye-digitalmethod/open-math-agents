import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R2
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1192, so 2^1192 + 1 divides 2^a + 1.
-- Forced simple primes of n: 4911038083507045127173 <- 127686990171183173306497 <- 255373980342366346612993 (prime factor of 2^1192 + 1).
-- Contradiction: 29 ^ 2 divides 4911038083507045127173 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem pratt_bin {M : Type*} [Monoid M] (n : ℕ) (a : M) : npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Lucas primality test with the modular powers computed by repeated squaring. -/
theorem pratt (p w : ℕ) (f : List ({q : ℕ // q.Prime} × ℕ))
    (hf : (f.map fun x => (x.1 : ℕ) ^ x.2).prod = p - 1)
    (h : npowBinRec (p - 1) (w : ZMod p) = 1 ∧
      f.all (fun x => decide (npowBinRec ((p - 1) / x.1) (w : ZMod p) ≠ 1)) = true) : p.Prime := by
  refine lucas_primality p w (by rw [← pratt_bin]; exact h.1) fun q hq hd => ?_
  rw [← hf] at hd
  obtain ⟨b, hb, hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨⟨⟨r, hr⟩, e⟩, hme, rfl⟩ := List.mem_map.mp hb
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hdiv)
  rw [← pratt_bin]
  exact of_decide_eq_true (List.all_eq_true.mp h.2 _ hme)

set_option maxRecDepth 16384 in
theorem prime_286314449 : Nat.Prime 286314449 := pratt _ 3 [(⟨2, by norm_num⟩, 4), (⟨7, by norm_num⟩, 4), (⟨29, by norm_num⟩, 1), (⟨257, by norm_num⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem prime_17599749180031 : Nat.Prime 17599749180031 := pratt _ 3 [(⟨2, by norm_num⟩, 1), (⟨3, by norm_num⟩, 2), (⟨5, by norm_num⟩, 1), (⟨683, by norm_num⟩, 1), (⟨_, prime_286314449⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem prime_255373980342366346612993 : Nat.Prime 255373980342366346612993 := pratt _ 5 [(⟨2, by norm_num⟩, 8), (⟨3, by norm_num⟩, 3), (⟨73, by norm_num⟩, 1), (⟨149, by norm_num⟩, 1), (⟨193, by norm_num⟩, 1), (⟨_, prime_17599749180031⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem prime_127686990171183173306497 : Nat.Prime 127686990171183173306497 := pratt _ 5 [(⟨2, by norm_num⟩, 7), (⟨3, by norm_num⟩, 3), (⟨73, by norm_num⟩, 1), (⟨149, by norm_num⟩, 1), (⟨193, by norm_num⟩, 1), (⟨_, prime_17599749180031⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem prime_222830857 : Nat.Prime 222830857 := pratt _ 5 [(⟨2, by norm_num⟩, 3), (⟨3, by norm_num⟩, 2), (⟨3094873, by norm_num⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem prime_13369851421 : Nat.Prime 13369851421 := pratt _ 6 [(⟨2, by norm_num⟩, 2), (⟨3, by norm_num⟩, 1), (⟨5, by norm_num⟩, 1), (⟨_, prime_222830857⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem prime_1443943953469 : Nat.Prime 1443943953469 := pratt _ 2 [(⟨2, by norm_num⟩, 2), (⟨3, by norm_num⟩, 3), (⟨_, prime_13369851421⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem prime_11060896584475326863 : Nat.Prime 11060896584475326863 := pratt _ 5 [(⟨2, by norm_num⟩, 1), (⟨7, by norm_num⟩, 1), (⟨13, by norm_num⟩, 1), (⟨42089, by norm_num⟩, 1), (⟨_, prime_1443943953469⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem prime_4911038083507045127173 : Nat.Prime 4911038083507045127173 := pratt _ 2 [(⟨2, by norm_num⟩, 2), (⟨3, by norm_num⟩, 1), (⟨37, by norm_num⟩, 1), (⟨_, prime_11060896584475326863⟩, 1)] (by decide) (by decide)

/-- `a` is not an odd multiple of `1192` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1192 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1192 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1192 = (2 ^ 200) ^ 5 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 5 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g255373980342366346612993 : 255373980342366346612993 ∈ P :=
    S2 255373980342366346612993 prime_255373980342366346612993 (by norm_num) (hnz (by norm_num)) (R 255373980342366346612993 (by norm_num))
  have g127686990171183173306497 : 127686990171183173306497 ∈ P :=
    S1 127686990171183173306497 prime_127686990171183173306497 (by norm_num) (hnz (by norm_num)) 255373980342366346612993 g255373980342366346612993 (by norm_num)
  have g4911038083507045127173 : 4911038083507045127173 ∈ P :=
    S1 4911038083507045127173 prime_4911038083507045127173 (by norm_num) (hnz (by norm_num)) 127686990171183173306497 g127686990171183173306497 (by norm_num)
  exact S6 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4911038083507045127173 g4911038083507045127173 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R2.H2 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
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
  have hD : n.factorization 2 % (2 * 1192) = 1192 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1192 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1192) hD)
