import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13,
-- and a = padicValNat 2 n is an odd multiple of 424 (a mod 848 = 424).  This case is impossible, so any bound works.

namespace S1E1052L424

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main

-- Section 1. Lucas certificates for the 122-digit prime factor of 2^424 + 1.
-- 2^424 + 1 = 257 * 1697 * P122.  The certificate pattern is the one of the theorems prime_<p> in
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean (lucas_primality and reduce_mod_char);
-- the prime factorizations of p - 1 were computed for this file.

/-- Modular exponentiation by repeated squaring, with fuel. -/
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

/-- Lucas primality test, `p - 1` given as a list of primes with multiplicity; the powers are
computed by the kernel with `Pm`. -/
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

theorem P1 : Nat.Prime 212312431 := Luc _ 3 [2, 3, 3, 5, 11, 214457] (by norm_num) (by norm_num) (by decide +kernel)

theorem P2 : Nat.Prime 7070469846317 := Luc _ 2 [2, 2, 85819, 20597041] (by norm_num) (by norm_num) (by decide +kernel)

theorem P3 : Nat.Prime 601209015715120237651 := Luc _ 3 [2, 3, 3, 5, 5, 127, 659, 647617, 24649357] (by norm_num) (by norm_num) (by decide +kernel)

theorem P4 : Nat.Prime 4664179543917902803696459 := Luc _ 3 [2, 3, 3, 431, 601209015715120237651] (by norm_num) (by simp [P3] <;> norm_num) (by decide +kernel)

theorem P5 : Nat.Prime 59593691 := Luc _ 2 [2, 5, 13, 19, 23, 1049] (by norm_num) (by norm_num) (by decide +kernel)

theorem P6 : Nat.Prime 4382485688481880477 := Luc _ 5 [2, 2, 3, 7, 7, 7, 47, 97, 3919, 59593691] (by norm_num) (by simp [P5] <;> norm_num) (by decide +kernel)

theorem P7 : Nat.Prime 6542463879821190980177083 := Luc _ 2 [2, 3, 3, 197, 421, 4382485688481880477] (by norm_num) (by simp [P6] <;> norm_num) (by decide +kernel)

theorem P8 : Nat.Prime 143934205356066201563895827 := Luc _ 2 [2, 11, 6542463879821190980177083] (by norm_num) (by simp [P7] <;> norm_num) (by decide +kernel)

theorem P9 : Nat.Prime 205719441953 := Luc _ 3 [2, 2, 2, 2, 2, 2711, 2371351] (by norm_num) (by norm_num) (by decide +kernel)

theorem P10 : Nat.Prime 195748758767437 := Luc _ 5 [2, 2, 3, 7, 77069, 30237091] (by norm_num) (by norm_num) (by decide +kernel)

theorem P11 : Nat.Prime 248411481702484405280107514962673 := Luc _ 3 [2, 2, 2, 2, 31, 12437, 205719441953, 195748758767437] (by norm_num) (by simp [P10, P9] <;> norm_num) (by decide +kernel)

theorem P12 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := Luc _ 3 [2, 2, 2, 7, 5527, 7070469846317, 4664179543917902803696459, 143934205356066201563895827, 248411481702484405280107514962673] (by norm_num) (by simp [P8, P11, P4, P2] <;> norm_num) (by decide +kernel)

theorem P13 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := Luc _ 3 [2, 2, 2, 2, 2, 53, 281, 2690041, 212312431, 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057] (by norm_num) (by simp [P1, P12] <;> norm_num) (by decide +kernel)

-- Section 2. The class a = 424 mod 848 is impossible.
-- If a is an odd multiple of 424 then 2^424 + 1 divides 2^a + 1, so its prime factor P122 is a simple prime
-- of n; 1129 divides P122 + 1, so 1129 is a simple prime of n; and 5 divides both 1129 + 1 and 19 + 1, where
-- 19 is forced by 3^13 + 1 = 4 * 398581 and 398581 + 1 = 2 * 17 * 19 * 617.  The prime 5 has two sources.
theorem not_odd_mul_424 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    m % (2 * 424) ≠ 424 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 424) h
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have e424 : (2 : ℕ) ^ 424 = 2 ^ 212 * 2 ^ 212 := by rw [← pow_add]
  rw [e424] at hd
  have qbig : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∣ 2 ^ 212 * 2 ^ 212 + 1 := ⟨436129, by norm_num⟩
  have gbig : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∈ P := S2 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 P13 (by norm_num) (hnz (by norm_num)) (qbig.trans hd)
  have g1129 : 1129 ∈ P := S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 gbig (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1129 g1129 (by norm_num) (by norm_num)) (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_424 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13)
    (hc : padicValNat 2 n % 848 = 424) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have t1 := not_odd_mul_424 hP E
  rw [ha] at t1
  exact t1 hc

end S1E1052L424


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ _ _ _ _ _ hc
  exact (S1E1052L424.no_upn_424 h hiff he hc).elim
