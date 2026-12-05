import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13,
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
theorem pr424_212312431 : Nat.Prime 212312431 := pratt _ 3 [(⟨2, by norm_num⟩, 1), (⟨3, by norm_num⟩, 2), (⟨5, by norm_num⟩, 1), (⟨11, by norm_num⟩, 1), (⟨214457, by norm_num⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_7070469846317 : Nat.Prime 7070469846317 := pratt _ 2 [(⟨2, by norm_num⟩, 2), (⟨85819, by norm_num⟩, 1), (⟨20597041, by norm_num⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_601209015715120237651 : Nat.Prime 601209015715120237651 := pratt _ 3 [(⟨2, by norm_num⟩, 1), (⟨3, by norm_num⟩, 2), (⟨5, by norm_num⟩, 2), (⟨127, by norm_num⟩, 1), (⟨659, by norm_num⟩, 1), (⟨647617, by norm_num⟩, 1), (⟨24649357, by norm_num⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := pratt _ 3 [(⟨2, by norm_num⟩, 1), (⟨3, by norm_num⟩, 2), (⟨431, by norm_num⟩, 1), (⟨_, pr424_601209015715120237651⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_59593691 : Nat.Prime 59593691 := pratt _ 2 [(⟨2, by norm_num⟩, 1), (⟨5, by norm_num⟩, 1), (⟨13, by norm_num⟩, 1), (⟨19, by norm_num⟩, 1), (⟨23, by norm_num⟩, 1), (⟨1049, by norm_num⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_4382485688481880477 : Nat.Prime 4382485688481880477 := pratt _ 5 [(⟨2, by norm_num⟩, 2), (⟨3, by norm_num⟩, 1), (⟨7, by norm_num⟩, 3), (⟨47, by norm_num⟩, 1), (⟨97, by norm_num⟩, 1), (⟨3919, by norm_num⟩, 1), (⟨_, pr424_59593691⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := pratt _ 2 [(⟨2, by norm_num⟩, 1), (⟨3, by norm_num⟩, 2), (⟨197, by norm_num⟩, 1), (⟨421, by norm_num⟩, 1), (⟨_, pr424_4382485688481880477⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := pratt _ 2 [(⟨2, by norm_num⟩, 1), (⟨11, by norm_num⟩, 1), (⟨_, pr424_6542463879821190980177083⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_205719441953 : Nat.Prime 205719441953 := pratt _ 3 [(⟨2, by norm_num⟩, 5), (⟨2711, by norm_num⟩, 1), (⟨2371351, by norm_num⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_195748758767437 : Nat.Prime 195748758767437 := pratt _ 5 [(⟨2, by norm_num⟩, 2), (⟨3, by norm_num⟩, 1), (⟨7, by norm_num⟩, 1), (⟨77069, by norm_num⟩, 1), (⟨30237091, by norm_num⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := pratt _ 3 [(⟨2, by norm_num⟩, 4), (⟨31, by norm_num⟩, 1), (⟨12437, by norm_num⟩, 1), (⟨_, pr424_205719441953⟩, 1), (⟨_, pr424_195748758767437⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := pratt _ 3 [(⟨2, by norm_num⟩, 3), (⟨7, by norm_num⟩, 1), (⟨5527, by norm_num⟩, 1), (⟨_, pr424_7070469846317⟩, 1), (⟨_, pr424_4664179543917902803696459⟩, 1), (⟨_, pr424_143934205356066201563895827⟩, 1), (⟨_, pr424_248411481702484405280107514962673⟩, 1)] (by decide) (by decide)

set_option maxRecDepth 16384 in
theorem pr424_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := pratt _ 3 [(⟨2, by norm_num⟩, 5), (⟨53, by norm_num⟩, 1), (⟨281, by norm_num⟩, 1), (⟨2690041, by norm_num⟩, 1), (⟨_, pr424_212312431⟩, 1), (⟨_, pr424_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057⟩, 1)] (by decide) (by decide)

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
  have gbig : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∈ P := S2 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 pr424_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by norm_num) (hnz (by norm_num)) (qbig.trans hd)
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ _ hc => ?_⟩
  exact (S1E1052L424.no_upn_424 h hiff he hc).elim
