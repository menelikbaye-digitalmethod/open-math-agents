import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2
import Mathlib.Data.List.Prime

/-!
The only repeated odd prime is 3. Two new exact dyadic levels of its
exponent are impossible. Distinct explicit seed descendants also give
new residue exclusions, narrowing the odd and the 4 mod 8 branches.
The two large seed factors are from FactorDB. All divisibility and
primality witnesses are checked in Lean.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

private theorem prime_from_lucas_list (q : ℕ) (g : ZMod q) (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun rt => rt.1 ^ rt.2)).prod = q - 1)
    (hfull : g ^ (q - 1) = 1)
    (hparts : ∀ rt ∈ fs, rt.1.Prime ∧ g ^ ((q - 1) / rt.1) ≠ 1) : q.Prime := by
  apply lucas_primality q g hfull
  intro r hr hd
  rw [← hprod] at hd
  obtain ⟨_, hm, hd⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  obtain ⟨rt, ht, rfl⟩ := List.mem_map.mp hm
  have hrt := hparts rt ht
  have heq := (Nat.prime_dvd_prime_iff_eq hr hrt.1).mp (hr.dvd_of_dvd_pow hd)
  simpa [heq] using hrt.2

private theorem seed_dvd {q d e : ℕ} (hm : (3 : ZMod q)^d + 1 = 0)
    (hr : e % (2*d) = d) : q ∣ 1 + 3^e := by
  apply Dvd.dvd.trans _ (one_add_pow_dvd_of_odd_mul (z := 3) hr)
  apply (ZMod.natCast_eq_zero_iff (1 + 3^d) q).mp
  push_cast
  rwa [add_comm]


private theorem prime_305803 : Nat.Prime 305803 := by
  apply prime_from_lucas_list 305803 (7 : ZMod 305803) [(2, 1), (3, 3), (7, 1), (809, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 809), ?_⟩
      reduce_mod_char
      decide

private theorem prime_121579 : Nat.Prime 121579 := by
  apply prime_from_lucas_list 121579 (10 : ZMod 121579) [(2, 1), (3, 1), (23, 1), (881, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 23), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 881), ?_⟩
      reduce_mod_char
      decide

private theorem prime_10597 : Nat.Prime 10597 := by
  apply prime_from_lucas_list 10597 (5 : ZMod 10597) [(2, 2), (3, 1), (883, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 883), ?_⟩
      reduce_mod_char
      decide

private theorem prime_32797 : Nat.Prime 32797 := by
  apply prime_from_lucas_list 32797 (2 : ZMod 32797) [(2, 2), (3, 2), (911, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 911), ?_⟩
      reduce_mod_char
      decide

private theorem prime_108089 : Nat.Prime 108089 := by
  apply prime_from_lucas_list 108089 (6 : ZMod 108089) [(2, 3), (59, 1), (229, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 59), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 229), ?_⟩
      reduce_mod_char
      decide

private theorem prime_1003549 : Nat.Prime 1003549 := by
  apply prime_from_lucas_list 1003549 (10 : ZMod 1003549) [(2, 2), (3, 1), (7, 1), (13, 1), (919, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 919), ?_⟩
      reduce_mod_char
      decide

private theorem prime_359753 : Nat.Prime 359753 := by
  apply prime_from_lucas_list 359753 (5 : ZMod 359753) [(2, 3), (193, 1), (233, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 193), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 233), ?_⟩
      reduce_mod_char
      decide

private theorem prime_133447 : Nat.Prime 133447 := by
  apply prime_from_lucas_list 133447 (13 : ZMod 133447) [(2, 1), (3, 1), (23, 1), (967, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 23), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 967), ?_⟩
      reduce_mod_char
      decide

private theorem prime_580339 : Nat.Prime 580339 := by
  apply prime_from_lucas_list 580339 (2 : ZMod 580339) [(2, 1), (3, 3), (11, 1), (977, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 977), ?_⟩
      reduce_mod_char
      decide

private theorem prime_29017 : Nat.Prime 29017 := by
  apply prime_from_lucas_list 29017 (5 : ZMod 29017) [(2, 3), (3, 2), (13, 1), (31, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 31), ?_⟩
      reduce_mod_char
      decide

private theorem prime_518113 : Nat.Prime 518113 := by
  apply prime_from_lucas_list 518113 (11 : ZMod 518113) [(2, 5), (3, 2), (7, 1), (257, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 257), ?_⟩
      reduce_mod_char
      decide

private theorem prime_827581 : Nat.Prime 827581 := by
  apply prime_from_lucas_list 827581 (2 : ZMod 827581) [(2, 2), (3, 1), (5, 1), (13, 1), (1061, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1061), ?_⟩
      reduce_mod_char
      decide

private theorem prime_59113 : Nat.Prime 59113 := by
  apply prime_from_lucas_list 59113 (7 : ZMod 59113) [(2, 3), (3, 2), (821, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 821), ?_⟩
      reduce_mod_char
      decide

private theorem prime_153929 : Nat.Prime 153929 := by
  apply prime_from_lucas_list 153929 (6 : ZMod 153929) [(2, 3), (71, 1), (271, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 71), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 271), ?_⟩
      reduce_mod_char
      decide

private theorem prime_1555633 : Nat.Prime 1555633 := by
  apply prime_from_lucas_list 1555633 (5 : ZMod 1555633) [(2, 4), (3, 3), (13, 1), (277, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 277), ?_⟩
      reduce_mod_char
      decide

private theorem prime_777817 : Nat.Prime 777817 := by
  apply prime_from_lucas_list 777817 (5 : ZMod 777817) [(2, 3), (3, 3), (13, 1), (277, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 277), ?_⟩
      reduce_mod_char
      decide

private theorem prime_22877 : Nat.Prime 22877 := by
  apply prime_from_lucas_list 22877 (2 : ZMod 22877) [(2, 2), (7, 1), (19, 1), (43, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 19), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 43), ?_⟩
      reduce_mod_char
      decide

private theorem prime_223543 : Nat.Prime 223543 := by
  apply prime_from_lucas_list 223543 (6 : ZMod 223543) [(2, 1), (3, 2), (11, 1), (1129, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1129), ?_⟩
      reduce_mod_char
      decide

private theorem prime_27943 : Nat.Prime 27943 := by
  apply prime_from_lucas_list 27943 (5 : ZMod 27943) [(2, 1), (3, 1), (4657, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 4657), ?_⟩
      reduce_mod_char
      decide

private theorem prime_883969 : Nat.Prime 883969 := by
  apply prime_from_lucas_list 883969 (13 : ZMod 883969) [(2, 8), (3, 1), (1151, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1151), ?_⟩
      reduce_mod_char
      decide

private theorem prime_88397 : Nat.Prime 88397 := by
  apply prime_from_lucas_list 88397 (2 : ZMod 88397) [(2, 2), (7, 2), (11, 1), (41, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 41), ?_⟩
      reduce_mod_char
      decide

private theorem prime_1752481 : Nat.Prime 1752481 := by
  apply prime_from_lucas_list 1752481 (7 : ZMod 1752481) [(2, 5), (3, 2), (5, 1), (1217, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1217), ?_⟩
      reduce_mod_char
      decide

private theorem prime_27017 : Nat.Prime 27017 := by
  apply prime_from_lucas_list 27017 (5 : ZMod 27017) [(2, 3), (11, 1), (307, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 307), ?_⟩
      reduce_mod_char
      decide

private theorem prime_30649 : Nat.Prime 30649 := by
  apply prime_from_lucas_list 30649 (7 : ZMod 30649) [(2, 3), (3, 1), (1277, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1277), ?_⟩
      reduce_mod_char
      decide

private theorem prime_53719 : Nat.Prime 53719 := by
  apply prime_from_lucas_list 53719 (6 : ZMod 53719) [(2, 1), (3, 1), (7, 1), (1279, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1279), ?_⟩
      reduce_mod_char
      decide

private theorem prime_585049 : Nat.Prime 585049 := by
  apply prime_from_lucas_list 585049 (7 : ZMod 585049) [(2, 3), (3, 1), (19, 1), (1283, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 19), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1283), ?_⟩
      reduce_mod_char
      decide

private theorem prime_178987 : Nat.Prime 178987 := by
  apply prime_from_lucas_list 178987 (5 : ZMod 178987) [(2, 1), (3, 1), (23, 1), (1297, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 23), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1297), ?_⟩
      reduce_mod_char
      decide

private theorem prime_123031 : Nat.Prime 123031 := by
  apply prime_from_lucas_list 123031 (6 : ZMod 123031) [(2, 1), (3, 2), (5, 1), (1367, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1367), ?_⟩
      reduce_mod_char
      decide

private theorem prime_49429 : Nat.Prime 49429 := by
  apply prime_from_lucas_list 49429 (2 : ZMod 49429) [(2, 2), (3, 2), (1373, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1373), ?_⟩
      reduce_mod_char
      decide

private theorem prime_16477 : Nat.Prime 16477 := by
  apply prime_from_lucas_list 16477 (2 : ZMod 16477) [(2, 2), (3, 1), (1373, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1373), ?_⟩
      reduce_mod_char
      decide

private theorem prime_16657 : Nat.Prime 16657 := by
  apply prime_from_lucas_list 16657 (5 : ZMod 16657) [(2, 4), (3, 1), (347, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 347), ?_⟩
      reduce_mod_char
      decide

private theorem prime_184273 : Nat.Prime 184273 := by
  apply prime_from_lucas_list 184273 (5 : ZMod 184273) [(2, 4), (3, 1), (11, 1), (349, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 349), ?_⟩
      reduce_mod_char
      decide

private theorem prime_443369 : Nat.Prime 443369 := by
  apply prime_from_lucas_list 443369 (6 : ZMod 443369) [(2, 3), (157, 1), (353, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 157), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 353), ?_⟩
      reduce_mod_char
      decide

private theorem prime_14779 : Nat.Prime 14779 := by
  apply prime_from_lucas_list 14779 (3 : ZMod 14779) [(2, 1), (3, 2), (821, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 821), ?_⟩
      reduce_mod_char
      decide

private theorem prime_155609 : Nat.Prime 155609 := by
  apply prime_from_lucas_list 155609 (6 : ZMod 155609) [(2, 3), (53, 1), (367, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 53), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 367), ?_⟩
      reduce_mod_char
      decide

private theorem prime_1244041 : Nat.Prime 1244041 := by
  apply prime_from_lucas_list 1244041 (11 : ZMod 1244041) [(2, 3), (3, 1), (5, 1), (7, 1), (1481, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1481), ?_⟩
      reduce_mod_char
      decide

private theorem prime_680209 : Nat.Prime 680209 := by
  apply prime_from_lucas_list 680209 (7 : ZMod 680209) [(2, 4), (3, 1), (37, 1), (383, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 37), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 383), ?_⟩
      reduce_mod_char
      decide

private theorem prime_692929 : Nat.Prime 692929 := by
  apply prime_from_lucas_list 692929 (7 : ZMod 692929) [(2, 6), (3, 3), (401, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 401), ?_⟩
      reduce_mod_char
      decide

private theorem prime_308929 : Nat.Prime 308929 := by
  apply prime_from_lucas_list 308929 (7 : ZMod 308929) [(2, 6), (3, 1), (1609, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1609), ?_⟩
      reduce_mod_char
      decide

private theorem prime_30893 : Nat.Prime 30893 := by
  apply prime_from_lucas_list 30893 (2 : ZMod 30893) [(2, 2), (7723, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7723), ?_⟩
      reduce_mod_char
      decide

private theorem prime_29179 : Nat.Prime 29179 := by
  apply prime_from_lucas_list 29179 (13 : ZMod 29179) [(2, 1), (3, 2), (1621, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1621), ?_⟩
      reduce_mod_char
      decide

private theorem prime_90019 : Nat.Prime 90019 := by
  apply prime_from_lucas_list 90019 (14 : ZMod 90019) [(2, 1), (3, 3), (1667, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1667), ?_⟩
      reduce_mod_char
      decide

private theorem prime_37049 : Nat.Prime 37049 := by
  apply prime_from_lucas_list 37049 (6 : ZMod 37049) [(2, 3), (11, 1), (421, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 421), ?_⟩
      reduce_mod_char
      decide

private theorem prime_1797967 : Nat.Prime 1797967 := by
  apply prime_from_lucas_list 1797967 (6 : ZMod 1797967) [(2, 1), (3, 2), (59, 1), (1693, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 59), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1693), ?_⟩
      reduce_mod_char
      decide

private theorem prime_329081 : Nat.Prime 329081 := by
  apply prime_from_lucas_list 329081 (6 : ZMod 329081) [(2, 3), (5, 1), (19, 1), (433, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 19), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 433), ?_⟩
      reduce_mod_char
      decide

private theorem prime_10399 : Nat.Prime 10399 := by
  apply prime_from_lucas_list 10399 (6 : ZMod 10399) [(2, 1), (3, 1), (1733, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1733), ?_⟩
      reduce_mod_char
      decide

private theorem prime_46073 : Nat.Prime 46073 := by
  apply prime_from_lucas_list 46073 (5 : ZMod 46073) [(2, 3), (13, 1), (443, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 443), ?_⟩
      reduce_mod_char
      decide

private theorem prime_42793 : Nat.Prime 42793 := by
  apply prime_from_lucas_list 42793 (5 : ZMod 42793) [(2, 3), (3, 1), (1783, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1783), ?_⟩
      reduce_mod_char
      decide

private theorem prime_21397 : Nat.Prime 21397 := by
  apply prime_from_lucas_list 21397 (2 : ZMod 21397) [(2, 2), (3, 1), (1783, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1783), ?_⟩
      reduce_mod_char
      decide

private theorem prime_277213 : Nat.Prime 277213 := by
  apply prime_from_lucas_list 277213 (2 : ZMod 277213) [(2, 2), (3, 1), (13, 1), (1777, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1777), ?_⟩
      reduce_mod_char
      decide

private theorem prime_83449983817 : Nat.Prime 83449983817 := by
  apply prime_from_lucas_list 83449983817 (5 : ZMod 83449983817) [(2, 3), (3, 2), (37, 1), (113, 1), (277213, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 37), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 113), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_277213, ?_⟩
      reduce_mod_char
      decide

private theorem prime_500699902903 : Nat.Prime 500699902903 := by
  apply prime_from_lucas_list 500699902903 (3 : ZMod 500699902903) [(2, 1), (3, 1), (83449983817, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_83449983817, ?_⟩
      reduce_mod_char
      decide

private theorem prime_11047 : Nat.Prime 11047 := by
  apply prime_from_lucas_list 11047 (3 : ZMod 11047) [(2, 1), (3, 1), (7, 1), (263, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 263), ?_⟩
      reduce_mod_char
      decide

private theorem prime_50591 : Nat.Prime 50591 := by
  apply prime_from_lucas_list 50591 (7 : ZMod 50591) [(2, 1), (5, 1), (5059, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5059), ?_⟩
      reduce_mod_char
      decide

private theorem prime_303547 : Nat.Prime 303547 := by
  apply prime_from_lucas_list 303547 (2 : ZMod 303547) [(2, 1), (3, 1), (50591, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_50591, ?_⟩
      reduce_mod_char
      decide

private theorem prime_898680034013 : Nat.Prime 898680034013 := by
  apply prime_from_lucas_list 898680034013 (2 : ZMod 898680034013) [(2, 2), (67, 1), (11047, 1), (303547, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 67), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_11047, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_303547, ?_⟩
      reduce_mod_char
      decide

private theorem prime_1797360068027 : Nat.Prime 1797360068027 := by
  apply prime_from_lucas_list 1797360068027 (2 : ZMod 1797360068027) [(2, 1), (898680034013, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_898680034013, ?_⟩
      reduce_mod_char
      decide

private theorem prime_7814629721992554719390301061121 : Nat.Prime 7814629721992554719390301061121 := by
  apply prime_from_lucas_list 7814629721992554719390301061121 (6 : ZMod 7814629721992554719390301061121) [(2, 15), (5, 1), (53, 1), (500699902903, 1), (1797360068027, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 53), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_500699902903, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_1797360068027, ?_⟩
      reduce_mod_char
      decide

private theorem prime_21313 : Nat.Prime 21313 := by
  apply prime_from_lucas_list 21313 (5 : ZMod 21313) [(2, 6), (3, 2), (37, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 37), ?_⟩
      reduce_mod_char
      decide

private theorem prime_4049471 : Nat.Prime 4049471 := by
  apply prime_from_lucas_list 4049471 (17 : ZMod 4049471) [(2, 1), (5, 1), (19, 1), (21313, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 19), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_21313, ?_⟩
      reduce_mod_char
      decide

private theorem prime_17293 : Nat.Prime 17293 := by
  apply prime_from_lucas_list 17293 (7 : ZMod 17293) [(2, 2), (3, 1), (11, 1), (131, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 131), ?_⟩
      reduce_mod_char
      decide

private theorem prime_691721 : Nat.Prime 691721 := by
  apply prime_from_lucas_list 691721 (3 : ZMod 691721) [(2, 3), (5, 1), (17293, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_17293, ?_⟩
      reduce_mod_char
      decide

private theorem prime_59467 : Nat.Prime 59467 := by
  apply prime_from_lucas_list 59467 (2 : ZMod 59467) [(2, 1), (3, 1), (11, 1), (17, 1), (53, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 17), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 53), ?_⟩
      reduce_mod_char
      decide

private theorem prime_6303503 : Nat.Prime 6303503 := by
  apply prime_from_lucas_list 6303503 (5 : ZMod 6303503) [(2, 1), (53, 1), (59467, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 53), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_59467, ?_⟩
      reduce_mod_char
      decide

private theorem prime_11341367 : Nat.Prime 11341367 := by
  apply prime_from_lucas_list 11341367 (7 : ZMod 11341367) [(2, 1), (19, 1), (157, 1), (1901, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 19), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 157), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1901), ?_⟩
      reduce_mod_char
      decide

private theorem prime_395610960829107138569 : Nat.Prime 395610960829107138569 := by
  apply prime_from_lucas_list 395610960829107138569 (3 : ZMod 395610960829107138569) [(2, 3), (691721, 1), (6303503, 1), (11341367, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_691721, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_6303503, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_11341367, ?_⟩
      reduce_mod_char
      decide

private theorem prime_20765893 : Nat.Prime 20765893 := by
  apply prime_from_lucas_list 20765893 (2 : ZMod 20765893) [(2, 2), (3, 1), (7, 1), (233, 1), (1061, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 233), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 1061), ?_⟩
      reduce_mod_char
      decide

private theorem prime_14633 : Nat.Prime 14633 := by
  apply prime_from_lucas_list 14633 (3 : ZMod 14633) [(2, 3), (31, 1), (59, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 31), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 59), ?_⟩
      reduce_mod_char
      decide

private theorem prime_380459 : Nat.Prime 380459 := by
  apply prime_from_lucas_list 380459 (2 : ZMod 380459) [(2, 1), (13, 1), (14633, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_14633, ?_⟩
      reduce_mod_char
      decide

private theorem prime_41850491 : Nat.Prime 41850491 := by
  apply prime_from_lucas_list 41850491 (2 : ZMod 41850491) [(2, 1), (5, 1), (11, 1), (380459, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_380459, ?_⟩
      reduce_mod_char
      decide

private theorem prime_252028217250004271 : Nat.Prime 252028217250004271 := by
  apply prime_from_lucas_list 252028217250004271 (13 : ZMod 252028217250004271) [(2, 1), (5, 1), (29, 1), (20765893, 1), (41850491, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 29), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_20765893, ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_41850491, ?_⟩
      reduce_mod_char
      decide

private theorem prime_33033842491392559808513 : Nat.Prime 33033842491392559808513 := by
  apply prime_from_lucas_list 33033842491392559808513 (5 : ZMod 33033842491392559808513) [(2, 17), (252028217250004271, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_252028217250004271, ?_⟩
      reduce_mod_char
      decide

private theorem excluded_809 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*809) ≠ 809 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m305803 := roots 305803 prime_305803 (by decide) (by simp)
    (seed_dvd (q := 305803) (d := 809) (by reduce_mod_char) h)
  have m89 := closed 89 (by norm_num : Nat.Prime 89) (by decide) (by simp) 305803 m305803 (by decide)
  have m859 := closed 859 (by norm_num : Nat.Prime 859) (by decide) (by simp) 305803 m305803 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 89 m89 859 m859
    (by decide) (by decide)
  omega

private theorem excluded_829 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*829) ≠ 829 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m9949 := roots 9949 (by norm_num : Nat.Prime 9949) (by decide) (by simp)
    (seed_dvd (q := 9949) (d := 829) (by reduce_mod_char) h)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 9949 m9949 (by decide)

private theorem excluded_863 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*863) ≠ 863 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m5179 := roots 5179 (by norm_num : Nat.Prime 5179) (by decide) (by simp)
    (seed_dvd (q := 5179) (d := 863) (by reduce_mod_char) h)
  have m37 := closed 37 (by norm_num : Nat.Prime 37) (by decide) (by simp) 5179 m5179 (by decide)
  have m19 := closed 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 37 m37 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 5179 m5179 19 m19
    (by decide) (by decide)
  omega

private theorem excluded_881 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*881) ≠ 881 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m121579 := roots 121579 prime_121579 (by decide) (by simp)
    (seed_dvd (q := 121579) (d := 881) (by reduce_mod_char) h)
  have m6079 := closed 6079 (by norm_num : Nat.Prime 6079) (by decide) (by simp) 121579 m121579 (by decide)
  have m19 := closed 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 6079 m6079 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 6079 m6079 19 m19
    (by decide) (by decide)
  omega

private theorem excluded_883 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*883) ≠ 883 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m10597 := roots 10597 prime_10597 (by decide) (by simp)
    (seed_dvd (q := 10597) (d := 883) (by reduce_mod_char) h)
  have m757 := closed 757 (by norm_num : Nat.Prime 757) (by decide) (by simp) 10597 m10597 (by decide)
  have m379 := closed 379 (by norm_num : Nat.Prime 379) (by decide) (by simp) 757 m757 (by decide)
  have m19 := closed 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 379 m379 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 379 m379 19 m19
    (by decide) (by decide)
  omega

private theorem excluded_887 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*887) ≠ 887 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m5323 := roots 5323 (by norm_num : Nat.Prime 5323) (by decide) (by simp)
    (seed_dvd (q := 5323) (d := 887) (by reduce_mod_char) h)
  exact noSquare 11 (by norm_num : Nat.Prime 11) (by decide) (by simp) 5323 m5323 (by decide)

private theorem excluded_911 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*911) ≠ 911 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m32797 := roots 32797 prime_32797 (by decide) (by simp)
    (seed_dvd (q := 32797) (d := 911) (by reduce_mod_char) h)
  exact noSquare 23 (by norm_num : Nat.Prime 23) (by decide) (by simp) 32797 m32797 (by decide)

private theorem excluded_916 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*916) ≠ 916 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m108089 := roots 108089 prime_108089 (by decide) (by simp)
    (seed_dvd (q := 108089) (d := 916) (by reduce_mod_char) h)
  have m1201 := closed 1201 (by norm_num : Nat.Prime 1201) (by decide) (by simp) 108089 m108089 (by decide)
  have m601 := closed 601 (by norm_num : Nat.Prime 601) (by decide) (by simp) 1201 m1201 (by decide)
  have m41 := roots 41 (by norm_num : Nat.Prime 41) (by decide) (by simp)
    (seed_dvd (q := 41) (d := 916) (by reduce_mod_char) h)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 601 m601 41 m41
    (by decide) (by decide)
  omega

private theorem excluded_919 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*919) ≠ 919 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m1003549 := roots 1003549 prime_1003549 (by decide) (by simp)
    (seed_dvd (q := 1003549) (d := 919) (by reduce_mod_char) h)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 1003549 m1003549 (by decide)

private theorem excluded_932 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*932) ≠ 932 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m359753 := roots 359753 prime_359753 (by decide) (by simp)
    (seed_dvd (q := 359753) (d := 932) (by reduce_mod_char) h)
  have m3527 := closed 3527 (by norm_num : Nat.Prime 3527) (by decide) (by simp) 359753 m359753 (by decide)
  exact noSquare 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 3527 m3527 (by decide)

private theorem excluded_937 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*937) ≠ 937 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m5623 := roots 5623 (by norm_num : Nat.Prime 5623) (by decide) (by simp)
    (seed_dvd (q := 5623) (d := 937) (by reduce_mod_char) h)
  have m37 := closed 37 (by norm_num : Nat.Prime 37) (by decide) (by simp) 5623 m5623 (by decide)
  have he := unique 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 5623 m5623 37 m37
    (by decide) (by decide)
  omega

private theorem excluded_967 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*967) ≠ 967 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m133447 := roots 133447 prime_133447 (by decide) (by simp)
    (seed_dvd (q := 133447) (d := 967) (by reduce_mod_char) h)
  have m2383 := closed 2383 (by norm_num : Nat.Prime 2383) (by decide) (by simp) 133447 m133447 (by decide)
  have m149 := closed 149 (by norm_num : Nat.Prime 149) (by decide) (by simp) 2383 m2383 (by decide)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 149 m149 (by decide)

private theorem excluded_977 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*977) ≠ 977 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m580339 := roots 580339 prime_580339 (by decide) (by simp)
    (seed_dvd (q := 580339) (d := 977) (by reduce_mod_char) h)
  have m29017 := closed 29017 prime_29017 (by decide) (by simp) 580339 m580339 (by decide)
  have m1319 := closed 1319 (by norm_num : Nat.Prime 1319) (by decide) (by simp) 29017 m29017 (by decide)
  have he := unique 11 (by norm_num : Nat.Prime 11) (by decide) (by simp) 29017 m29017 1319 m1319
    (by decide) (by decide)
  omega

private theorem excluded_1013 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1013) ≠ 1013 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m6079 := roots 6079 (by norm_num : Nat.Prime 6079) (by decide) (by simp)
    (seed_dvd (q := 6079) (d := 1013) (by reduce_mod_char) h)
  have m19 := closed 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 6079 m6079 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 6079 m6079 19 m19
    (by decide) (by decide)
  omega

private theorem excluded_1028 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1028) ≠ 1028 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m518113 := roots 518113 prime_518113 (by decide) (by simp)
    (seed_dvd (q := 518113) (d := 1028) (by reduce_mod_char) h)
  have m8933 := closed 8933 (by norm_num : Nat.Prime 8933) (by decide) (by simp) 518113 m518113 (by decide)
  have m1489 := closed 1489 (by norm_num : Nat.Prime 1489) (by decide) (by simp) 8933 m8933 (by decide)
  have m149 := closed 149 (by norm_num : Nat.Prime 149) (by decide) (by simp) 1489 m1489 (by decide)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 149 m149 (by decide)

private theorem excluded_1061 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1061) ≠ 1061 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m827581 := roots 827581 prime_827581 (by decide) (by simp)
    (seed_dvd (q := 827581) (d := 1061) (by reduce_mod_char) h)
  have m59113 := closed 59113 prime_59113 (by decide) (by simp) 827581 m827581 (by decide)
  have m2687 := closed 2687 (by norm_num : Nat.Prime 2687) (by decide) (by simp) 59113 m59113 (by decide)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 827581 m827581 2687 m2687
    (by decide) (by decide)
  omega

private theorem excluded_1084 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1084) ≠ 1084 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m153929 := roots 153929 prime_153929 (by decide) (by simp)
    (seed_dvd (q := 153929) (d := 1084) (by reduce_mod_char) h)
  have m41 := roots 41 (by norm_num : Nat.Prime 41) (by decide) (by simp)
    (seed_dvd (q := 41) (d := 1084) (by reduce_mod_char) h)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 153929 m153929 41 m41
    (by decide) (by decide)
  omega

private theorem excluded_1108 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1108) ≠ 1108 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m1555633 := roots 1555633 prime_1555633 (by decide) (by simp)
    (seed_dvd (q := 1555633) (d := 1108) (by reduce_mod_char) h)
  have m777817 := closed 777817 prime_777817 (by decide) (by simp) 1555633 m1555633 (by decide)
  have m22877 := closed 22877 prime_22877 (by decide) (by simp) 777817 m777817 (by decide)
  exact spare 41 (by norm_num : Nat.Prime 41) (by decide) (by simp)
    (seed_dvd (q := 41) (d := 1108) (by reduce_mod_char) h) 22877 m22877 (by decide)

private theorem excluded_1129 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1129) ≠ 1129 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m223543 := roots 223543 prime_223543 (by decide) (by simp)
    (seed_dvd (q := 223543) (d := 1129) (by reduce_mod_char) h)
  have m27943 := closed 27943 prime_27943 (by decide) (by simp) 223543 m223543 (by decide)
  have m499 := closed 499 (by norm_num : Nat.Prime 499) (by decide) (by simp) 27943 m27943 (by decide)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 499 m499 (by decide)

private theorem excluded_1151 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1151) ≠ 1151 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m883969 := roots 883969 prime_883969 (by decide) (by simp)
    (seed_dvd (q := 883969) (d := 1151) (by reduce_mod_char) h)
  have m88397 := closed 88397 prime_88397 (by decide) (by simp) 883969 m883969 (by decide)
  have m1637 := closed 1637 (by norm_num : Nat.Prime 1637) (by decide) (by simp) 88397 m88397 (by decide)
  have m13 := closed 13 (by norm_num : Nat.Prime 13) (by decide) (by simp) 1637 m1637 (by decide)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 1637 m1637 13 m13
    (by decide) (by decide)
  omega

private theorem excluded_1171 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1171) ≠ 1171 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m7027 := roots 7027 (by norm_num : Nat.Prime 7027) (by decide) (by simp)
    (seed_dvd (q := 7027) (d := 1171) (by reduce_mod_char) h)
  have m251 := closed 251 (by norm_num : Nat.Prime 251) (by decide) (by simp) 7027 m7027 (by decide)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 7027 m7027 251 m251
    (by decide) (by decide)
  omega

private theorem excluded_1217 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1217) ≠ 1217 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m1752481 := roots 1752481 prime_1752481 (by decide) (by simp)
    (seed_dvd (q := 1752481) (d := 1217) (by reduce_mod_char) h)
  have m3491 := closed 3491 (by norm_num : Nat.Prime 3491) (by decide) (by simp) 1752481 m1752481 (by decide)
  have m97 := closed 97 (by norm_num : Nat.Prime 97) (by decide) (by simp) 3491 m3491 (by decide)
  exact noSquare 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 97 m97 (by decide)

private theorem excluded_1228 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1228) ≠ 1228 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m27017 := roots 27017 prime_27017 (by decide) (by simp)
    (seed_dvd (q := 27017) (d := 1228) (by reduce_mod_char) h)
  have m19 := closed 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 27017 m27017 (by decide)
  have m79 := closed 79 (by norm_num : Nat.Prime 79) (by decide) (by simp) 27017 m27017 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 19 m19 79 m79
    (by decide) (by decide)
  omega

private theorem excluded_1277 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1277) ≠ 1277 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m30649 := roots 30649 prime_30649 (by decide) (by simp)
    (seed_dvd (q := 30649) (d := 1277) (by reduce_mod_char) h)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 30649 m30649 (by decide)

private theorem excluded_1279 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1279) ≠ 1279 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m53719 := roots 53719 prime_53719 (by decide) (by simp)
    (seed_dvd (q := 53719) (d := 1279) (by reduce_mod_char) h)
  have m79 := closed 79 (by norm_num : Nat.Prime 79) (by decide) (by simp) 53719 m53719 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 53719 m53719 79 m79
    (by decide) (by decide)
  omega

private theorem excluded_1283 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1283) ≠ 1283 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m585049 := roots 585049 prime_585049 (by decide) (by simp)
    (seed_dvd (q := 585049) (d := 1283) (by reduce_mod_char) h)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 585049 m585049 (by decide)

private theorem excluded_1297 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1297) ≠ 1297 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m178987 := roots 178987 prime_178987 (by decide) (by simp)
    (seed_dvd (q := 178987) (d := 1297) (by reduce_mod_char) h)
  have m1543 := closed 1543 (by norm_num : Nat.Prime 1543) (by decide) (by simp) 178987 m178987 (by decide)
  have m193 := closed 193 (by norm_num : Nat.Prime 193) (by decide) (by simp) 1543 m1543 (by decide)
  have m97 := closed 97 (by norm_num : Nat.Prime 97) (by decide) (by simp) 193 m193 (by decide)
  exact noSquare 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 97 m97 (by decide)

private theorem excluded_1327 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1327) ≠ 1327 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m7963 := roots 7963 (by norm_num : Nat.Prime 7963) (by decide) (by simp)
    (seed_dvd (q := 7963) (d := 1327) (by reduce_mod_char) h)
  have m181 := closed 181 (by norm_num : Nat.Prime 181) (by decide) (by simp) 7963 m7963 (by decide)
  have m13 := closed 13 (by norm_num : Nat.Prime 13) (by decide) (by simp) 181 m181 (by decide)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 181 m181 13 m13
    (by decide) (by decide)
  omega

private theorem excluded_1367 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1367) ≠ 1367 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m123031 := roots 123031 prime_123031 (by decide) (by simp)
    (seed_dvd (q := 123031) (d := 1367) (by reduce_mod_char) h)
  exact noSquare 13 (by norm_num : Nat.Prime 13) (by decide) (by simp) 123031 m123031 (by decide)

private theorem excluded_1373 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1373) ≠ 1373 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m49429 := roots 49429 prime_49429 (by decide) (by simp)
    (seed_dvd (q := 49429) (d := 1373) (by reduce_mod_char) h)
  have m4943 := closed 4943 (by norm_num : Nat.Prime 4943) (by decide) (by simp) 49429 m49429 (by decide)
  have m103 := closed 103 (by norm_num : Nat.Prime 103) (by decide) (by simp) 4943 m4943 (by decide)
  have m13 := closed 13 (by norm_num : Nat.Prime 13) (by decide) (by simp) 103 m103 (by decide)
  have m16477 := roots 16477 prime_16477 (by decide) (by simp)
    (seed_dvd (q := 16477) (d := 1373) (by reduce_mod_char) h)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 13 m13 16477 m16477
    (by decide) (by decide)
  omega

private theorem excluded_1388 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1388) ≠ 1388 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m16657 := roots 16657 prime_16657 (by decide) (by simp)
    (seed_dvd (q := 16657) (d := 1388) (by reduce_mod_char) h)
  have m8329 := closed 8329 (by norm_num : Nat.Prime 8329) (by decide) (by simp) 16657 m16657 (by decide)
  exact noSquare 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 8329 m8329 (by decide)

private theorem excluded_1396 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1396) ≠ 1396 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m184273 := roots 184273 prime_184273 (by decide) (by simp)
    (seed_dvd (q := 184273) (d := 1396) (by reduce_mod_char) h)
  have m199 := closed 199 (by norm_num : Nat.Prime 199) (by decide) (by simp) 184273 m184273 (by decide)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 199 m199 (by decide)

private theorem excluded_1412 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1412) ≠ 1412 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m443369 := roots 443369 prime_443369 (by decide) (by simp)
    (seed_dvd (q := 443369) (d := 1412) (by reduce_mod_char) h)
  have m14779 := closed 14779 prime_14779 (by decide) (by simp) 443369 m443369 (by decide)
  have m739 := closed 739 (by norm_num : Nat.Prime 739) (by decide) (by simp) 14779 m14779 (by decide)
  have m37 := closed 37 (by norm_num : Nat.Prime 37) (by decide) (by simp) 739 m739 (by decide)
  have m19 := closed 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 37 m37 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 739 m739 19 m19
    (by decide) (by decide)
  omega

private theorem excluded_1451 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1451) ≠ 1451 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m8707 := roots 8707 (by norm_num : Nat.Prime 8707) (by decide) (by simp)
    (seed_dvd (q := 8707) (d := 1451) (by reduce_mod_char) h)
  have m311 := closed 311 (by norm_num : Nat.Prime 311) (by decide) (by simp) 8707 m8707 (by decide)
  have m13 := closed 13 (by norm_num : Nat.Prime 13) (by decide) (by simp) 311 m311 (by decide)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 8707 m8707 13 m13
    (by decide) (by decide)
  omega

private theorem excluded_1468 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1468) ≠ 1468 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m155609 := roots 155609 prime_155609 (by decide) (by simp)
    (seed_dvd (q := 155609) (d := 1468) (by reduce_mod_char) h)
  have m13 := closed 13 (by norm_num : Nat.Prime 13) (by decide) (by simp) 155609 m155609 (by decide)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 155609 m155609 13 m13
    (by decide) (by decide)
  omega

private theorem excluded_1481 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1481) ≠ 1481 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m1244041 := roots 1244041 prime_1244041 (by decide) (by simp)
    (seed_dvd (q := 1244041) (d := 1481) (by reduce_mod_char) h)
  have m29 := closed 29 (by norm_num : Nat.Prime 29) (by decide) (by simp) 1244041 m1244041 (by decide)
  have m89 := closed 89 (by norm_num : Nat.Prime 89) (by decide) (by simp) 1244041 m1244041 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 29 m29 89 m89
    (by decide) (by decide)
  omega

private theorem excluded_1532 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1532) ≠ 1532 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m680209 := roots 680209 prime_680209 (by decide) (by simp)
    (seed_dvd (q := 680209) (d := 1532) (by reduce_mod_char) h)
  have m251 := closed 251 (by norm_num : Nat.Prime 251) (by decide) (by simp) 680209 m680209 (by decide)
  have m41 := roots 41 (by norm_num : Nat.Prime 41) (by decide) (by simp)
    (seed_dvd (q := 41) (d := 1532) (by reduce_mod_char) h)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 251 m251 41 m41
    (by decide) (by decide)
  omega

private theorem excluded_1604 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1604) ≠ 1604 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m692929 := roots 692929 prime_692929 (by decide) (by simp)
    (seed_dvd (q := 692929) (d := 1604) (by reduce_mod_char) h)
  have m19 := closed 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 692929 m692929 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 692929 m692929 19 m19
    (by decide) (by decide)
  omega

private theorem excluded_1609 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1609) ≠ 1609 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m308929 := roots 308929 prime_308929 (by decide) (by simp)
    (seed_dvd (q := 308929) (d := 1609) (by reduce_mod_char) h)
  have m30893 := closed 30893 prime_30893 (by decide) (by simp) 308929 m308929 (by decide)
  have m19 := closed 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 30893 m30893 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 308929 m308929 19 m19
    (by decide) (by decide)
  omega

private theorem excluded_1621 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1621) ≠ 1621 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m29179 := roots 29179 prime_29179 (by decide) (by simp)
    (seed_dvd (q := 29179) (d := 1621) (by reduce_mod_char) h)
  have m1459 := closed 1459 (by norm_num : Nat.Prime 1459) (by decide) (by simp) 29179 m29179 (by decide)
  have m73 := closed 73 (by norm_num : Nat.Prime 73) (by decide) (by simp) 1459 m1459 (by decide)
  have m37 := closed 37 (by norm_num : Nat.Prime 37) (by decide) (by simp) 73 m73 (by decide)
  have m19 := closed 19 (by norm_num : Nat.Prime 19) (by decide) (by simp) 37 m37 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 1459 m1459 19 m19
    (by decide) (by decide)
  omega

private theorem excluded_1667 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1667) ≠ 1667 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m90019 := roots 90019 prime_90019 (by decide) (by simp)
    (seed_dvd (q := 90019) (d := 1667) (by reduce_mod_char) h)
  have m643 := closed 643 (by norm_num : Nat.Prime 643) (by decide) (by simp) 90019 m90019 (by decide)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 90019 m90019 643 m643
    (by decide) (by decide)
  omega

private theorem excluded_1684 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1684) ≠ 1684 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m37049 := roots 37049 prime_37049 (by decide) (by simp)
    (seed_dvd (q := 37049) (d := 1684) (by reduce_mod_char) h)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 37049 m37049 (by decide)

private theorem excluded_1693 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1693) ≠ 1693 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m1797967 := roots 1797967 prime_1797967 (by decide) (by simp)
    (seed_dvd (q := 1797967) (d := 1693) (by reduce_mod_char) h)
  have m1091 := closed 1091 (by norm_num : Nat.Prime 1091) (by decide) (by simp) 1797967 m1797967 (by decide)
  have m13 := closed 13 (by norm_num : Nat.Prime 13) (by decide) (by simp) 1091 m1091 (by decide)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 1091 m1091 13 m13
    (by decide) (by decide)
  omega

private theorem excluded_1724 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1724) ≠ 1724 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m3449 := roots 3449 (by norm_num : Nat.Prime 3449) (by decide) (by simp)
    (seed_dvd (q := 3449) (d := 1724) (by reduce_mod_char) h)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 3449 m3449 (by decide)

private theorem excluded_1732 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1732) ≠ 1732 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m329081 := roots 329081 prime_329081 (by decide) (by simp)
    (seed_dvd (q := 329081) (d := 1732) (by reduce_mod_char) h)
  have m13 := closed 13 (by norm_num : Nat.Prime 13) (by decide) (by simp) 329081 m329081 (by decide)
  have m41 := roots 41 (by norm_num : Nat.Prime 41) (by decide) (by simp)
    (seed_dvd (q := 41) (d := 1732) (by reduce_mod_char) h)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 13 m13 41 m41
    (by decide) (by decide)
  omega

private theorem excluded_1733 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1733) ≠ 1733 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m10399 := roots 10399 prime_10399 (by decide) (by simp)
    (seed_dvd (q := 10399) (d := 1733) (by reduce_mod_char) h)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 10399 m10399 (by decide)

private theorem excluded_1772 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1772) ≠ 1772 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m46073 := roots 46073 prime_46073 (by decide) (by simp)
    (seed_dvd (q := 46073) (d := 1772) (by reduce_mod_char) h)
  have m41 := roots 41 (by norm_num : Nat.Prime 41) (by decide) (by simp)
    (seed_dvd (q := 41) (d := 1772) (by reduce_mod_char) h)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 46073 m46073 41 m41
    (by decide) (by decide)
  omega

private theorem excluded_1783 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1783) ≠ 1783 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m42793 := roots 42793 prime_42793 (by decide) (by simp)
    (seed_dvd (q := 42793) (d := 1783) (by reduce_mod_char) h)
  have m21397 := closed 21397 prime_21397 (by decide) (by simp) 42793 m42793 (by decide)
  have m823 := closed 823 (by norm_num : Nat.Prime 823) (by decide) (by simp) 21397 m21397 (by decide)
  have m103 := closed 103 (by norm_num : Nat.Prime 103) (by decide) (by simp) 823 m823 (by decide)
  have he := unique 13 (by norm_num : Nat.Prime 13) (by decide) (by simp) 21397 m21397 103 m103
    (by decide) (by decide)
  omega

private theorem excluded_1796 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*1796) ≠ 1796 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m3593 := roots 3593 (by norm_num : Nat.Prime 3593) (by decide) (by simp)
    (seed_dvd (q := 3593) (d := 1796) (by reduce_mod_char) h)
  have m599 := closed 599 (by norm_num : Nat.Prime 599) (by decide) (by simp) 3593 m3593 (by decide)
  exact noSquare 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 599 m599 (by decide)

private theorem excluded_16384 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*16384) ≠ 16384 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m7814629721992554719390301061121 := roots 7814629721992554719390301061121 prime_7814629721992554719390301061121 (by decide) (by simp)
    (seed_dvd (q := 7814629721992554719390301061121) (d := 16384) (by reduce_mod_char) h)
  have m4049471 := closed 4049471 prime_4049471 (by decide) (by simp) 7814629721992554719390301061121 m7814629721992554719390301061121 (by decide)
  have m395610960829107138569 := closed 395610960829107138569 prime_395610960829107138569 (by decide) (by simp) 7814629721992554719390301061121 m7814629721992554719390301061121 (by decide)
  have he := unique 7 (by norm_num : Nat.Prime 7) (by decide) (by simp) 4049471 m4049471 395610960829107138569 m395610960829107138569
    (by decide) (by decide)
  omega

private theorem excluded_65536 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ q ∈ P, (q+1) = 2^(a+1)*3^e*∏ q ∈ P, q) :
    e % (2*65536) ≠ 65536 := by
  intro h
  obtain ⟨closed, _, unique, _, _, noSquare, roots, spare⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have m33033842491392559808513 := roots 33033842491392559808513 prime_33033842491392559808513 (by decide) (by simp)
    (seed_dvd (q := 33033842491392559808513) (d := 65536) (by reduce_mod_char) h)
  have m5189 := closed 5189 (by norm_num : Nat.Prime 5189) (by decide) (by simp) 33033842491392559808513 m33033842491392559808513 (by decide)
  have m173 := closed 173 (by norm_num : Nat.Prime 173) (by decide) (by simp) 5189 m5189 (by decide)
  have m29 := closed 29 (by norm_num : Nat.Prime 29) (by decide) (by simp) 173 m173 (by decide)
  have he := unique 5 (by norm_num : Nat.Prime 5) (by decide) (by simp) 5189 m5189 29 m29
    (by decide) (by decide)
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 2 = 1 →
    (∀ d ∈ ({809, 829, 863, 881, 883, 887, 911, 919, 937, 967, 977, 1013, 1061, 1129, 1151, 1171, 1217, 1277, 1279, 1283, 1297, 1327, 1367, 1373, 1451, 1481, 1609, 1621, 1667, 1693, 1733, 1783} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, ¬4 ∣ q+1 → ¬((q+1)/2).Prime → q ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 8 = 4 →
    (∀ d ∈ ({916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, ¬4 ∣ q+1 → ¬((q+1)/2).Prime → q ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 8 = 0 →
    (∀ d ∈ ({16384, 65536} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, ¬4 ∣ q+1 → ¬((q+1)/2).Prime → q ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hrep hlo hmod hE hA1 hA2 q hq h4 hhalf
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hprime := Nat.prime_of_mem_primeFactors hr
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hrep r).mp ⟨hprime, hr2, (hprime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3pos : 0 < n.factorization 3 := by omega
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos h3pos.ne', hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3mem (by decide) hs
  have r1 : ∀ d ∈ ({809, 829, 863, 881, 883, 887, 911, 919, 937, 967, 977, 1013, 1061, 1129, 1151, 1171, 1217, 1277, 1279, 1283, 1297, 1327, 1367, 1373, 1451, 1481, 1609, 1621, 1667, 1693, 1733, 1783} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excluded_809 hP balance
    · exact excluded_829 hP balance
    · exact excluded_863 hP balance
    · exact excluded_881 hP balance
    · exact excluded_883 hP balance
    · exact excluded_887 hP balance
    · exact excluded_911 hP balance
    · exact excluded_919 hP balance
    · exact excluded_937 hP balance
    · exact excluded_967 hP balance
    · exact excluded_977 hP balance
    · exact excluded_1013 hP balance
    · exact excluded_1061 hP balance
    · exact excluded_1129 hP balance
    · exact excluded_1151 hP balance
    · exact excluded_1171 hP balance
    · exact excluded_1217 hP balance
    · exact excluded_1277 hP balance
    · exact excluded_1279 hP balance
    · exact excluded_1283 hP balance
    · exact excluded_1297 hP balance
    · exact excluded_1327 hP balance
    · exact excluded_1367 hP balance
    · exact excluded_1373 hP balance
    · exact excluded_1451 hP balance
    · exact excluded_1481 hP balance
    · exact excluded_1609 hP balance
    · exact excluded_1621 hP balance
    · exact excluded_1667 hP balance
    · exact excluded_1693 hP balance
    · exact excluded_1733 hP balance
    · exact excluded_1783 hP balance
  have r2 : ∀ d ∈ ({916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excluded_916 hP balance
    · exact excluded_932 hP balance
    · exact excluded_1028 hP balance
    · exact excluded_1084 hP balance
    · exact excluded_1108 hP balance
    · exact excluded_1228 hP balance
    · exact excluded_1388 hP balance
    · exact excluded_1396 hP balance
    · exact excluded_1412 hP balance
    · exact excluded_1468 hP balance
    · exact excluded_1532 hP balance
    · exact excluded_1604 hP balance
    · exact excluded_1684 hP balance
    · exact excluded_1724 hP balance
    · exact excluded_1732 hP balance
    · exact excluded_1772 hP balance
    · exact excluded_1796 hP balance
  have r3 : ∀ d ∈ ({16384, 65536} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact excluded_16384 hP balance
    · exact excluded_65536 hP balance
  by_cases ho : n.factorization 3 % 2 = 1
  · exact (h1 n hn hrep hlo ho r1 hE hA1 hA2 q hq h4 hhalf).trans (le_max_left _ _)
  by_cases hlow : n.factorization 3 % 8 = 4
  · exact (h2 n hn hrep hlo hlow r2 hE hA1 hA2 q hq h4 hhalf).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hhigh : n.factorization 3 % 8 = 0 := by omega
  exact (h3 n hn hrep hlo hhigh r3 hE hA1 hA2 q hq h4 hhalf).trans
    ((le_max_right _ _).trans (le_max_right _ _))


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2
