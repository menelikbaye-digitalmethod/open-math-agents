import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2
import Mathlib.Data.List.Prime

/-!
Exclude the six exact dyadic levels 16, 17, 22, 23, 24 and 27 in the
branch with 41 as the unique repeated odd prime. Short successor chains
sieve odd multipliers at the three remaining levels. The factors for
levels 16 and 17 are from FactorDB. The other certificates are from a
modular search. The unitary balance and donor lemmas are from PR #51720.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1

open Finset OMA.FortyOneLevels
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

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

private theorem forbid_donor {a e d q p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41)
    (hm : (41 : ZMod q)^d + 1 = 0)
    (hbad : p ∈ P → False) (hpath : q ∈ P → p ∈ P) :
    e % (2 * d) ≠ d := by
  intro hres
  have hFacts := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hseed := hFacts.2.2.2.2.2.2.1
  exact hbad (hpath (hseed q hq hq2 (by simpa using hq41) (root_to_core_general hres hm)))


private theorem prime_14207 : Nat.Prime 14207 := by
  apply prime_from_lucas_list 14207 (5 : ZMod 14207) [(2, 1), (7103, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7103), ?_⟩
      reduce_mod_char
      decide

private theorem prime_113657 : Nat.Prime 113657 := by
  apply prime_from_lucas_list 113657 (3 : ZMod 113657) [(2, 3), (14207, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_14207, ?_⟩
      reduce_mod_char
      decide

private theorem prime_3409711 : Nat.Prime 3409711 := by
  apply prime_from_lucas_list 3409711 (3 : ZMod 3409711) [(2, 1), (3, 1), (5, 1), (113657, 1)]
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
    · refine ⟨prime_113657, ?_⟩
      reduce_mod_char
      decide

private theorem prime_504637229 : Nat.Prime 504637229 := by
  apply prime_from_lucas_list 504637229 (2 : ZMod 504637229) [(2, 2), (37, 1), (3409711, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 37), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_3409711, ?_⟩
      reduce_mod_char
      decide

private theorem prime_1009274459 : Nat.Prime 1009274459 := by
  apply prime_from_lucas_list 1009274459 (2 : ZMod 1009274459) [(2, 1), (504637229, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_504637229, ?_⟩
      reduce_mod_char
      decide

private theorem prime_132287621890049 : Nat.Prime 132287621890049 := by
  apply prime_from_lucas_list 132287621890049 (3 : ZMod 132287621890049) [(2, 17), (1009274459, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_1009274459, ?_⟩
      reduce_mod_char
      decide

private theorem prime_21342453761 : Nat.Prime 21342453761 := by
  apply prime_from_lucas_list 21342453761 (3 : ZMod 21342453761) [(2, 18), (5, 1), (19, 1), (857, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 857), ?_⟩
      reduce_mod_char
      decide

private theorem prime_154057 : Nat.Prime 154057 := by
  apply prime_from_lucas_list 154057 (5 : ZMod 154057) [(2, 3), (3, 1), (7, 2), (131, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 131), ?_⟩
      reduce_mod_char
      decide

private theorem prime_3876971347969 : Nat.Prime 3876971347969 := by
  apply prime_from_lucas_list 3876971347969 (7 : ZMod 3876971347969) [(2, 23), (3, 1), (154057, 1)]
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
    · refine ⟨prime_154057, ?_⟩
      reduce_mod_char
      decide

private theorem prime_242147 : Nat.Prime 242147 := by
  apply prime_from_lucas_list 242147 (2 : ZMod 242147) [(2, 1), (41, 1), (2953, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 41), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 2953), ?_⟩
      reduce_mod_char
      decide

private theorem prime_654070956163073 : Nat.Prime 654070956163073 := by
  apply prime_from_lucas_list 654070956163073 (3 : ZMod 654070956163073) [(2, 24), (7, 1), (23, 1), (242147, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 23), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_242147, ?_⟩
      reduce_mod_char
      decide

private theorem prime_9688640913409 : Nat.Prime 9688640913409 := by
  apply prime_from_lucas_list 9688640913409 (11 : ZMod 9688640913409) [(2, 28), (3, 1), (53, 1), (227, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 53), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 227), ?_⟩
      reduce_mod_char
      decide

private theorem prime_224698461847553 : Nat.Prime 224698461847553 := by
  apply prime_from_lucas_list 224698461847553 (3 : ZMod 224698461847553) [(2, 28), (7, 2), (11, 1), (1553, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 1553), ?_⟩
      reduce_mod_char
      decide

private theorem prime_243219300353 : Nat.Prime 243219300353 := by
  apply prime_from_lucas_list 243219300353 (3 : ZMod 243219300353) [(2, 24), (7, 1), (19, 1), (109, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 109), ?_⟩
      reduce_mod_char
      decide

private theorem prime_5158993921 : Nat.Prime 5158993921 := by
  apply prime_from_lucas_list 5158993921 (31 : ZMod 5158993921) [(2, 23), (3, 1), (5, 1), (41, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 41), ?_⟩
      reduce_mod_char
      decide

private theorem prime_22037 : Nat.Prime 22037 := by
  apply prime_from_lucas_list 22037 (2 : ZMod 22037) [(2, 2), (7, 1), (787, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 787), ?_⟩
      reduce_mod_char
      decide

private theorem prime_174222999553 : Nat.Prime 174222999553 := by
  apply prime_from_lucas_list 174222999553 (5 : ZMod 174222999553) [(2, 23), (3, 1), (7, 1), (23, 1), (43, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 23), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 43), ?_⟩
      reduce_mod_char
      decide

private theorem prime_23689 : Nat.Prime 23689 := by
  apply prime_from_lucas_list 23689 (11 : ZMod 23689) [(2, 3), (3, 2), (7, 1), (47, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 47), ?_⟩
      reduce_mod_char
      decide

private theorem prime_236891 : Nat.Prime 236891 := by
  apply prime_from_lucas_list 236891 (2 : ZMod 236891) [(2, 1), (5, 1), (23689, 1)]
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
    · refine ⟨prime_23689, ?_⟩
      reduce_mod_char
      decide

private theorem prime_1895129 : Nat.Prime 1895129 := by
  apply prime_from_lucas_list 1895129 (3 : ZMod 1895129) [(2, 3), (236891, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_236891, ?_⟩
      reduce_mod_char
      decide

private theorem prime_534426379 : Nat.Prime 534426379 := by
  apply prime_from_lucas_list 534426379 (11 : ZMod 534426379) [(2, 1), (3, 1), (47, 1), (1895129, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 47), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨prime_1895129, ?_⟩
      reduce_mod_char
      decide

private theorem prime_260332060673 : Nat.Prime 260332060673 := by
  apply prime_from_lucas_list 260332060673 (3 : ZMod 260332060673) [(2, 24), (59, 1), (263, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 263), ?_⟩
      reduce_mod_char
      decide

private theorem prime_918552577 : Nat.Prime 918552577 := by
  apply prime_from_lucas_list 918552577 (5 : ZMod 918552577) [(2, 22), (3, 1), (73, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 73), ?_⟩
      reduce_mod_char
      decide

private theorem prime_459276289 : Nat.Prime 459276289 := by
  apply prime_from_lucas_list 459276289 (11 : ZMod 459276289) [(2, 21), (3, 1), (73, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 73), ?_⟩
      reduce_mod_char
      decide

private theorem prime_53263466497 : Nat.Prime 53263466497 := by
  apply prime_from_lucas_list 53263466497 (7 : ZMod 53263466497) [(2, 22), (3, 2), (17, 1), (83, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 17), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 83), ?_⟩
      reduce_mod_char
      decide

private theorem prime_186646529 : Nat.Prime 186646529 := by
  apply prime_from_lucas_list 186646529 (3 : ZMod 186646529) [(2, 21), (89, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 89), ?_⟩
      reduce_mod_char
      decide

private theorem prime_38331744257 : Nat.Prime 38331744257 := by
  apply prime_from_lucas_list 38331744257 (5 : ZMod 38331744257) [(2, 22), (13, 1), (19, 1), (37, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 19), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 37), ?_⟩
      reduce_mod_char
      decide

private theorem prime_155189249 : Nat.Prime 155189249 := by
  apply prime_from_lucas_list 155189249 (6 : ZMod 155189249) [(2, 22), (37, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 37), ?_⟩
      reduce_mod_char
      decide

private theorem prime_514620129281 : Nat.Prime 514620129281 := by
  apply prime_from_lucas_list 514620129281 (6 : ZMod 514620129281) [(2, 22), (5, 1), (53, 1), (463, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 53), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 463), ?_⟩
      reduce_mod_char
      decide

private theorem prime_516822138881 : Nat.Prime 516822138881 := by
  apply prime_from_lucas_list 516822138881 (3 : ZMod 516822138881) [(2, 24), (5, 1), (61, 1), (101, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 61), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 101), ?_⟩
      reduce_mod_char
      decide

private theorem prime_595591169 : Nat.Prime 595591169 := by
  apply prime_from_lucas_list 595591169 (3 : ZMod 595591169) [(2, 23), (71, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 71), ?_⟩
      reduce_mod_char
      decide

private theorem prime_7348420609 : Nat.Prime 7348420609 := by
  apply prime_from_lucas_list 7348420609 (11 : ZMod 7348420609) [(2, 25), (3, 1), (73, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 73), ?_⟩
      reduce_mod_char
      decide

private theorem prime_4106223617 : Nat.Prime 4106223617 := by
  apply prime_from_lucas_list 4106223617 (3 : ZMod 4106223617) [(2, 22), (11, 1), (89, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 89), ?_⟩
      reduce_mod_char
      decide

private theorem prime_24817696769 : Nat.Prime 24817696769 := by
  apply prime_from_lucas_list 24817696769 (3 : ZMod 24817696769) [(2, 22), (61, 1), (97, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 61), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 97), ?_⟩
      reduce_mod_char
      decide

private theorem prime_13708327649281 : Nat.Prime 13708327649281 := by
  apply prime_from_lucas_list 13708327649281 (13 : ZMod 13708327649281) [(2, 27), (3, 1), (5, 1), (11, 1), (619, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 619), ?_⟩
      reduce_mod_char
      decide

private theorem prime_13751 : Nat.Prime 13751 := by
  apply prime_from_lucas_list 13751 (11 : ZMod 13751) [(2, 1), (5, 4), (11, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 11), ?_⟩
      reduce_mod_char
      decide

private theorem prime_10406571540481 : Nat.Prime 10406571540481 := by
  apply prime_from_lucas_list 10406571540481 (11 : ZMod 10406571540481) [(2, 27), (3, 2), (5, 1), (1723, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 1723), ?_⟩
      reduce_mod_char
      decide

private theorem prime_213977 : Nat.Prime 213977 := by
  apply prime_from_lucas_list 213977 (5 : ZMod 213977) [(2, 3), (7, 1), (3821, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 7), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 3821), ?_⟩
      reduce_mod_char
      decide

private theorem prime_11341398017 : Nat.Prime 11341398017 := by
  apply prime_from_lucas_list 11341398017 (3 : ZMod 11341398017) [(2, 26), (13, 2)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      reduce_mod_char
      decide

private theorem prime_2281701377 : Nat.Prime 2281701377 := by
  apply prime_from_lucas_list 2281701377 (3 : ZMod 2281701377) [(2, 27), (17, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 17), ?_⟩
      reduce_mod_char
      decide

private theorem prime_4630511617 : Nat.Prime 4630511617 := by
  apply prime_from_lucas_list 4630511617 (5 : ZMod 4630511617) [(2, 26), (3, 1), (23, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 23), ?_⟩
      reduce_mod_char
      decide

private theorem prime_3892314113 : Nat.Prime 3892314113 := by
  apply prime_from_lucas_list 3892314113 (3 : ZMod 3892314113) [(2, 27), (29, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 29), ?_⟩
      reduce_mod_char
      decide

private theorem prime_220117073921 : Nat.Prime 220117073921 := by
  apply prime_from_lucas_list 220117073921 (3 : ZMod 220117073921) [(2, 30), (5, 1), (41, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 41), ?_⟩
      reduce_mod_char
      decide

private theorem prime_2885681153 : Nat.Prime 2885681153 := by
  apply prime_from_lucas_list 2885681153 (3 : ZMod 2885681153) [(2, 26), (43, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 43), ?_⟩
      reduce_mod_char
      decide

private theorem prime_7918845953 : Nat.Prime 7918845953 := by
  apply prime_from_lucas_list 7918845953 (3 : ZMod 7918845953) [(2, 27), (59, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 59), ?_⟩
      reduce_mod_char
      decide

private theorem prime_8205736345601 : Nat.Prime 8205736345601 := by
  apply prime_from_lucas_list 8205736345601 (6 : ZMod 8205736345601) [(2, 26), (5, 2), (67, 1), (73, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 67), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 73), ?_⟩
      reduce_mod_char
      decide

private theorem prime_27850178561 : Nat.Prime 27850178561 := by
  apply prime_from_lucas_list 27850178561 (3 : ZMod 27850178561) [(2, 26), (5, 1), (83, 1)]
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
    · refine ⟨(by norm_num : Nat.Prime 83), ?_⟩
      reduce_mod_char
      decide

private theorem prime_38985753690113 : Nat.Prime 38985753690113 := by
  apply prime_from_lucas_list 38985753690113 (3 : ZMod 38985753690113) [(2, 26), (53, 1), (97, 1), (113, 1)]
  · decide
  · reduce_mod_char
  · intro rt hrt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 53), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 97), ?_⟩
      reduce_mod_char
      decide
    · refine ⟨(by norm_num : Nat.Prime 113), ?_⟩
      reduce_mod_char
      decide

private theorem excludes_16_1 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 131072 ≠ 65536 := by
  refine forbid_donor (d := 65536) (q := 132287621890049) (p := 132287621890049) hP E
    prime_132287621890049 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_17_1 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 262144 ≠ 131072 := by
  refine forbid_donor (d := 131072) (q := 21342453761) (p := 21342453761) hP E
    prime_21342453761 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_22_1 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 8388608 ≠ 4194304 := by
  refine forbid_donor (d := 4194304) (q := 3876971347969) (p := 3876971347969) hP E
    prime_3876971347969 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_five_supplier hP E ha hp (by decide)
  · exact id

private theorem excludes_23_1 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 16777216 ≠ 8388608 := by
  refine forbid_donor (d := 8388608) (q := 654070956163073) (p := 654070956163073) hP E
    prime_654070956163073 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_24_1 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 33554432 ≠ 16777216 := by
  refine forbid_donor (d := 16777216) (q := 9688640913409) (p := 9688640913409) hP E
    prime_9688640913409 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_five_supplier hP E ha hp (by decide)
  · exact id

private theorem excludes_27_1 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 268435456 ≠ 134217728 := by
  refine forbid_donor (d := 134217728) (q := 224698461847553) (p := 224698461847553) hP E
    prime_224698461847553 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_20_19 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 39845888 ≠ 19922944 := by
  refine forbid_donor (d := 19922944) (q := 243219300353) (p := 243219300353) hP E
    prime_243219300353 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_20_41 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 85983232 ≠ 42991616 := by
  refine forbid_donor (d := 42991616) (q := 5158993921) (p := 22037) hP E
    prime_5158993921 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · intro hq
    have closed := (facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E).1
    exact closed 22037 prime_22037 (by decide) (by simp) 5158993921 hq (by decide)

private theorem excludes_20_43 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 90177536 ≠ 45088768 := by
  refine forbid_donor (d := 45088768) (q := 174222999553) (p := 534426379) hP E
    prime_174222999553 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_five_supplier hP E ha hp (by decide)
  · intro hq
    have closed := (facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E).1
    exact closed 534426379 prime_534426379 (by decide) (by simp) 174222999553 hq (by decide)

private theorem excludes_20_59 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 123731968 ≠ 61865984 := by
  refine forbid_donor (d := 61865984) (q := 260332060673) (p := 260332060673) hP E
    prime_260332060673 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_20_73 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 153092096 ≠ 76546048 := by
  refine forbid_donor (d := 76546048) (q := 918552577) (p := 459276289) hP E
    prime_918552577 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_five_supplier hP E ha hp (by decide)
  · intro hq
    have closed := (facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E).1
    exact closed 459276289 prime_459276289 (by decide) (by simp) 918552577 hq (by decide)

private theorem excludes_20_83 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    : e % 174063616 ≠ 87031808 := by
  refine forbid_donor (d := 87031808) (q := 53263466497) (p := 53263466497) hP E
    prime_53263466497 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    have hFacts := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
    exact hFacts.2.2.2.2.2.1 11 (by norm_num) (by decide) (by simp) 53263466497 hp (by decide)
  · exact id

private theorem excludes_20_89 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 186646528 ≠ 93323264 := by
  refine forbid_donor (d := 93323264) (q := 186646529) (p := 186646529) hP E
    prime_186646529 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_21_13 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 54525952 ≠ 27262976 := by
  refine forbid_donor (d := 27262976) (q := 38331744257) (p := 38331744257) hP E
    prime_38331744257 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_21_37 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 155189248 ≠ 77594624 := by
  refine forbid_donor (d := 77594624) (q := 155189249) (p := 155189249) hP E
    prime_155189249 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_21_53 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    : e % 222298112 ≠ 111149056 := by
  refine forbid_donor (d := 111149056) (q := 514620129281) (p := 514620129281) hP E
    prime_514620129281 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    have hFacts := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
    exact hFacts.2.2.2.2.2.1 7 (by norm_num) (by decide) (by simp) 514620129281 hp (by decide)
  · exact id

private theorem excludes_21_61 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 255852544 ≠ 127926272 := by
  refine forbid_donor (d := 127926272) (q := 516822138881) (p := 516822138881) hP E
    prime_516822138881 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_21_71 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 297795584 ≠ 148897792 := by
  refine forbid_donor (d := 148897792) (q := 595591169) (p := 595591169) hP E
    prime_595591169 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_21_73 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 306184192 ≠ 153092096 := by
  refine forbid_donor (d := 153092096) (q := 7348420609) (p := 7348420609) hP E
    prime_7348420609 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_five_supplier hP E ha hp (by decide)
  · exact id

private theorem excludes_21_89 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    : e % 373293056 ≠ 186646528 := by
  refine forbid_donor (d := 186646528) (q := 4106223617) (p := 4106223617) hP E
    prime_4106223617 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    have hFacts := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
    exact hFacts.2.2.2.2.2.1 7 (by norm_num) (by decide) (by simp) 4106223617 hp (by decide)
  · exact id

private theorem excludes_21_97 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 406847488 ≠ 203423744 := by
  refine forbid_donor (d := 203423744) (q := 24817696769) (p := 24817696769) hP E
    prime_24817696769 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_25_3 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 201326592 ≠ 100663296 := by
  refine forbid_donor (d := 100663296) (q := 13708327649281) (p := 13751) hP E
    prime_13708327649281 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · intro hq
    have closed := (facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E).1
    exact closed 13751 prime_13751 (by decide) (by simp) 13708327649281 hq (by decide)

private theorem excludes_25_5 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 335544320 ≠ 167772160 := by
  refine forbid_donor (d := 167772160) (q := 10406571540481) (p := 213977) hP E
    prime_10406571540481 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · intro hq
    have closed := (facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E).1
    exact closed 213977 prime_213977 (by decide) (by simp) 10406571540481 hq (by decide)

private theorem excludes_25_13 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 872415232 ≠ 436207616 := by
  refine forbid_donor (d := 436207616) (q := 11341398017) (p := 11341398017) hP E
    prime_11341398017 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_25_17 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 1140850688 ≠ 570425344 := by
  refine forbid_donor (d := 570425344) (q := 2281701377) (p := 2281701377) hP E
    prime_2281701377 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_25_23 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 1543503872 ≠ 771751936 := by
  refine forbid_donor (d := 771751936) (q := 4630511617) (p := 4733) hP E
    prime_4630511617 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · intro hq
    have closed := (facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E).1
    exact closed 4733 (by norm_num : Nat.Prime 4733) (by decide) (by simp) 4630511617 hq (by decide)

private theorem excludes_25_29 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 1946157056 ≠ 973078528 := by
  refine forbid_donor (d := 973078528) (q := 3892314113) (p := 3892314113) hP E
    prime_3892314113 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_25_41 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 2751463424 ≠ 1375731712 := by
  refine forbid_donor (d := 1375731712) (q := 220117073921) (p := 220117073921) hP E
    prime_220117073921 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_25_43 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 2885681152 ≠ 1442840576 := by
  refine forbid_donor (d := 1442840576) (q := 2885681153) (p := 2885681153) hP E
    prime_2885681153 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_25_59 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 3959422976 ≠ 1979711488 := by
  refine forbid_donor (d := 1979711488) (q := 7918845953) (p := 7918845953) hP E
    prime_7918845953 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_25_67 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 4496293888 ≠ 2248146944 := by
  refine forbid_donor (d := 2248146944) (q := 8205736345601) (p := 8205736345601) hP E
    prime_8205736345601 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_25_83 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 5570035712 ≠ 2785017856 := by
  refine forbid_donor (d := 2785017856) (q := 27850178561) (p := 27850178561) hP E
    prime_27850178561 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

private theorem excludes_25_97 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ r ∈ P, r)
    (ha : a % 4 = 2) : e % 6509559808 ≠ 3254779904 := by
  refine forbid_donor (d := 3254779904) (q := 38985753690113) (p := 38985753690113) hP E
    prime_38985753690113 (by decide) (by decide) (by reduce_mod_char) ?_ ?_
  · intro hp
    exact no_three_supplier hP E ha hp (by decide) (by decide)
  · exact id

/-- The remaining level k = 20. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    n.factorization 41 % 2097152 = 1048576 →
    (∀ d ∈ ({3, 47, 49, 19, 41, 43, 59, 73, 83, 89} : Finset ℕ),
      n.factorization 41 % (2097152 * d) ≠ 1048576 * d) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

/-- The remaining level k = 21. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    n.factorization 41 % 4194304 = 2097152 →
    (∀ d ∈ ({3, 25, 13, 37, 53, 61, 71, 73, 89, 97} : Finset ℕ),
      n.factorization 41 % (4194304 * d) ≠ 2097152 * d) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

/-- The remaining level k = 25. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    n.factorization 41 % 67108864 = 33554432 →
    (∀ d ∈ ({3, 5, 13, 17, 23, 29, 41, 43, 59, 67, 83, 97} : Finset ℕ),
      n.factorization 41 % (67108864 * d) ≠ 33554432 * d) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max (max A1 A2) A3, ?_⟩
  intro n hn hs ⟨k, hk, he⟩ hOld h20 h28 ha
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf : 41 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (excludes_16_1 hP E ha (by simpa using he)).elim
  · exact (excludes_17_1 hP E ha (by simpa using he)).elim
  · have hD : ∀ d ∈ ({3, 47, 49, 19, 41, 43, 59, 73, 83, 89} : Finset ℕ),
        n.factorization 41 % (2097152 * d) ≠ 1048576 * d := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hOld (20, 3) (by decide)
      · simpa using hOld (20, 47) (by decide)
      · simpa using hOld (20, 49) (by decide)
      · simpa using excludes_20_19 hP E ha
      · simpa using excludes_20_41 hP E ha
      · simpa using excludes_20_43 hP E ha
      · simpa using excludes_20_59 hP E ha
      · simpa using excludes_20_73 hP E ha
      · simpa using excludes_20_83 hP E
      · simpa using excludes_20_89 hP E ha
    exact (h1 n hn hs (by simpa using he) hD h20 h28 ha).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · have hD : ∀ d ∈ ({3, 25, 13, 37, 53, 61, 71, 73, 89, 97} : Finset ℕ),
        n.factorization 41 % (4194304 * d) ≠ 2097152 * d := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hOld (21, 3) (by decide)
      · simpa using hOld (21, 25) (by decide)
      · simpa using excludes_21_13 hP E ha
      · simpa using excludes_21_37 hP E ha
      · simpa using excludes_21_53 hP E
      · simpa using excludes_21_61 hP E ha
      · simpa using excludes_21_71 hP E ha
      · simpa using excludes_21_73 hP E ha
      · simpa using excludes_21_89 hP E
      · simpa using excludes_21_97 hP E ha
    exact (h2 n hn hs (by simpa using he) hD h20 h28 ha).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact (excludes_22_1 hP E ha (by simpa using he)).elim
  · exact (excludes_23_1 hP E ha (by simpa using he)).elim
  · exact (excludes_24_1 hP E ha (by simpa using he)).elim
  · have hD : ∀ d ∈ ({3, 5, 13, 17, 23, 29, 41, 43, 59, 67, 83, 97} : Finset ℕ),
        n.factorization 41 % (67108864 * d) ≠ 33554432 * d := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using excludes_25_3 hP E ha
      · simpa using excludes_25_5 hP E ha
      · simpa using excludes_25_13 hP E ha
      · simpa using excludes_25_17 hP E ha
      · simpa using excludes_25_23 hP E ha
      · simpa using excludes_25_29 hP E ha
      · simpa using excludes_25_41 hP E ha
      · simpa using excludes_25_43 hP E ha
      · simpa using excludes_25_59 hP E ha
      · simpa using excludes_25_67 hP E ha
      · simpa using excludes_25_83 hP E ha
      · simpa using excludes_25_97 hP E ha
    exact (h3 n hn hs (by simpa using he) hD h20 h28 ha).trans (le_max_right _ _)
  · exact (excludes_27_1 hP E ha (by simpa using he)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1
