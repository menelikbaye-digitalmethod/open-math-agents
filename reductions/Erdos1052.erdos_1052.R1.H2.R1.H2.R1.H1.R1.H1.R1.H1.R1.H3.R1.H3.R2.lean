import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Multiplicity

/-! Prime certificates for the ninth Fermat number and the adjacent prime powers. The historical factorization is due to A. K. Lenstra, H. W. Lenstra Jr., M. S. Manasse and J. M. Pollard, Mathematics of Computation 61 (1993), 319–349. The Lucas lemma follows the merged KernelBounds reduction. All inputs to the certificate are verified below. -/

namespace FermatNineData

private theorem lucas {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_11003 : Nat.Prime 11003 := by
  apply lucas (2 : ZMod 11003) [(2, 1), (5501, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_11299 : Nat.Prime 11299 := by
  apply lucas (3 : ZMod 11299) [(2, 1), (3, 1), (7, 1), (269, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_11443 : Nat.Prime 11443 := by
  apply lucas (2 : ZMod 11443) [(2, 1), (3, 1), (1907, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_15661 : Nat.Prime 15661 := by
  apply lucas (2 : ZMod 15661) [(2, 2), (3, 3), (5, 1), (29, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_21737 : Nat.Prime 21737 := by
  apply lucas (6 : ZMod 21737) [(2, 3), (11, 1), (13, 1), (19, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_26041 : Nat.Prime 26041 := by
  apply lucas (13 : ZMod 26041) [(2, 3), (3, 1), (5, 1), (7, 1), (31, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_26813 : Nat.Prime 26813 := by
  apply lucas (2 : ZMod 26813) [(2, 2), (6703, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_68659 : Nat.Prime 68659 := by
  apply lucas (2 : ZMod 68659) [(2, 1), (3, 1), (11443, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_11443, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_69847 : Nat.Prime 69847 := by
  apply lucas (10 : ZMod 69847) [(2, 1), (3, 1), (7, 1), (1663, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_173897 : Nat.Prime 173897 := by
  apply lucas (3 : ZMod 173897) [(2, 3), (21737, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_21737, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_204707 : Nat.Prime 204707 := by
  apply lucas (2 : ZMod 204707) [(2, 1), (19, 1), (5387, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_212923 : Nat.Prime 212923 := by
  apply lucas (3 : ZMod 212923) [(2, 1), (3, 3), (3943, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem prime_278849 : Nat.Prime 278849 := by
  apply lucas (3 : ZMod 278849) [(2, 6), (4357, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_594163 : Nat.Prime 594163 := by
  apply lucas (2 : ZMod 594163) [(2, 1), (3, 3), (11003, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_11003, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_666671 : Nat.Prime 666671 := by
  apply lucas (13 : ZMod 666671) [(2, 1), (5, 1), (163, 1), (409, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem prime_1117553 : Nat.Prime 1117553 := by
  apply lucas (3 : ZMod 1117553) [(2, 4), (69847, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_69847, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_1746751 : Nat.Prime 1746751 := by
  apply lucas (3 : ZMod 1746751) [(2, 1), (3, 1), (5, 3), (17, 1), (137, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem prime_2091409 : Nat.Prime 2091409 := by
  apply lucas (7 : ZMod 2091409) [(2, 4), (3, 1), (11, 1), (17, 1), (233, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem prime_2424833 : Nat.Prime 2424833 := by
  apply lucas (3 : ZMod 2424833) [(2, 16), (37, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_2865899 : Nat.Prime 2865899 := by
  apply lucas (2 : ZMod 2865899) [(2, 1), (7, 1), (204707, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_204707, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_8094811 : Nat.Prime 8094811 := by
  apply lucas (3 : ZMod 8094811) [(2, 1), (3, 1), (5, 1), (47, 1), (5741, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_9446329 : Nat.Prime 9446329 := by
  apply lucas (17 : ZMod 9446329) [(2, 3), (3, 3), (101, 1), (433, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_37785317 : Nat.Prime 37785317 := by
  apply lucas (2 : ZMod 37785317) [(2, 2), (9446329, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_9446329, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_40644377 : Nat.Prime 40644377 := by
  apply lucas (3 : ZMod 40644377) [(2, 3), (71, 1), (163, 1), (439, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_45177623 : Nat.Prime 45177623 := by
  apply lucas (5 : ZMod 45177623) [(2, 1), (7, 1), (47, 1), (68659, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_68659, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_82488781 : Nat.Prime 82488781 := by
  apply lucas (2 : ZMod 82488781) [(2, 2), (3, 5), (5, 1), (11, 1), (1543, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem prime_158274817 : Nat.Prime 158274817 := by
  apply lucas (5 : ZMod 158274817) [(2, 8), (3, 1), (7, 1), (59, 1), (499, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem prime_1024006657 : Nat.Prime 1024006657 := by
  apply lucas (5 : ZMod 1024006657) [(2, 9), (3, 1), (666671, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_666671, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_1084262953 : Nat.Prime 1084262953 := by
  apply lucas (5 : ZMod 1084262953) [(2, 3), (3, 1), (45177623, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_45177623, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_12088361983 : Nat.Prime 12088361983 := by
  apply lucas (6 : ZMod 12088361983) [(2, 1), (3, 1), (19, 1), (37, 1), (2865899, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_2865899, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_41856465617 : Nat.Prime 41856465617 := by
  apply lucas (3 : ZMod 41856465617) [(2, 4), (7, 3), (487, 1), (15661, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_15661, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_72174509311 : Nat.Prime 72174509311 := by
  apply lucas (3 : ZMod 72174509311) [(2, 1), (3, 1), (5, 1), (11299, 1), (212923, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_11299, by reduce_mod_char; decide⟩
  · exact ⟨prime_212923, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_7871739519977 : Nat.Prime 7871739519977 := by
  apply lucas (3 : ZMod 7871739519977) [(2, 3), (26041, 1), (37785317, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_26041, by reduce_mod_char; decide⟩
  · exact ⟨prime_37785317, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_17338437577121 : Nat.Prime 17338437577121 := by
  apply lucas (3 : ZMod 17338437577121) [(2, 5), (5, 1), (11, 1), (1217, 1), (8094811, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_8094811, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_47967509597083 : Nat.Prime 47967509597083 := by
  apply lucas (2 : ZMod 47967509597083) [(2, 1), (3, 1), (191, 1), (41856465617, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_41856465617, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_1143290228161321 : Nat.Prime 1143290228161321 := by
  apply lucas (26 : ZMod 1143290228161321) [(2, 3), (3, 2), (5, 1), (29, 1), (101, 1), (1084262953, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_1084262953, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_53531740710344629 : Nat.Prime 53531740710344629 := by
  apply lucas (2 : ZMod 53531740710344629) [(2, 2), (3, 2), (31, 1), (47967509597083, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_47967509597083, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_514601075709020317 : Nat.Prime 514601075709020317 := by
  apply lucas (5 : ZMod 514601075709020317) [(2, 2), (3, 1), (594163, 1), (72174509311, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_594163, by reduce_mod_char; decide⟩
  · exact ⟨prime_72174509311, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_1392542208042011209 : Nat.Prime 1392542208042011209 := by
  apply lucas (11 : ZMod 1392542208042011209) [(2, 3), (3, 5), (7, 1), (13, 1), (7871739519977, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_7871739519977, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_43226490359557706629 : Nat.Prime 43226490359557706629 := by
  apply lucas (6 : ZMod 43226490359557706629) [(2, 2), (3, 1), (7, 1), (514601075709020317, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_514601075709020317, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_3088888502468305782559 : Nat.Prime 3088888502468305782559 := by
  apply lucas (3 : ZMod 3088888502468305782559) [(2, 1), (3, 1), (59, 1), (163, 1), (53531740710344629, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_53531740710344629, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem prime_7455602825647884208337395736200454918783366342657 : Nat.Prime 7455602825647884208337395736200454918783366342657 := by
  apply lucas (3 : ZMod 7455602825647884208337395736200454918783366342657) [(2, 11), (19, 1), (47, 1), (82488781, 1), (1143290228161321, 1), (43226490359557706629, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_82488781, by reduce_mod_char; decide⟩
  · exact ⟨prime_1143290228161321, by reduce_mod_char; decide⟩
  · exact ⟨prime_43226490359557706629, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
private theorem prime_16975143302271505426897585653131126520182328037821729720833840187223 : Nat.Prime 16975143302271505426897585653131126520182328037821729720833840187223 := by
  apply lucas (3 : ZMod 16975143302271505426897585653131126520182328037821729720833840187223) [(2, 1), (3, 3), (13, 1), (1531, 1), (173897, 1), (1746751, 1), (12088361983, 1), (1392542208042011209, 1), (3088888502468305782559, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_173897, by reduce_mod_char; decide⟩
  · exact ⟨prime_1746751, by reduce_mod_char; decide⟩
  · exact ⟨prime_12088361983, by reduce_mod_char; decide⟩
  · exact ⟨prime_1392542208042011209, by reduce_mod_char; decide⟩
  · exact ⟨prime_3088888502468305782559, by reduce_mod_char; decide⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 : Nat.Prime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := by
  apply lucas (3 : ZMod 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737) [(2, 11), (1129, 1), (26813, 1), (40644377, 1), (17338437577121, 1), (16975143302271505426897585653131126520182328037821729720833840187223, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨prime_26813, by reduce_mod_char; decide⟩
  · exact ⟨prime_40644377, by reduce_mod_char; decide⟩
  · exact ⟨prime_17338437577121, by reduce_mod_char; decide⟩
  · exact ⟨prime_16975143302271505426897585653131126520182328037821729720833840187223, by reduce_mod_char; decide⟩

end FermatNineData

open Finset
namespace F9Supply
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

theorem val_one_of_simple {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hd : q ∣ m) (hs : ¬q^2 ∣ m) : m.factorization q = 1 := by
  have pos := hq.factorization_pos_of_dvd hm hd
  by_contra! hn
  exact hs ((pow_dvd_pow q (by omega : 2 ≤ m.factorization q)).trans (Nat.ordProj_dvd m q))

theorem seed_valuation {q a : ℕ} (hq : q.Prime) (ho : Odd q) (h2 : ¬q ∣ 2)
    (hf : q ∣ 2^512+1) (hs : ¬q^2 ∣ 2^512+1) (ha : a%1024=512) :
    (2^a+1).factorization q = 1 + a.factorization q := by
  letI : Fact q.Prime := ⟨hq⟩
  let t := 2*(a/1024)+1
  have he : a=512*t := by dsimp [t]; omega
  have ht : Odd t := ⟨_,rfl⟩
  have hzero : ¬q ∣ 2^512 := fun hd => h2 (hq.dvd_of_dvd_pow hd)
  have h512 : ¬q ∣ 512 := fun hd => h2 (hq.dvd_of_dvd_pow (show q ∣ 2^9 by simpa using hd))
  have tf : a.factorization q = t.factorization q := by
    rw [he,Nat.factorization_mul (by decide) ht.pos.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h512,zero_add]
  have hp := padicValNat.pow_add_pow (p:=q) (x:=2^512) (y:=1) ho hf hzero ht
  rw [one_pow,←pow_mul,←he] at hp
  have hv := val_one_of_simple (by positivity : 2^512+1 ≠ 0) hq hf hs
  rw [Nat.factorization_def _ hq] at hv
  rw [tf,Nat.factorization_def _ hq,Nat.factorization_def _ hq,hp,hv]

theorem supplied {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hq2 : ¬ q ∣ 2) :
    (∑p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization q) +
      (2^n.factorization 2+1).factorization q = n.factorization q := by
  obtain ⟨hpos,hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have h2m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hpos.ne'⟩
  calc
    _ = ∑p∈n.primeFactors,(1+p^n.factorization p).factorization q := by
      simpa only [Nat.add_comm (2^n.factorization 2) 1] using
        (Finset.sum_erase_add n.primeFactors (fun p => (1+p^n.factorization p).factorization q) h2m)
    _ = (∏p∈n.primeFactors,(1+p^n.factorization p)).factorization q :=
      (Nat.factorization_prod_apply (fun _ _ => by positivity)).symm
    _ = (2*n).factorization q := congrArg (fun m : ℕ => m.factorization q) hs
    _ = _ := by rw [Nat.factorization_mul (by decide) hpos.ne',Finsupp.add_apply,
                      Nat.factorization_eq_zero_of_not_dvd hq2,zero_add]

theorem odd_contribution {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2∣n)
    (hq : q.Prime) (ho : Odd q) (hq2 : ¬q∣2)
    (hf : q ∣ 2^512+1) (hs : ¬q^2 ∣ 2^512+1) (ha : padicValNat 2 n % 1024 =512) :
    (∑p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization q) +
      1+(padicValNat 2 n).factorization q = n.factorization q := by
  have hh := supplied hn h2 hq2
  rw [Nat.factorization_def _ Nat.prime_two,seed_valuation hq ho hq2 hf hs ha] at hh
  omega

theorem mod1024_of_seed {q a : ℕ} (hq : q.Prime) (hgt : 2<q)
    (h512 : 512∣a) (hd : q∣2^a+1) : q%1024=1 := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨m,rfl⟩ := h512
  have hneg := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17.neg_one_of_dvd hd
  have hx : ((2 : ZMod q)^m)^512 = -1 := by rw [←pow_mul,mul_comm]; exact hneg
  have hord : orderOf ((2 : ZMod q)^m) = 2^(9+1) :=
    orderOf_eq_prime_pow (p := 2) (n := 9)
      (by rw [show (2:ℕ)^9 = 512 by decide,hx]
          exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17.neg_one_ne_one hgt)
      (by rw [show (2:ℕ)^(9+1)=512*2 by decide,pow_mul,hx]; norm_num)
  have nz : (2:ZMod q)^m ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  obtain ⟨k,hk⟩ := hord ▸ ZMod.orderOf_dvd_card_sub_one nz
  omega

theorem only_odd_suppliers {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2∣n) (hq : q.Prime) (hg : 2<q) (hm : q%1024≠1)
    (ha : padicValNat 2 n % 1024 = 512) :
    (∑p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization q) =
      n.factorization q := by
  have h512 : 512 ∣ n.factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    exact ⟨2*(padicValNat 2 n/1024)+1, by omega⟩
  have hf : ¬q∣2^n.factorization 2+1 := fun d => hm (mod1024_of_seed hq hg h512 d)
  have nq : ¬q∣2 := fun d => (Nat.not_le_of_gt hg) (Nat.le_of_dvd (by decide) d)
  simpa only [Nat.factorization_eq_zero_of_not_dvd hf,Nat.add_zero] using supplied hn h2 nq

theorem more_than_list {S K : Finset ℕ} (hsub : K⊆S)
    (hthick : 5001 / 5000 < ∏z∈S,(1+5/(z:ℚ)))
    (hsmall : (∏z∈K,(1+5/(z:ℚ))) ≤ 5001 / 5000) : K.card < S.card := by
  by_contra! hn
  have he := Finset.eq_of_subset_of_card_le hsub hn
  exact hthick.not_ge (he ▸ hsmall)

theorem member {n p e : ℕ} {S : Finset ℕ} (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : p.Prime) (hodd : p≠2) (h : p^e∣n) (he : 2≤e) : p∈S :=
  (hs p).2 ⟨hp,hodd,(pow_dvd_pow p he).trans h⟩

end F9Supply

namespace FermatNineObstructions
open Finset FermatNineData OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

theorem last_powers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (ha : padicValNat 2 n % 1024 = 512)
    (hforb : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q ∣ n) :
    741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ 4 ∣ n ∧ 4 ∣ n.factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ∧ n.factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 % 16 ≠ 8 ∧
    n.factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 % 64 ≠ 32 ∧ n.factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 % 256 ≠ 128 := by
  have he : n.factorization 2 % (2*512) = 512 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hf : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ∣ 2 ^ 512 + 1 := by decide +kernel
  have hroot : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ∣ n := required_divisor hn Nat.prime_two h2 (by decide : Nat.Coprime 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 2) hf he
  have ex1 : n.factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 % (2*1) ≠ 1 :=
    excluded_residue hn prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 hroot (by decide : Nat.Coprime 83 2)
      (by decide +kernel : 83 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ 1 + 1)
      (hforb 83 (by decide) (by decide) (by decide))
  have ex2 : n.factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 % (2*2) ≠ 2 :=
    excluded_residue hn prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 hroot (by decide : Nat.Coprime 13 2)
      (by decide +kernel : 13 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ 2 + 1)
      (hforb 13 (by decide) (by decide) (by decide))
  have ex8 : n.factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 % (2*8) ≠ 8 :=
    excluded_residue hn prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 hroot (by decide : Nat.Coprime 17 2)
      (by decide +kernel : 17 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ 8 + 1)
      (hforb 17 (by decide) (by decide) (by decide))
  have ex32 : n.factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 % (2*32) ≠ 32 :=
    excluded_residue hn prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 hroot (by decide : Nat.Coprime 1601 2)
      (by decide +kernel : 1601 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ 32 + 1)
      (hforb 1601 (by norm_num) (by decide) (by decide))
  have ex128 : n.factorization 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 % (2*128) ≠ 128 :=
    excluded_residue hn prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 hroot (by decide : Nat.Coprime 257 2)
      (by decide +kernel : 257 ∣ 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ 128 + 1)
      (hforb 257 (by norm_num) (by decide) (by decide))
  have h2e := lift_power_of_two (by decide) (one_dvd _) ex1
  have h4e := lift_power_of_two (by decide) h2e ex2
  exact ⟨power_divides hn prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 hroot h4e,h4e,ex8,ex32,ex128⟩

theorem saturated_3 {n p e : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hg : ∀ z∈S,2626≤z)
    (hp : p.Prime) (hpn : p∣n) (hr : 5∣n) (hne : p≠5)
    (hd : 3∣p^e+1) : n.factorization p % (2*e) ≠ e :=
  excluded_residue_pair hn hs hg hp hpn (by norm_num : Nat.Prime 5) (by decide) hr
    (by decide) hne (by norm_num : Nat.Prime 3) (by decide) (by decide) (by decide) hd

theorem saturated_5 {n p e : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hg : ∀ z∈S,2626≤z)
    (hp : p.Prime) (hpn : p∣n) (hr : 19∣n) (hne : p≠19)
    (hd : 5∣p^e+1) : n.factorization p % (2*e) ≠ e :=
  excluded_residue_pair hn hs hg hp hpn (by norm_num : Nat.Prime 19) (by decide) hr
    (by decide) hne (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide) hd

theorem middle_valuation {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hg : ∀ z∈S,2626≤z) (h5 : 5∣n) (h19 : 19∣n)
    (hf : ∀ q : ℕ, q.Prime → q < 2100 → q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q∣n) (hpn : 7455602825647884208337395736200454918783366342657∣n) :
    7455602825647884208337395736200454918783366342657^64∣n ∧ 64∣n.factorization 7455602825647884208337395736200454918783366342657 := by
  have ex1 := saturated_3 hn hs hg prime_7455602825647884208337395736200454918783366342657 hpn h5 (by decide) (by decide +kernel : 3∣7455602825647884208337395736200454918783366342657^1+1)
  have dvd2 := lift_power_of_two (by decide) (one_dvd _) ex1
  have ex2 := saturated_5 hn hs hg prime_7455602825647884208337395736200454918783366342657 hpn h19 (by decide) (by decide +kernel : 5∣7455602825647884208337395736200454918783366342657^2+1)
  have dvd4 := lift_power_of_two (by decide) dvd2 ex2
  have ex4 := excluded_residue hn prime_7455602825647884208337395736200454918783366342657 hpn (by decide : Nat.Coprime 41 2)
    (by decide +kernel : 41∣7455602825647884208337395736200454918783366342657^4+1) (hf 41 (by norm_num) (by decide) (by decide))
  have dvd8 := lift_power_of_two (by decide) dvd4 ex4
  have ex8 := excluded_residue hn prime_7455602825647884208337395736200454918783366342657 hpn (by decide : Nat.Coprime 17 2)
    (by decide +kernel : 17∣7455602825647884208337395736200454918783366342657^8+1) (hf 17 (by norm_num) (by decide) (by decide))
  have dvd16 := lift_power_of_two (by decide) dvd8 ex8
  have ex16 := excluded_residue hn prime_7455602825647884208337395736200454918783366342657 hpn (by decide : Nat.Coprime 257 2)
    (by decide +kernel : 257∣7455602825647884208337395736200454918783366342657^16+1) (hf 257 (by norm_num) (by decide) (by decide))
  have dvd32 := lift_power_of_two (by decide) dvd16 ex16
  have ex32 := excluded_residue hn prime_7455602825647884208337395736200454918783366342657 hpn (by decide : Nat.Coprime 193 2)
    (by decide +kernel : 193∣7455602825647884208337395736200454918783366342657^32+1) (hf 193 (by norm_num) (by decide) (by decide))
  have dvd64 := lift_power_of_two (by decide) dvd32 ex32
  exact ⟨power_divides hn prime_7455602825647884208337395736200454918783366342657 hpn dvd64,dvd64⟩

theorem low_left_valuation {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hg : ∀ z∈S,2626≤z) (h5 : 5∣n)
    (hf : ∀ q : ℕ, q.Prime → q < 2100 → q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q∣n) (hpn : 1117553∣n) :
    1117553^4∣n ∧ 4∣n.factorization 1117553 := by
  have ex1 := saturated_3 hn hs hg prime_1117553 hpn h5 (by decide) (by decide +kernel : 3∣1117553^1+1)
  have dvd2 := lift_power_of_two (by decide) (one_dvd _) ex1
  have ex2 := excluded_residue hn prime_1117553 hpn (by decide : Nat.Coprime 13 2)
    (by decide +kernel : 13∣1117553^2+1) (hf 13 (by norm_num) (by decide) (by decide))
  have dvd4 := lift_power_of_two (by decide) dvd2 ex2
  exact ⟨power_divides hn prime_1117553 hpn dvd4,dvd4⟩

theorem low_right_valuation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hf : ∀ q : ℕ, q.Prime → q < 2100 → q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q∣n) (hpn : 2091409∣n) :
    2091409^16∣n ∧ 16∣n.factorization 2091409 := by
  have ex1 := excluded_residue hn prime_2091409 hpn (by decide : Nat.Coprime 41 2)
    (by decide +kernel : 41∣2091409^1+1) (hf 41 (by norm_num) (by decide) (by decide))
  have dvd2 := lift_power_of_two (by decide) (one_dvd _) ex1
  have ex2 := excluded_residue hn prime_2091409 hpn (by decide : Nat.Coprime 13 2)
    (by decide +kernel : 13∣2091409^2+1) (hf 13 (by norm_num) (by decide) (by decide))
  have dvd4 := lift_power_of_two (by decide) dvd2 ex2
  have ex4 := excluded_residue hn prime_2091409 hpn (by decide : Nat.Coprime 353 2)
    (by decide +kernel : 353∣2091409^4+1) (hf 353 (by norm_num) (by decide) (by decide))
  have dvd8 := lift_power_of_two (by decide) dvd4 ex4
  have ex8 := excluded_residue hn prime_2091409 hpn (by decide : Nat.Coprime 97 2)
    (by decide +kernel : 97∣2091409^8+1) (hf 97 (by norm_num) (by decide) (by decide))
  have dvd16 := lift_power_of_two (by decide) dvd8 ex8
  exact ⟨power_divides hn prime_2091409 hpn dvd16,dvd16⟩

theorem medium_left_valuation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hf : ∀ q : ℕ, q.Prime → q < 2100 → q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q∣n) (hpn : 278849∣n) :
    278849^2∣n ∧ 2∣n.factorization 278849 := by
  have ex1 := excluded_residue hn prime_278849 hpn (by decide : Nat.Coprime 11 2)
    (by decide +kernel : 11∣278849^1+1) (hf 11 (by norm_num) (by decide) (by decide))
  have dvd2 := lift_power_of_two (by decide) (one_dvd _) ex1
  exact ⟨power_divides hn prime_278849 hpn dvd2,dvd2⟩

theorem medium_right_valuation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hf : ∀ q : ℕ, q.Prime → q < 2100 → q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q∣n) (hpn : 1024006657∣n) :
    1024006657^64∣n ∧ 64∣n.factorization 1024006657 := by
  have ex1 := excluded_residue hn prime_1024006657 hpn (by decide : Nat.Coprime 661 2)
    (by decide +kernel : 661∣1024006657^1+1) (hf 661 (by norm_num) (by decide) (by decide))
  have dvd2 := lift_power_of_two (by decide) (one_dvd _) ex1
  have ex2 := excluded_residue hn prime_1024006657 hpn (by decide : Nat.Coprime 613 2)
    (by decide +kernel : 613∣1024006657^2+1) (hf 613 (by norm_num) (by decide) (by decide))
  have dvd4 := lift_power_of_two (by decide) dvd2 ex2
  have ex4 := excluded_residue hn prime_1024006657 hpn (by decide : Nat.Coprime 97 2)
    (by decide +kernel : 97∣1024006657^4+1) (hf 97 (by norm_num) (by decide) (by decide))
  have dvd8 := lift_power_of_two (by decide) dvd4 ex4
  have ex8 := excluded_residue hn prime_1024006657 hpn (by decide : Nat.Coprime 17 2)
    (by decide +kernel : 17∣1024006657^8+1) (hf 17 (by norm_num) (by decide) (by decide))
  have dvd16 := lift_power_of_two (by decide) dvd8 ex8
  have ex16 := excluded_residue hn prime_1024006657 hpn (by decide : Nat.Coprime 1153 2)
    (by decide +kernel : 1153∣1024006657^16+1) (hf 1153 (by norm_num) (by decide) (by decide))
  have dvd32 := lift_power_of_two (by decide) dvd16 ex16
  have ex32 := excluded_residue hn prime_1024006657 hpn (by decide : Nat.Coprime 577 2)
    (by decide +kernel : 577∣1024006657^32+1) (hf 577 (by norm_num) (by decide) (by decide))
  have dvd64 := lift_power_of_two (by decide) dvd32 ex32
  exact ⟨power_divides hn prime_1024006657 hpn dvd64,dvd64⟩

theorem high_valuation {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hg : ∀ z∈S,2626≤z) (h19 : 19∣n)
    (hf : ∀ q : ℕ, q.Prime → q < 2100 → q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q∣n) (hpn : 158274817∣n) :
    158274817^4∣n ∧ 4∣n.factorization 158274817 := by
  have ex1 := excluded_residue hn prime_158274817 hpn (by decide : Nat.Coprime 13 2)
    (by decide +kernel : 13∣158274817^1+1) (hf 13 (by norm_num) (by decide) (by decide))
  have dvd2 := lift_power_of_two (by decide) (one_dvd _) ex1
  have ex2 := saturated_5 hn hs hg prime_158274817 hpn h19 (by decide) (by decide +kernel : 5∣158274817^2+1)
  have dvd4 := lift_power_of_two (by decide) dvd2 ex2
  exact ⟨power_divides hn prime_158274817 hpn dvd4,dvd4⟩

end FermatNineObstructions

/-!
In the ninth Fermat branch of Erdős 1052 the three Fermat divisors all belong
to the repeated odd kernel. The 49-digit divisor occurs to a multiple of 64,
and the 99-digit divisor occurs to a multiple of four. The lifting-the-exponent
identity computes the exact contribution from the dyadic component for each
of the three. For the five additional ordinary primes below, the dyadic
component contributes zero. Their whole valuations must be supplied by odd
components. The four remaining bounds are distinguished by the power of two
dividing the valuation of the 99-digit divisor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2

open Finset FermatNineData FermatNineObstructions F9Supply
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

/-- Two new ordinary divisors, to powers four and sixteen. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    let M : ℕ := 7455602825647884208337395736200454918783366342657
    let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
    (∀ p∈({2424833,M,Q}:Finset ℕ), p∈S ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
        1 + (padicValNat 2 n).factorization p = n.factorization p) →
    M^64∣n → 64∣n.factorization M → Q^4∣n → 4∣n.factorization Q →
    n.factorization Q % 16 ≠ 8 → n.factorization Q % 64 ≠ 32 →
    n.factorization Q % 256 ≠ 128 → 4 ≤ S.card →
    n.factorization Q % 8 = 4 → 6 ≤ S.card →
    (1117553^4∣n ∧ 4∣n.factorization 1117553 ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 1117553) = n.factorization 1117553) →
    (2091409^16∣n ∧ 16∣n.factorization 2091409 ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 2091409) = n.factorization 2091409) →
    padicValNat 2 n ≤ A

/-- Two new ordinary divisors, to powers two and sixty-four. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    let M : ℕ := 7455602825647884208337395736200454918783366342657
    let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
    (∀ p∈({2424833,M,Q}:Finset ℕ), p∈S ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
        1 + (padicValNat 2 n).factorization p = n.factorization p) →
    M^64∣n → 64∣n.factorization M → Q^4∣n → 4∣n.factorization Q →
    n.factorization Q % 16 ≠ 8 → n.factorization Q % 64 ≠ 32 →
    n.factorization Q % 256 ≠ 128 → 4 ≤ S.card →
    n.factorization Q % 32 = 16 → 6 ≤ S.card →
    (278849^2∣n ∧ 2∣n.factorization 278849 ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 278849) = n.factorization 278849) →
    (1024006657^64∣n ∧ 64∣n.factorization 1024006657 ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 1024006657) = n.factorization 1024006657) →
    padicValNat 2 n ≤ A

/-- A new ordinary divisor to the fourth power. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    let M : ℕ := 7455602825647884208337395736200454918783366342657
    let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
    (∀ p∈({2424833,M,Q}:Finset ℕ), p∈S ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
        1 + (padicValNat 2 n).factorization p = n.factorization p) →
    M^64∣n → 64∣n.factorization M → Q^4∣n → 4∣n.factorization Q →
    n.factorization Q % 16 ≠ 8 → n.factorization Q % 64 ≠ 32 →
    n.factorization Q % 256 ≠ 128 → 4 ≤ S.card →
    n.factorization Q % 128 = 64 → 5 ≤ S.card →
    (158274817^4∣n ∧ 4∣n.factorization 158274817 ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 158274817) = n.factorization 158274817) →
    padicValNat 2 n ≤ A

/-- The 99-digit divisor occurs to at least the 256th power. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    let M : ℕ := 7455602825647884208337395736200454918783366342657
    let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
    (∀ p∈({2424833,M,Q}:Finset ℕ), p∈S ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
        1 + (padicValNat 2 n).factorization p = n.factorization p) →
    M^64∣n → 64∣n.factorization M → Q^4∣n → 4∣n.factorization Q →
    n.factorization Q % 16 ≠ 8 → n.factorization Q % 64 ≠ 32 →
    n.factorization Q % 256 ≠ 128 → 4 ≤ S.card →
    256 ∣ n.factorization Q → Q^256∣n →
    padicValNat 2 n ≤ A

section

private theorem dyadic_cases {e : ℕ} (h4 : 4∣e) (h8 : e%16≠8)
    (h32 : e%64≠32) (h128 : e%256≠128) :
    e%8=4 ∨ e%32=16 ∨ e%128=64 ∨ 256∣e := by omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A1,h1⟩ ⟨A2,h2b⟩ ⟨A3,h3b⟩ ⟨A4,h4b⟩
  refine ⟨max (max A1 A2) (max A3 A4),?_⟩
  intro n hn hns S hs hsize hadm h4 h3 h5 h7 h19 hsups h16 h64 h31 hsmall h223 h607 h48 hthick hc2 hc44 hg hex ha hfirst hfirstRes
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  have htwo : 2∣n := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    rw [Nat.factorization_def _ Nat.prime_two] at hz
    rw [hz] at h48
    exact (by decide : ¬ (48:ℕ) ≤ 0) h48
  have he : n.factorization 2 % (2*512)=512 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hf : ∀ q : ℕ,q.Prime → q<2100 → q∉([2,3,5,7,19,31,223,607]:List ℕ) → ¬q∣n := by
    intro q hp lt outside hd
    apply outside
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hsmall q hp hd lt
  have mprime : M.Prime := prime_7455602825647884208337395736200454918783366342657
  have qprime : Q.Prime := prime_741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  have mn : M∣n := required_divisor hn Nat.prime_two htwo
    (by decide : M.Coprime 2) (by decide +kernel : M∣2^512+1) he
  have qn : Q∣n := required_divisor hn Nat.prime_two htwo
    (by decide : Q.Coprime 2) (by decide +kernel : Q∣2^512+1) he
  obtain ⟨mp,md⟩ := middle_valuation hn hs hg h5 h19 hf mn
  obtain ⟨qp,qd,q8,q32,q128⟩ := last_powers hn htwo ha hf
  have mem7 := member hs prime_2424833 (by decide) hfirst (by decide)
  have mem49 := member hs mprime (by decide) mp (by decide)
  have mem99 := member hs qprime (by decide) qp (by decide)
  have roots : ∀ p∈({2424833,M,Q}:Finset ℕ), p∈S ∧
      (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
        1 + (padicValNat 2 n).factorization p = n.factorization p := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨mem7,odd_contribution hn htwo prime_2424833 (by decide) (by decide) (by decide +kernel) (by decide +kernel) ha⟩
    · exact ⟨mem49,odd_contribution hn htwo mprime (by decide) (by decide) (by decide +kernel) (by decide +kernel) ha⟩
    · exact ⟨mem99,odd_contribution hn htwo qprime (by decide) (by decide) (by decide +kernel) (by decide +kernel) ha⟩
  have hc4 : 4≤S.card := by
    have sub : ({2424833,M,Q}:Finset ℕ)⊆S := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨mem7,mem49,mem99⟩
    have lt := more_than_list sub hthick (by decide +kernel)
    rwa [show ({2424833,M,Q}:Finset ℕ).card=3 by decide] at lt
  have k1 := h1 n hn hns S hs hsize hadm h4 h3 h5 h7 h19 hsups h16 h64 h31 hsmall h223 h607 h48 hthick hc2 hc44 hg hex ha hfirst hfirstRes roots mp md qp qd q8 q32 q128 hc4
  have k2 := h2b n hn hns S hs hsize hadm h4 h3 h5 h7 h19 hsups h16 h64 h31 hsmall h223 h607 h48 hthick hc2 hc44 hg hex ha hfirst hfirstRes roots mp md qp qd q8 q32 q128 hc4
  have k3 := h3b n hn hns S hs hsize hadm h4 h3 h5 h7 h19 hsups h16 h64 h31 hsmall h223 h607 h48 hthick hc2 hc44 hg hex ha hfirst hfirstRes roots mp md qp qd q8 q32 q128 hc4
  have k4 := h4b n hn hns S hs hsize hadm h4 h3 h5 h7 h19 hsups h16 h64 h31 hsmall h223 h607 h48 hthick hc2 hc44 hg hex ha hfirst hfirstRes roots mp md qp qd q8 q32 q128 hc4
  rcases dyadic_cases qd q8 q32 q128 with split | split | split | split
  · have d1 : 1117553∣n := required_divisor hn qprime qn (by decide : (1117553 : ℕ).Coprime 2)
      (by decide +kernel : 1117553∣Q^4+1) split
    obtain ⟨power1,val1⟩ := low_left_valuation hn hs hg h5 hf d1
    have mem1 := member hs prime_1117553 (by decide) power1 (by decide)
    have odd1 := only_odd_suppliers hn htwo prime_1117553 (by decide) (by decide) ha
    have d2 : 2091409∣n := required_divisor hn qprime qn (by decide : (2091409 : ℕ).Coprime 2)
      (by decide +kernel : 2091409∣Q^4+1) split
    obtain ⟨power2,val2⟩ := low_right_valuation hn hf d2
    have mem2 := member hs prime_2091409 (by decide) power2 (by decide)
    have odd2 := only_odd_suppliers hn htwo prime_2091409 (by decide) (by decide) ha
    have bound : 6≤S.card := by
      have sub : ({2424833,M,Q,1117553,2091409}:Finset ℕ)⊆S := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨mem7,mem49,mem99,mem1,mem2⟩
      have lt := more_than_list sub hthick (by decide +kernel)
      rwa [show ({2424833,M,Q,1117553,2091409}:Finset ℕ).card=5 by decide] at lt
    exact (k1 split bound ⟨power1,val1,odd1⟩ ⟨power2,val2,odd2⟩).trans ((le_max_left A1 A2).trans (le_max_left _ _))
  · have d1 : 278849∣n := required_divisor hn qprime qn (by decide : (278849 : ℕ).Coprime 2)
      (by decide +kernel : 278849∣Q^16+1) split
    obtain ⟨power1,val1⟩ := medium_left_valuation hn hf d1
    have mem1 := member hs prime_278849 (by decide) power1 (by decide)
    have odd1 := only_odd_suppliers hn htwo prime_278849 (by decide) (by decide) ha
    have d2 : 1024006657∣n := required_divisor hn qprime qn (by decide : (1024006657 : ℕ).Coprime 2)
      (by decide +kernel : 1024006657∣Q^16+1) split
    obtain ⟨power2,val2⟩ := medium_right_valuation hn hf d2
    have mem2 := member hs prime_1024006657 (by decide) power2 (by decide)
    have odd2 := only_odd_suppliers hn htwo prime_1024006657 (by decide) (by decide) ha
    have bound : 6≤S.card := by
      have sub : ({2424833,M,Q,278849,1024006657}:Finset ℕ)⊆S := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨mem7,mem49,mem99,mem1,mem2⟩
      have lt := more_than_list sub hthick (by decide +kernel)
      rwa [show ({2424833,M,Q,278849,1024006657}:Finset ℕ).card=5 by decide] at lt
    exact (k2 split bound ⟨power1,val1,odd1⟩ ⟨power2,val2,odd2⟩).trans ((le_max_right A1 A2).trans (le_max_left _ _))
  · have d1 : 158274817∣n := required_divisor hn qprime qn (by decide : (158274817 : ℕ).Coprime 2)
      (by decide +kernel : 158274817∣Q^64+1) split
    obtain ⟨power1,val1⟩ := high_valuation hn hs hg h19 hf d1
    have mem1 := member hs prime_158274817 (by decide) power1 (by decide)
    have odd1 := only_odd_suppliers hn htwo prime_158274817 (by decide) (by decide) ha
    have bound : 5≤S.card := by
      have sub : ({2424833,M,Q,158274817}:Finset ℕ)⊆S := by
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨mem7,mem49,mem99,mem1⟩
      have lt := more_than_list sub hthick (by decide +kernel)
      rwa [show ({2424833,M,Q,158274817}:Finset ℕ).card=4 by decide] at lt
    exact (k3 split bound ⟨power1,val1,odd1⟩).trans ((le_max_left A3 A4).trans (le_max_right _ _))
  · exact (k4 split (power_divides hn qprime qn split)).trans ((le_max_right A3 A4).trans (le_max_right _ _))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2
