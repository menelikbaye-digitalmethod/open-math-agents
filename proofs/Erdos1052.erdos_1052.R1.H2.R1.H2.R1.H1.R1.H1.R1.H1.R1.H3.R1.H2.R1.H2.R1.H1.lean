import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Descendant exponents and the rank-four boundary at F8

Write F8 = PQ, with P<Q, and Q+1=2AB. Asher Lanzone proved the first two-rank
exclusion using A. This argument uses both prime children. The small allowed
support excludes dyadic exponent classes at A and B, giving eighth and
sixteenth powers respectively. At rank four in the odd Q case, the fourth
repeated prime has size at most 24989, while Q itself is simple.

The additional primitive factors in the Cunningham Project's November 2026
main tables, 768+ and 1280+, give independent restrictions on the odd part
of the binary exponent. All divisibility and primality computations are
certified here with Lucas' criterion. The binary-power Lucas-checking routine
is reused from the authors' earlier Erdős 1052 prime-squares certificate. The
component-divisor and excluded-residue lemmas are from the C22 reduction.
The rank-three observation appears in desk note 237541 and the parent #52059.
-/
namespace FermatEightRank

private theorem pow_binary {M : Type*} [Monoid M] (z : M) (n : ℕ) :
    z^n = npowBinRec n z := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p L ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp p List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem p hr)) h))

private theorem lucas_factors (n : ℕ) (b : ZMod n) (L : List ℕ)
    (hs : L.prod = n-1)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hfull : npowBinRec (n-1) b = 1)
    (hshort : L.all (fun p => decide (npowBinRec ((n-1)/p) b ≠ 1)) = true) :
    n.Prime := by
  apply lucas_primality n b
  · rwa [pow_binary]
  · intro q hq hd
    rw [← hs] at hd
    have hmem := prime_mem_factors hq L hp hd
    rw [pow_binary]
    exact of_decide_eq_true (List.all_eq_true.mp hshort q hmem)


private theorem prime_131032285291 : Nat.Prime 131032285291 := by
  apply lucas_factors 131032285291 2 [2, 3, 3, 5, 32363, 44987]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_6813678835133 : Nat.Prime 6813678835133 := by
  apply lucas_factors 6813678835133 2 [2, 2, 13, 131032285291]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_131032285291
  · decide +kernel
  · decide +kernel

private theorem prime_1827937 : Nat.Prime 1827937 := by
  apply lucas_factors 1827937 7 [2, 2, 2, 2, 2, 3, 3, 11, 577]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_1642657 : Nat.Prime 1642657 := by
  apply lucas_factors 1642657 5 [2, 2, 2, 2, 2, 3, 71, 241]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_2020468111 : Nat.Prime 2020468111 := by
  apply lucas_factors 2020468111 15 [2, 3, 5, 41, 1642657]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1642657
  · decide +kernel
  · decide +kernel

private theorem prime_11051587 : Nat.Prime 11051587 := by
  apply lucas_factors 11051587 2 [2, 3, 3, 3, 7, 13, 13, 173]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_2084307205027 : Nat.Prime 2084307205027 := by
  apply lucas_factors 2084307205027 3 [2, 3, 17, 43, 43, 11051587]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_11051587
  · decide +kernel
  · decide +kernel

private theorem prime_1396485827368091 : Nat.Prime 1396485827368091 := by
  apply lucas_factors 1396485827368091 2 [2, 5, 67, 2084307205027]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_2084307205027
  · decide +kernel
  · decide +kernel

private theorem prime_595163623 : Nat.Prime 595163623 := by
  apply lucas_factors 595163623 3 [2, 3, 6173, 16069]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_2324748392237119 : Nat.Prime 2324748392237119 := by
  apply lucas_factors 2324748392237119 3 [2, 3, 509, 1279, 595163623]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_595163623
  · decide +kernel
  · decide +kernel

private theorem prime_6858383112618019943789085627966716441736433191317 : Nat.Prime 6858383112618019943789085627966716441736433191317 := by
  apply lucas_factors 6858383112618019943789085627966716441736433191317 2 [2, 2, 11, 13, 1827937, 2020468111, 1396485827368091, 2324748392237119]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1827937
    · exact prime_2020468111
    · exact prime_1396485827368091
    · exact prime_2324748392237119
  · decide +kernel
  · decide +kernel

private theorem prime_876769 : Nat.Prime 876769 := by
  apply lucas_factors 876769 7 [2, 2, 2, 2, 2, 3, 9133]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply lucas_factors 31618624099079 17 [2, 1789, 10079, 876769]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_876769
  · decide +kernel
  · decide +kernel

private theorem prime_10608557 : Nat.Prime 10608557 := by
  apply lucas_factors 10608557 2 [2, 2, 7, 223, 1699]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_100297 : Nat.Prime 100297 := by
  apply lucas_factors 100297 13 [2, 2, 2, 3, 3, 7, 199]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_1604753 : Nat.Prime 1604753 := by
  apply lucas_factors 1604753 3 [2, 2, 2, 2, 100297]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl
    · norm_num1
    · exact prime_100297
  · decide +kernel
  · decide +kernel

private theorem prime_41723579 : Nat.Prime 41723579 := by
  apply lucas_factors 41723579 2 [2, 13, 1604753]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1604753
  · decide +kernel
  · decide +kernel

private theorem prime_83447159 : Nat.Prime 83447159 := by
  apply lucas_factors 83447159 11 [2, 41723579]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · norm_num1
    · exact prime_41723579
  · decide +kernel
  · decide +kernel

private theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply lucas_factors 25353082741699 2 [2, 3, 3, 16879, 83447159]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_83447159
  · decide +kernel
  · decide +kernel

private theorem prime_10948139 : Nat.Prime 10948139 := by
  apply lucas_factors 10948139 2 [2, 23, 29, 29, 283]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply lucas_factors 6130957841 3 [2, 2, 2, 2, 5, 7, 10948139]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_10948139
  · decide +kernel
  · decide +kernel

private theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply lucas_factors 220714482277 5 [2, 2, 3, 3, 6130957841]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_6130957841
  · decide +kernel
  · decide +kernel

private theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply lucas_factors 9243081088796207 5 [2, 20939, 220714482277]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_220714482277
  · decide +kernel
  · decide +kernel

private theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply lucas_factors 1057372046781162536274034354686893329625329 11 [2, 2, 2, 2, 3, 8861, 10608557, 25353082741699, 9243081088796207]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_10608557
    · exact prime_25353082741699
    · exact prime_9243081088796207
  · decide +kernel
  · decide +kernel

private theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply lucas_factors 93461639715357977769163558199606896584051237541638188580280321 43 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_31618624099079
    · exact prime_1057372046781162536274034354686893329625329
  · decide +kernel
  · decide +kernel

private theorem prime_92216851 : Nat.Prime 92216851 := by
  apply lucas_factors 92216851 3 [2, 3, 5, 5, 11, 55889]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_4106600808733 : Nat.Prime 4106600808733 := by
  apply lucas_factors 4106600808733 2 [2, 2, 3, 3, 1237, 92216851]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_92216851
  · decide +kernel
  · decide +kernel

private theorem prime_2220842644284984664160257 : Nat.Prime 2220842644284984664160257 := by
  apply lucas_factors 2220842644284984664160257 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 73, 223, 5407, 4106600808733]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_4106600808733
  · decide +kernel
  · decide +kernel

private theorem prime_871061 : Nat.Prime 871061 := by
  apply lucas_factors 871061 2 [2, 2, 5, 97, 449]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_172999 : Nat.Prime 172999 := by
  apply lucas_factors 172999 6 [2, 3, 3, 7, 1373]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_33225817 : Nat.Prime 33225817 := by
  apply lucas_factors 33225817 5 [2, 2, 2, 3, 13, 109, 977]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_32131505113872971 : Nat.Prime 32131505113872971 := by
  apply lucas_factors 32131505113872971 2 [2, 5, 13, 43, 172999, 33225817]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_172999
    · exact prime_33225817
  · decide +kernel
  · decide +kernel

private theorem prime_83193881 : Nat.Prime 83193881 := by
  apply lucas_factors 83193881 3 [2, 2, 2, 5, 7, 11, 27011]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_64457535648081619 : Nat.Prime 64457535648081619 := by
  apply lucas_factors 64457535648081619 2 [2, 3, 3, 3, 7, 19, 233, 463, 83193881]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_83193881
  · decide +kernel
  · decide +kernel

private theorem prime_34978010634502786713589 : Nat.Prime 34978010634502786713589 := by
  apply lucas_factors 34978010634502786713589 6 [2, 2, 3, 11, 4111, 64457535648081619]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_64457535648081619
  · decide +kernel
  · decide +kernel

private theorem prime_272693971663300508935482867377449426442211453531320321 : Nat.Prime 272693971663300508935482867377449426442211453531320321 := by
  apply lucas_factors 272693971663300508935482867377449426442211453531320321 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 29, 67, 871061, 32131505113872971, 34978010634502786713589]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_871061
    · exact prime_32131505113872971
    · exact prime_34978010634502786713589
  · decide +kernel
  · decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22
  (excluded_residue required_divisor component_divisor power_divides prime_F8_1 lift_power_of_two)

abbrev firstFactor : ℕ := 1238926361552897
abbrev secondFactor : ℕ := 93461639715357977769163558199606896584051237541638188580280321
abbrev firstChild : ℕ := 6813678835133
abbrev secondChild : ℕ := 6858383112618019943789085627966716441736433191317

def forbidden (n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q < 2100 →
  q ∉ ([2,3,5,7,19,31,223,607] : List ℕ) → ¬ q ∣ n

theorem second_factor_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (ha : padicValNat 2 n % 512 = 256) : secondFactor ∣ n := by
  apply required_divisor (d:=256) hn Nat.prime_two h2 (by decide) (by decide +kernel)
  simpa only [Nat.factorization_def _ Nat.prime_two] using ha

set_option maxRecDepth 10000 in
/-- If the larger factor of F8 has odd exponent then both factors of its
    halved successor occur with independently constrained exponents. -/
theorem odd_descendants {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hmem : secondFactor ∣ n) (hf : forbidden n) (h9 : ¬9 ∣ n)
    (ho : Odd (n.factorization secondFactor)) :
    8 ∣ n.factorization firstChild ∧ 16 ∣ n.factorization secondChild ∧
    firstChild^8 ∣ n ∧ secondChild^16 ∣ n := by
  have qprime := prime_93461639715357977769163558199606896584051237541638188580280321
  have aprime := prime_6813678835133
  have bprime := prime_6858383112618019943789085627966716441736433191317
  have shift : secondFactor+1 ∣ secondFactor^n.factorization secondFactor+1 := by
    simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow secondFactor 1
  have ha := component_divisor (d:=firstChild) hn qprime hmem (by decide)
    ((show firstChild ∣ secondFactor+1 by decide).trans shift)
  have hb := component_divisor (d:=secondChild) hn qprime hmem (by decide)
    ((show secondChild ∣ secondFactor+1 by decide).trans shift)
  have a1 := excluded_residue (d:=1) hn aprime ha (by decide : Nat.Coprime 9 2) (by decide) h9
  have a2 := excluded_residue (d:=2) hn aprime ha (by decide : Nat.Coprime 17 2) (by decide)
    (hf 17 (by decide) (by decide) (by decide))
  have a4 := excluded_residue (d:=4) hn aprime ha (by decide : Nat.Coprime 73 2) (by decide)
    (hf 73 (by decide) (by decide) (by decide))
  have b1 := excluded_residue (d:=1) hn bprime hb (by decide : Nat.Coprime 151 2) (by decide)
    (hf 151 (by decide) (by decide) (by decide))
  have b2 := excluded_residue (d:=2) hn bprime hb (by decide : Nat.Coprime 41 2) (by decide)
    (hf 41 (by decide) (by decide) (by decide))
  have b4 := excluded_residue (d:=4) hn bprime hb (by decide : Nat.Coprime 281 2) (by decide)
    (hf 281 (by decide) (by decide) (by decide))
  have b8 := excluded_residue (d:=8) hn bprime hb (by decide : Nat.Coprime 17 2) (by decide)
    (hf 17 (by decide) (by decide) (by decide))
  have ha2 := lift_power_of_two (by decide) (one_dvd _) a1
  have ha4 := lift_power_of_two (by decide) ha2 a2
  have ha8 := lift_power_of_two (by decide) ha4 a4
  have hb2 := lift_power_of_two (by decide) (one_dvd _) b1
  have hb4 := lift_power_of_two (by decide) hb2 b2
  have hb8 := lift_power_of_two (by decide) hb4 b4
  have hb16 := lift_power_of_two (by decide) hb8 b8
  exact ⟨ha8,hb16,power_divides hn aprime ha ha8,power_divides hn bprime hb hb16⟩

theorem even_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : secondFactor ∣ n)
    (hf : forbidden n) (he : Even (n.factorization secondFactor)) :
    8 ∣ n.factorization secondFactor ∧ secondFactor^8 ∣ n := by
  have hprime := prime_93461639715357977769163558199606896584051237541638188580280321
  have h2 := excluded_residue (d:=2) hn hprime hq (by decide : Nat.Coprime 17 2) (by decide)
    (hf 17 (by decide) (by decide) (by decide))
  have h4 := excluded_residue (d:=4) hn hprime hq (by decide : Nat.Coprime 41 2) (by decide)
    (hf 41 (by decide) (by decide) (by decide))
  have h4p := lift_power_of_two (by decide) (even_iff_two_dvd.mp he) h2
  have h8 := lift_power_of_two (by decide) h4p h4
  exact ⟨h8, power_divides hn hprime hq h8⟩
private lemma small_of_product {z : ℕ} (hz : z.Prime) {mass : ℚ}
    (hcap : mass ≤ (1+5/10^12)^3) (h : 5001/5000 < (1+5/(z:ℚ))*mass) : z ≤ 24989 := by
  have hle : z ≤ 25000 := by
    by_contra! hbad
    have hz' : (25001 : ℚ) ≤ z := by exact_mod_cast hbad
    have hfac : (1+5/(z:ℚ)) ≤ 1+5/25001 := by gcongr
    have hu := (mul_le_mul_of_nonneg_left hcap (show (0:ℚ) ≤ 1+5/z by positivity)).trans
      (mul_le_mul_of_nonneg_right hfac (by norm_num))
    exact (show ¬(5001/5000:ℚ)<(1+5/25001)*(1+5/10^12)^3 by norm_num) (h.trans_le hu)
  by_contra! hbad
  interval_cases z <;> norm_num1 at hz

/-- The complementary branch excludes rank three, irrespective of the parity of Q's exponent. -/
theorem four_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hq : secondFactor ∣ n) (hP : firstFactor^8 ∣ n) (hf : forbidden n)
    (hmin : ∀ p ∈ S, 2626 ≤ p) (hsmall : ∃ z ∈ S, z ≤ 1100219)
    (hthick : (5001/5000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hshape : ¬ ∃ z : ℕ, S = {z,firstFactor,secondFactor} ∧ z ≤ 24989) : 4 ≤ S.card := by
  obtain ⟨z,hzS,hzmax⟩ := hsmall
  have hPs : firstFactor ∈ S := (hS _).mpr ⟨prime_F8_1,by decide,
    (Nat.pow_dvd_pow firstFactor (by decide : 2≤8)).trans hP⟩
  have hzP : z ≠ firstFactor := by clear * - hzmax; unfold firstFactor; omega
  have hzQ : z ≠ secondFactor := by clear * - hzmax; unfold secondFactor; omega
  have hzA : z ≠ firstChild := by clear * - hzmax; unfold firstChild; omega
  have hzB : z ≠ secondChild := by clear * - hzmax; unfold secondChild; omega
  rcases Nat.even_or_odd (n.factorization secondFactor) with he|ho
  · have hQ8 := (even_factor hn hq hf he).2
    have hQs := (hS secondFactor).mpr ⟨prime_93461639715357977769163558199606896584051237541638188580280321,
      by decide,(Nat.pow_dvd_pow secondFactor (by decide : 2≤8)).trans hQ8⟩
    let T : Finset ℕ := {z,firstFactor,secondFactor}
    have hpq : firstFactor ≠ secondFactor := by decide
    have hsub : T ⊆ S := by simpa only [T,Finset.insert_subset_iff,Finset.singleton_subset_iff] using ⟨hzS,hPs,hQs⟩
    have hcard : T.card = 3 := by simp [T,hzP,hzQ,hpq]
    by_contra! hlt
    have heq := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    apply hshape
    refine ⟨z,heq,small_of_product ((hS z).mp hzS).1 (mass:=(1+5/(firstFactor:ℚ))*(1+5/(secondFactor:ℚ))) (by norm_num [firstFactor,secondFactor]) ?_⟩
    rw [heq] at hthick
    simpa only [T,Finset.prod_insert (by simp [hzP,hzQ] : z ∉ ({firstFactor,secondFactor}:Finset ℕ)),
      Finset.prod_insert (by simp [hpq] : firstFactor ∉ ({secondFactor}:Finset ℕ)),Finset.prod_singleton] using hthick
  · have h9 : ¬ 9 ∣ n := fun hd => (by decide : ¬2626 ≤ 3) (hmin 3 ((hS 3).mpr ⟨by decide,by decide,hd⟩))
    obtain ⟨_,_,hA,hB⟩ := odd_descendants hn hq hf h9 ho
    have hAs := (hS firstChild).mpr ⟨prime_6813678835133,by decide,
      (Nat.pow_dvd_pow firstChild (by decide : 2≤8)).trans hA⟩
    have hBs := (hS secondChild).mpr ⟨prime_6858383112618019943789085627966716441736433191317,by decide,
      (Nat.pow_dvd_pow secondChild (by decide : 2≤16)).trans hB⟩
    let T : Finset ℕ := {z,firstFactor,firstChild,secondChild}
    have hsub : T ⊆ S := by simpa only [T,Finset.insert_subset_iff,Finset.singleton_subset_iff] using ⟨hzS,hPs,hAs,hBs⟩
    have hcard : T.card = 4 := by
      simp [T,hzP,hzA,hzB,show firstFactor ≠ firstChild by decide,
        show firstFactor ≠ secondChild by decide,show firstChild ≠ secondChild by decide]
    exact hcard ▸ Finset.card_le_card hsub
/-- At rank four the odd case fixes the whole repeated support and makes Q simple. -/
theorem rank_four_odd {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hq : secondFactor ∣ n) (hP : firstFactor^8 ∣ n) (hf : forbidden n)
    (hmin : ∀ p ∈ S, 2626 ≤ p) (hsmall : ∃ z ∈ S, z ≤ 1100219)
    (hthick : (5001/5000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ))) (hk : S.card = 4)
    (ho : Odd (n.factorization secondFactor)) :
    n.factorization secondFactor = 1 ∧ ∃ z ∈ S, z ≤ 24989 ∧ S = {z,firstFactor,firstChild,secondChild} := by
  obtain ⟨z,hzS,hzmax⟩ := hsmall
  have hzP : z ≠ firstFactor := by clear * - hzmax; unfold firstFactor; omega
  have hzQ : z ≠ secondFactor := by clear * - hzmax; unfold secondFactor; omega
  have hzA : z ≠ firstChild := by clear * - hzmax; unfold firstChild; omega
  have hzB : z ≠ secondChild := by clear * - hzmax; unfold secondChild; omega
  have h9 : ¬9 ∣ n := fun hd => (by decide : ¬2626 ≤ 3) (hmin 3 ((hS 3).mpr ⟨by decide,by decide,hd⟩))
  obtain ⟨_,_,hA,hB⟩ := odd_descendants hn hq hf h9 ho
  have hPs := (hS firstFactor).mpr ⟨prime_F8_1,by decide,(Nat.pow_dvd_pow firstFactor (by decide : 2≤8)).trans hP⟩
  have hAs := (hS firstChild).mpr ⟨prime_6813678835133,by decide,(Nat.pow_dvd_pow firstChild (by decide : 2≤8)).trans hA⟩
  have hBs := (hS secondChild).mpr ⟨prime_6858383112618019943789085627966716441736433191317,by decide,(Nat.pow_dvd_pow secondChild (by decide : 2≤16)).trans hB⟩
  let T : Finset ℕ := {z,firstFactor,firstChild,secondChild}
  have hsub : T ⊆ S := by simpa only [T,Finset.insert_subset_iff,Finset.singleton_subset_iff] using ⟨hzS,hPs,hAs,hBs⟩
  have hPA : firstFactor ≠ firstChild := by decide
  have hPB : firstFactor ≠ secondChild := by decide
  have hAB : firstChild ≠ secondChild := by decide
  have hcard : T.card = 4 := by simp [T,hzP,hzA,hzB,hPA,hPB,hAB]
  have hshape := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hnotQ : secondFactor ∉ S := by
    rw [hshape]
    simp [T,Ne.symm hzQ,show secondFactor ≠ firstFactor by decide,show secondFactor ≠ firstChild by decide,
      show secondFactor ≠ secondChild by decide]
  have qp : Nat.Prime secondFactor := prime_93461639715357977769163558199606896584051237541638188580280321
  have hpos := qp.factorization_pos_of_dvd hn.2.ne' hq
  have hlt : ¬ 2 ≤ n.factorization secondFactor := fun h => hnotQ ((hS _).mpr ⟨qp,by decide,
    (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  refine ⟨by omega,z,hzS,?_,hshape⟩
  apply small_of_product ((hS z).mp hzS).1 (mass := (1+5/(firstFactor:ℚ))*((1+5/(firstChild:ℚ))*(1+5/(secondChild:ℚ))))
  · norm_num [firstFactor,firstChild,secondChild]
  · rw [hshape] at hthick
    simpa only [T,Finset.prod_insert (by simp [hzP,hzA,hzB] : z ∉ ({firstFactor,firstChild,secondChild}:Finset ℕ)),
      Finset.prod_insert (by simp [hPA,hPB] : firstFactor ∉ ({firstChild,secondChild}:Finset ℕ)),
      Finset.prod_insert (by simp [hAB] : firstChild ∉ ({secondChild}:Finset ℕ)),Finset.prod_singleton] using hthick
abbrev thirdSeed : ℕ := 2220842644284984664160257
abbrev fifthSeed : ℕ := 272693971663300508935482867377449426442211453531320321

private theorem seedAt {n r d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hr : Nat.Coprime r 2) (hseed : r ∣ 2^(256*d)+1) (ha : padicValNat 2 n%512=256)
    (hd : d ∣ padicValNat 2 n / 256) : r ∣ n := by
  let a := padicValNat 2 n
  have ha' : a%512=256 := ha
  obtain ⟨j,hj⟩ := hd
  change a/256=d*j at hj
  have hm : Odd (a/256) := ⟨a/512,by omega⟩
  rw [hj] at hm
  have hoj := (Nat.odd_mul.mp hm).2
  have he : a=(256*d)*j := by
    calc
      a=256*(a/256) := by omega
      _=(256*d)*j := by rw [hj,Nat.mul_assoc]
  apply component_divisor hn Nat.prime_two h2 hr
  rw [show n.factorization 2 = a from Nat.factorization_def _ Nat.prime_two,he]
  exact hseed.trans (by simpa only [one_pow,←pow_mul] using hoj.nat_add_dvd_pow_add_pow (2^(256*d)) 1)

set_option maxRecDepth 10000 in
/-- The Cunningham 768+ and 1280+ entries force independent repeated prime powers,
    independently of the exponent at the larger factor of F8. -/
theorem further_seeds {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hmin : ∀ p ∈ S,2626 ≤ p)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (hf : forbidden n) (ha : padicValNat 2 n%512=256) :
    (3 ∣ padicValNat 2 n / 256 → thirdSeed^4 ∣ n) ∧ (5 ∣ padicValNat 2 n / 256 → fifthSeed^8 ∣ n) := by
  constructor
  · intro hd
    have hp := prime_2220842644284984664160257
    have hs := seedAt hn h2 (by decide : Nat.Coprime thirdSeed 2) (d:=3) (by decide +kernel) ha hd
    have h1 := excluded_residue (d:=1) hn hp hs (by decide : Nat.Coprime 151 2) (by decide) (hf 151 (by decide) (by decide) (by decide))
    have h2e := excluded_residue (d:=2) hn hp hs (by decide : Nat.Coprime 401 2) (by decide) (hf 401 (by decide) (by decide) (by decide))
    exact power_divides hn hp hs (lift_power_of_two (by decide) (lift_power_of_two (by decide) (one_dvd _) h1) h2e)
  · intro hd
    have hp := prime_272693971663300508935482867377449426442211453531320321
    have hs := seedAt hn h2 (by decide : Nat.Coprime fifthSeed 2) (d:=5) (by decide +kernel) ha hd
    have h1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22.excluded_residue_pair
      (d:=1) (r:=5) (q:=3) hn hS hmin hp hs (by decide) (by decide) h5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2e := excluded_residue (d:=2) hn hp hs (by decide : Nat.Coprime 17 2) (by decide) (hf 17 (by decide) (by decide) (by decide))
    have h4e := excluded_residue (d:=4) hn hp hs (by decide : Nat.Coprime 97 2) (by decide) (hf 97 (by decide) (by decide) (by decide))
    exact power_divides hn hp hs (lift_power_of_two (by decide) (lift_power_of_two (by decide) (lift_power_of_two (by decide) (one_dvd _) h1) h2e) h4e)

theorem rank_four_coprime {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hmin : ∀ p ∈ S,2626 ≤ p)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (hf : forbidden n) (ha : padicValNat 2 n%512=256)
    (hz : z ≤ 24989) (hshape : S = {z,firstFactor,firstChild,secondChild}) :
    Nat.Coprime (padicValNat 2 n/256) 15 := by
  have hseed := further_seeds hn hS hmin h2 h5 hf ha
  have hnot {r : ℕ} (hr : r.Prime) (hrz : 24989<r) (hrP : r≠firstFactor)
      (hrA : r≠firstChild) (hrB : r≠secondChild) : ¬r^2∣n := by
    intro hd
    have hm := (hS r).mpr ⟨hr,by omega,hd⟩
    rw [hshape] at hm
    simp [show r≠z by omega,hrP,hrA,hrB] at hm
  have h3 : ¬3 ∣ padicValNat 2 n/256 := fun h =>
    hnot prime_2220842644284984664160257 (by decide) (by decide) (by decide) (by decide)
      ((Nat.pow_dvd_pow thirdSeed (by decide : 2≤4)).trans (hseed.1 h))
  have h5' : ¬5 ∣ padicValNat 2 n/256 := fun h =>
    hnot prime_272693971663300508935482867377449426442211453531320321 (by decide) (by decide) (by decide) (by decide)
      ((Nat.pow_dvd_pow fifthSeed (by decide : 2≤8)).trans (hseed.2 h))
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right (Nat.prime_five.coprime_iff_not_dvd.mpr h5').symm

end FermatEightRank

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hn S hS h2 h5 hmin hsmall hthick hf ha hP
  have hq := FermatEightRank.second_factor_mem hn h2 ha
  have h9 : ¬ 9 ∣ n := fun hd => (by decide : ¬2626≤3) (hmin 3 ((hS 3).mpr ⟨by decide,by decide,hd⟩))
  have hseed := FermatEightRank.further_seeds hn hS hmin h2 h5 hf ha
  refine ⟨?_, fun he => (FermatEightRank.even_factor hn hq hf he).2, ?_, hseed.1, hseed.2, ?_⟩
  · by_cases h : ∃ z : ℕ, S = {z,FermatEightRank.firstFactor,FermatEightRank.secondFactor} ∧ z≤24989
    · exact Or.inr h
    · exact Or.inl (FermatEightRank.four_repeated hn hS hq hP hf hmin hsmall hthick h)
  · intro ho
    exact (FermatEightRank.odd_descendants hn hq hf h9 ho).2.2
  · intro hk ho
    obtain ⟨hQ,z,hz,hzle,hshape⟩ := FermatEightRank.rank_four_odd hn hS hq hP hf hmin hsmall hthick hk ho
    exact ⟨hQ,FermatEightRank.rank_four_coprime hn hS hmin h2 h5 hf ha hzle hshape,z,hz,hzle,hshape⟩
