import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1

/-! In this branch the sole repeated odd prime is 11. A prime-divisor sieve
forces its exponent e to be at least 194, with e either 2 modulo 4 or divisible
by 8192. Two separate questions remain: for fixed admissible e, bound the
prime divisors of the squarefree number 2^a+1; and keep the product of
(1+1/p) over the simple odd primes a uniform positive distance below 2.
The balance equation shows that convergence of this product to 2 requires
both a and e to grow. A gap bounds one exponent; the fixed-e result then
controls the other one. All factor and primality certificates are rechecked
in Lean. FactorDB supplied some candidate factors of 11^d+1. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1 (prime_of_cert)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private lemma lift_divisor {d e : ℕ} (hd : d ∣ e) (hn : e % (2*d) ≠ d) : 2*d ∣ e := by
  obtain ⟨k,rfl⟩ := hd
  rcases Nat.even_or_odd k with ⟨t,ht⟩ | ⟨t,ht⟩
  · exact ⟨t, by rw [ht]; ring⟩
  · exfalso
    apply hn
    rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left]
    have hk : k%2=1 := by omega
    simp [hk]

set_option maxRecDepth 30000 in
private lemma prime7321 : Nat.Prime 7321 := by
  apply prime_of_cert 7321 7 [2, 2, 2, 3, 5, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime212601841 : Nat.Prime 212601841 := by
  apply prime_of_cert 212601841 34 [2, 2, 2, 2, 3, 5, 11, 11, 7321] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime7321
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime251857 : Nat.Prime 251857 := by
  apply prime_of_cert 251857 13 [2, 2, 2, 2, 3, 3, 3, 11, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime125929 : Nat.Prime 125929 := by
  apply prime_of_cert 125929 13 [2, 2, 2, 3, 3, 3, 11, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime10657 : Nat.Prime 10657 := by
  apply prime_of_cert 10657 7 [2, 2, 2, 2, 2, 3, 3, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime20113 : Nat.Prime 20113 := by
  apply prime_of_cert 20113 10 [2, 2, 2, 2, 3, 419] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime9768997162071483134919121 : Nat.Prime 9768997162071483134919121 := by
  apply prime_of_cert 9768997162071483134919121 47 [2, 2, 2, 2, 3, 3, 5, 7, 11, 11, 13, 19, 37, 1117, 7321, 10657, 20113] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime7321
    | exact prime10657
    | exact prime20113
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime13879 : Nat.Prime 13879 := by
  apply prime_of_cert 13879 6 [2, 3, 3, 3, 257] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime1990415149 : Nat.Prime 1990415149 := by
  apply prime_of_cert 1990415149 2 [2, 2, 3, 17, 19, 37, 13879] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime13879
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime201757 : Nat.Prime 201757 := by
  apply prime_of_cert 201757 5 [2, 2, 3, 17, 23, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime93479 : Nat.Prime 93479 := by
  apply prime_of_cert 93479 7 [2, 7, 11, 607] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime14173 : Nat.Prime 14173 := by
  apply prime_of_cert 14173 2 [2, 2, 3, 1181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime36708071 : Nat.Prime 36708071 := by
  apply prime_of_cert 36708071 7 [2, 5, 7, 37, 14173] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime14173
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime14536396117 : Nat.Prime 14536396117 := by
  apply prime_of_cert 14536396117 2 [2, 2, 3, 3, 11, 36708071] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime36708071
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime6397 : Nat.Prime 6397 := by
  apply prime_of_cert 6397 2 [2, 2, 3, 13, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime25589 : Nat.Prime 25589 := by
  apply prime_of_cert 25589 2 [2, 2, 6397] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | exact prime6397
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime4311672901046383796549 : Nat.Prime 4311672901046383796549 := by
  apply prime_of_cert 4311672901046383796549 2 [2, 2, 31, 25589, 93479, 14536396117] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime25589
    | exact prime93479
    | exact prime14536396117
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime156901 : Nat.Prime 156901 := by
  apply prime_of_cert 156901 6 [2, 2, 3, 5, 5, 523] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime46146251 : Nat.Prime 46146251 := by
  apply prime_of_cert 46146251 6 [2, 5, 5, 5, 5, 19, 29, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime316955440822738177 : Nat.Prime 316955440822738177 := by
  apply prime_of_cert 316955440822738177 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 156901, 46146251] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime156901
    | exact prime46146251
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime6678701 : Nat.Prime 6678701 := by
  apply prime_of_cert 6678701 3 [2, 2, 5, 5, 7, 7, 29, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime44059 : Nat.Prime 44059 := by
  apply prime_of_cert 44059 2 [2, 3, 7, 1049] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime410982353 : Nat.Prime 410982353 := by
  apply prime_of_cert 410982353 3 [2, 2, 2, 2, 11, 53, 44059] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime44059
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime1291321673 : Nat.Prime 1291321673 := by
  apply prime_of_cert 1291321673 3 [2, 2, 2, 59, 1223, 2237] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime47271776033 : Nat.Prime 47271776033 := by
  apply prime_of_cert 47271776033 3 [2, 2, 2, 2, 2, 13, 67, 373, 4547] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime192553 : Nat.Prime 192553 := by
  apply prime_of_cert 192553 5 [2, 2, 2, 3, 71, 113] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime146203 : Nat.Prime 146203 := by
  apply prime_of_cert 146203 2 [2, 3, 7, 59, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime1754437 : Nat.Prime 1754437 := by
  apply prime_of_cert 1754437 5 [2, 2, 3, 146203] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | exact prime146203
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime21621681589 : Nat.Prime 21621681589 := by
  apply prime_of_cert 21621681589 2 [2, 2, 3, 13, 79, 1754437] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime1754437
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime4331273 : Nat.Prime 4331273 := by
  apply prime_of_cert 4331273 5 [2, 2, 2, 11, 83, 593] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime46993 : Nat.Prime 46993 := by
  apply prime_of_cert 46993 5 [2, 2, 2, 2, 3, 11, 89] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime23497 : Nat.Prime 23497 := by
  apply prime_of_cert 23497 5 [2, 2, 2, 3, 11, 89] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime30187 : Nat.Prime 30187 := by
  apply prime_of_cert 30187 5 [2, 3, 3, 3, 13, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime19319 : Nat.Prime 19319 := by
  apply prime_of_cert 19319 11 [2, 13, 743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime38639 : Nat.Prime 38639 := by
  apply prime_of_cert 38639 29 [2, 19319] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl <;> first
    | exact prime19319
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime158003 : Nat.Prime 158003 := by
  apply prime_of_cert 158003 2 [2, 13, 59, 103] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime459565845280093 : Nat.Prime 459565845280093 := by
  apply prime_of_cert 459565845280093 2 [2, 2, 3, 3, 3, 17, 41, 38639, 158003] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime38639
    | exact prime158003
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime432205133115497383153 : Nat.Prime 432205133115497383153 := by
  apply prime_of_cert 432205133115497383153 5 [2, 2, 2, 2, 3, 3, 3, 7, 311, 459565845280093] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime459565845280093
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime25409 : Nat.Prime 25409 := by
  apply prime_of_cert 25409 3 [2, 2, 2, 2, 2, 2, 397] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime51283 : Nat.Prime 51283 := by
  apply prime_of_cert 51283 2 [2, 3, 3, 7, 11, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime205133 : Nat.Prime 205133 := by
  apply prime_of_cert 205133 2 [2, 2, 51283] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first
    | exact prime51283
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime7686743777 : Nat.Prime 7686743777 := by
  apply prime_of_cert 7686743777 3 [2, 2, 2, 2, 2, 1171, 205133] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime205133
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime24218746606094333 : Nat.Prime 24218746606094333 := by
  apply prime_of_cert 24218746606094333 2 [2, 2, 31, 25409, 7686743777] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime25409
    | exact prime7686743777
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime1578535964835518545627495431146947018052208210150401 : Nat.Prime 1578535964835518545627495431146947018052208210150401 := by
  apply prime_of_cert 1578535964835518545627495431146947018052208210150401 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 13, 17, 883, 30187, 24218746606094333, 432205133115497383153] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime30187
    | exact prime24218746606094333
    | exact prime432205133115497383153
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime6229 : Nat.Prime 6229 := by
  apply prime_of_cert 6229 2 [2, 2, 3, 3, 173] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime1760464897 : Nat.Prime 1760464897 := by
  apply prime_of_cert 1760464897 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 6229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime6229
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime880232449 : Nat.Prime 880232449 := by
  apply prime_of_cert 880232449 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 6229] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime6229
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime592476821 : Nat.Prime 592476821 := by
  apply prime_of_cert 592476821 7 [2, 2, 5, 13, 13, 59, 2971] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime1184953643 : Nat.Prime 1184953643 := by
  apply prime_of_cert 1184953643 2 [2, 592476821] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl <;> first
    | exact prime592476821
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime181688942081191 : Nat.Prime 181688942081191 := by
  apply prime_of_cert 181688942081191 3 [2, 3, 5, 19, 269, 1184953643] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime1184953643
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime668960152470852980519 : Nat.Prime 668960152470852980519 := by
  apply prime_of_cert 668960152470852980519 11 [2, 11, 29, 29, 199, 181688942081191] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime181688942081191
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime39113 : Nat.Prime 39113 := by
  apply prime_of_cert 39113 3 [2, 2, 2, 4889] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime2190329 : Nat.Prime 2190329 := by
  apply prime_of_cert 2190329 6 [2, 2, 2, 7, 39113] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime39113
    | norm_num

set_option maxRecDepth 30000 in
private lemma prime72019615177179018262963851313153 : Nat.Prime 72019615177179018262963851313153 := by
  apply prime_of_cert 72019615177179018262963851313153 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2190329, 668960152470852980519] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime2190329
    | exact prime668960152470852980519
    | norm_num

-- Uniform exclusions for odd multiples of each index in the certificate.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2400000 in
theorem exponent_sieve {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (ha4 : a%4=2) (p5 : 5 ∈ P) (p61 : 61 ∈ P) (p13 : 13 ∉ P)
    (hex : e%4=2 ∨ e%64=0) (he : 6 ≤ e)
    (prior : ∀ k ∈ ({7,8,11,14,15,19,23,24,27,28} : Finset ℕ), e % (2*2^k) ≠ 2^k) :
    194 ≤ e ∧ (e%4=2 ∨ 8192 ∣ e) := by
  obtain ⟨reach, _, unique, reserve, _, _, seed, _⟩ := facts hP (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 11)) balance
  have ban3 (p : ℕ) (hp : p ∈ P) (hne : p ≠ 5) (h : 3 ∣ p+1) : False :=
    hne (unique 3 (by norm_num) (by decide) (by decide) p hp 5 p5 h (by decide))
  have ban31 (p : ℕ) (hp : p ∈ P) (hne : p ≠ 61) (h : 31 ∣ p+1) : False :=
    hne (unique 31 (by norm_num) (by decide) (by decide) p hp 61 p61 h (by decide))
  have ban5 (p : ℕ) (hp : p ∈ P) (h : 5 ∣ p+1) : False :=
    reserve 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha4) p hp h
  have ex6 : e % 12 ≠ 6 := by
    intro hj
    have hd : 13 ∣ 1+11^e := (by decide +kernel : 13 ∣ 1+11^6).trans (one_add_pow_dvd_of_odd_mul (e0 := 6) hj)
    have h0 := seed 13 (by norm_num) (by decide) (by decide) hd
    exact p13 h0
  have ex10 : e % 20 ≠ 10 := by
    intro hj
    have hd : 212601841 ∣ 1+11^e := (by decide +kernel : 212601841 ∣ 1+11^10).trans (one_add_pow_dvd_of_odd_mul (e0 := 10) hj)
    have h0 := seed 212601841 prime212601841 (by decide) (by decide) hd
    have h1 := reach 29 (by norm_num) (by decide) (by decide) 212601841 h0 (by decide)
    exact ban3 29 h1 (by decide) (by decide)
  have ex14 : e % 28 ≠ 14 := by
    intro hj
    have hd : 29 ∣ 1+11^e := (by decide +kernel : 29 ∣ 1+11^14).trans (one_add_pow_dvd_of_odd_mul (e0 := 14) hj)
    have h0 := seed 29 (by norm_num) (by decide) (by decide) hd
    exact ban3 29 h0 (by decide) (by decide)
  have ex22 : e % 44 ≠ 22 := by
    intro hj
    have hd : 251857 ∣ 1+11^e := (by decide +kernel : 251857 ∣ 1+11^22).trans (one_add_pow_dvd_of_odd_mul (e0 := 22) hj)
    have h0 := seed 251857 prime251857 (by decide) (by decide) hd
    have h1 := reach 125929 prime125929 (by decide) (by decide) 251857 h0 (by decide)
    exact ban5 125929 h1 (by decide)
  have ex26 : e % 52 ≠ 26 := by
    intro hj
    have hd : 9768997162071483134919121 ∣ 1+11^e := (by decide +kernel : 9768997162071483134919121 ∣ 1+11^26).trans (one_add_pow_dvd_of_odd_mul (e0 := 26) hj)
    have h0 := seed 9768997162071483134919121 prime9768997162071483134919121 (by decide) (by decide) hd
    have h1 := reach 929 (by norm_num) (by decide) (by decide) 9768997162071483134919121 h0 (by decide)
    exact ban3 929 h1 (by decide) (by decide)
  have ex34 : e % 68 ≠ 34 := by
    intro hj
    have hd : 137 ∣ 1+11^e := (by decide +kernel : 137 ∣ 1+11^34).trans (one_add_pow_dvd_of_odd_mul (e0 := 34) hj)
    have h0 := seed 137 (by norm_num) (by decide) (by decide) hd
    exact ban3 137 h0 (by decide) (by decide)
  have ex38 : e % 76 ≠ 38 := by
    intro hj
    have hd : 1990415149 ∣ 1+11^e := (by decide +kernel : 1990415149 ∣ 1+11^38).trans (one_add_pow_dvd_of_odd_mul (e0 := 38) hj)
    have h0 := seed 1990415149 prime1990415149 (by decide) (by decide) hd
    exact ban5 1990415149 h0 (by decide)
  have ex46 : e % 92 ≠ 46 := by
    intro hj
    have hd : 201757 ∣ 1+11^e := (by decide +kernel : 201757 ∣ 1+11^46).trans (one_add_pow_dvd_of_odd_mul (e0 := 46) hj)
    have h0 := seed 201757 prime201757 (by decide) (by decide) hd
    have h1 := reach 281 (by norm_num) (by decide) (by decide) 201757 h0 (by decide)
    exact ban3 281 h1 (by decide) (by decide)
  have ex58 : e % 116 ≠ 58 := by
    intro hj
    have hd : 349 ∣ 1+11^e := (by decide +kernel : 349 ∣ 1+11^58).trans (one_add_pow_dvd_of_odd_mul (e0 := 58) hj)
    have h0 := seed 349 (by norm_num) (by decide) (by decide) hd
    exact ban5 349 h0 (by decide)
  have ex62 : e % 124 ≠ 62 := by
    intro hj
    have hd : 4311672901046383796549 ∣ 1+11^e := (by decide +kernel : 4311672901046383796549 ∣ 1+11^62).trans (one_add_pow_dvd_of_odd_mul (e0 := 62) hj)
    have h0 := seed 4311672901046383796549 prime4311672901046383796549 (by decide) (by decide) hd
    exact ban3 4311672901046383796549 h0 (by decide) (by decide)
  have ex64 : e % 128 ≠ 64 := by
    intro hj
    have hd : 316955440822738177 ∣ 1+11^e := (by decide +kernel : 316955440822738177 ∣ 1+11^64).trans (one_add_pow_dvd_of_odd_mul (e0 := 64) hj)
    have h0 := seed 316955440822738177 prime316955440822738177 (by decide) (by decide) hd
    have h1 := reach 251 (by norm_num) (by decide) (by decide) 316955440822738177 h0 (by decide)
    exact ban3 251 h1 (by decide) (by decide)
  have ex74 : e % 148 ≠ 74 := by
    intro hj
    have hd : 149 ∣ 1+11^e := (by decide +kernel : 149 ∣ 1+11^74).trans (one_add_pow_dvd_of_odd_mul (e0 := 74) hj)
    have h0 := seed 149 (by norm_num) (by decide) (by decide) hd
    exact ban3 149 h0 (by decide) (by decide)
  have ex82 : e % 164 ≠ 82 := by
    intro hj
    have hd : 2789 ∣ 1+11^e := (by decide +kernel : 2789 ∣ 1+11^82).trans (one_add_pow_dvd_of_odd_mul (e0 := 82) hj)
    have h0 := seed 2789 (by norm_num) (by decide) (by decide) hd
    exact ban3 2789 h0 (by decide) (by decide)
  have ex86 : e % 172 ≠ 86 := by
    intro hj
    have hd : 173 ∣ 1+11^e := (by decide +kernel : 173 ∣ 1+11^86).trans (one_add_pow_dvd_of_odd_mul (e0 := 86) hj)
    have h0 := seed 173 (by norm_num) (by decide) (by decide) hd
    exact ban3 173 h0 (by decide) (by decide)
  have ex94 : e % 188 ≠ 94 := by
    intro hj
    have hd : 6678701 ∣ 1+11^e := (by decide +kernel : 6678701 ∣ 1+11^94).trans (one_add_pow_dvd_of_odd_mul (e0 := 94) hj)
    have h0 := seed 6678701 prime6678701 (by decide) (by decide) hd
    exact ban3 6678701 h0 (by decide) (by decide)
  have ex106 : e % 212 ≠ 106 := by
    intro hj
    have hd : 410982353 ∣ 1+11^e := (by decide +kernel : 410982353 ∣ 1+11^106).trans (one_add_pow_dvd_of_odd_mul (e0 := 106) hj)
    have h0 := seed 410982353 prime410982353 (by decide) (by decide) hd
    exact ban3 410982353 h0 (by decide) (by decide)
  have ex118 : e % 236 ≠ 118 := by
    intro hj
    have hd : 1291321673 ∣ 1+11^e := (by decide +kernel : 1291321673 ∣ 1+11^118).trans (one_add_pow_dvd_of_odd_mul (e0 := 118) hj)
    have h0 := seed 1291321673 prime1291321673 (by decide) (by decide) hd
    exact ban3 1291321673 h0 (by decide) (by decide)
  have ex122 : e % 244 ≠ 122 := by
    intro hj
    have hd : 733 ∣ 1+11^e := (by decide +kernel : 733 ∣ 1+11^122).trans (one_add_pow_dvd_of_odd_mul (e0 := 122) hj)
    have h0 := seed 733 (by norm_num) (by decide) (by decide) hd
    have h1 := reach 367 (by norm_num) (by decide) (by decide) 733 h0 (by decide)
    have h2 := reach 23 (by norm_num) (by decide) (by decide) 367 h1 (by decide)
    exact ban3 23 h2 (by decide) (by decide)
  have ex134 : e % 268 ≠ 134 := by
    intro hj
    have hd : 47271776033 ∣ 1+11^e := (by decide +kernel : 47271776033 ∣ 1+11^134).trans (one_add_pow_dvd_of_odd_mul (e0 := 134) hj)
    have h0 := seed 47271776033 prime47271776033 (by decide) (by decide) hd
    exact ban3 47271776033 h0 (by decide) (by decide)
  have ex142 : e % 284 ≠ 142 := by
    intro hj
    have hd : 192553 ∣ 1+11^e := (by decide +kernel : 192553 ∣ 1+11^142).trans (one_add_pow_dvd_of_odd_mul (e0 := 142) hj)
    have h0 := seed 192553 prime192553 (by decide) (by decide) hd
    have h1 := reach 2239 (by norm_num) (by decide) (by decide) 192553 h0 (by decide)
    exact ban5 2239 h1 (by decide)
  have ex146 : e % 292 ≠ 146 := by
    intro hj
    have hd : 293 ∣ 1+11^e := (by decide +kernel : 293 ∣ 1+11^146).trans (one_add_pow_dvd_of_odd_mul (e0 := 146) hj)
    have h0 := seed 293 (by norm_num) (by decide) (by decide) hd
    exact ban3 293 h0 (by decide) (by decide)
  have ex158 : e % 316 ≠ 158 := by
    intro hj
    have hd : 21621681589 ∣ 1+11^e := (by decide +kernel : 21621681589 ∣ 1+11^158).trans (one_add_pow_dvd_of_odd_mul (e0 := 158) hj)
    have h0 := seed 21621681589 prime21621681589 (by decide) (by decide) hd
    exact ban5 21621681589 h0 (by decide)
  have ex166 : e % 332 ≠ 166 := by
    intro hj
    have hd : 4331273 ∣ 1+11^e := (by decide +kernel : 4331273 ∣ 1+11^166).trans (one_add_pow_dvd_of_odd_mul (e0 := 166) hj)
    have h0 := seed 4331273 prime4331273 (by decide) (by decide) hd
    exact ban3 4331273 h0 (by decide) (by decide)
  have ex178 : e % 356 ≠ 178 := by
    intro hj
    have hd : 46993 ∣ 1+11^e := (by decide +kernel : 46993 ∣ 1+11^178).trans (one_add_pow_dvd_of_odd_mul (e0 := 178) hj)
    have h0 := seed 46993 prime46993 (by decide) (by decide) hd
    have h1 := reach 23497 prime23497 (by decide) (by decide) 46993 h0 (by decide)
    exact ban31 23497 h1 (by decide) (by decide)
  have ex512 : e % 1024 ≠ 512 := by
    intro hj
    have hd : 1578535964835518545627495431146947018052208210150401 ∣ 1+11^e := (by decide +kernel : 1578535964835518545627495431146947018052208210150401 ∣ 1+11^512).trans (one_add_pow_dvd_of_odd_mul (e0 := 512) hj)
    have h0 := seed 1578535964835518545627495431146947018052208210150401 prime1578535964835518545627495431146947018052208210150401 (by decide) (by decide) hd
    exact ban3 1578535964835518545627495431146947018052208210150401 h0 (by decide) (by decide)
  have ex1024 : e % 2048 ≠ 1024 := by
    intro hj
    have hd : 1760464897 ∣ 1+11^e := (by decide +kernel : 1760464897 ∣ 1+11^1024).trans (one_add_pow_dvd_of_odd_mul (e0 := 1024) hj)
    have h0 := seed 1760464897 prime1760464897 (by decide) (by decide) hd
    have h1 := reach 880232449 prime880232449 (by decide) (by decide) 1760464897 h0 (by decide)
    exact ban5 880232449 h1 (by decide)
  have ex4096 : e % 8192 ≠ 4096 := by
    intro hj
    have hd : 72019615177179018262963851313153 ∣ 1+11^e := (by decide +kernel : 72019615177179018262963851313153 ∣ 1+11^4096).trans (one_add_pow_dvd_of_odd_mul (e0 := 4096) hj)
    have h0 := seed 72019615177179018262963851313153 prime72019615177179018262963851313153 (by decide) (by decide) hd
    have h1 := reach 167 (by norm_num) (by decide) (by decide) 72019615177179018262963851313153 h0 (by decide)
    exact ban3 167 h1 (by decide) (by decide)
  have ex128 := prior 7 (by decide)
  have ex256 := prior 8 (by decide)
  have ex2048 := prior 11 (by decide)
  norm_num at ex128 ex256 ex2048
  constructor
  · by_contra! h
    have allCovered : ∀ x : Fin 194, 6 ≤ x.val → (x.val%4=2 ∨ x.val%64=0) → ∃ d ∈ ([6, 10, 14, 22, 26, 34, 38, 46, 58, 62, 64, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178, 128] : List ℕ), x.val % (2*d)=d := by decide +kernel
    obtain ⟨d, hd, hh⟩ := allCovered ⟨e,h⟩ he hex
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ex6 hh
      | exact ex10 hh
      | exact ex14 hh
      | exact ex22 hh
      | exact ex26 hh
      | exact ex34 hh
      | exact ex38 hh
      | exact ex46 hh
      | exact ex58 hh
      | exact ex62 hh
      | exact ex64 hh
      | exact ex74 hh
      | exact ex82 hh
      | exact ex86 hh
      | exact ex94 hh
      | exact ex106 hh
      | exact ex118 hh
      | exact ex122 hh
      | exact ex134 hh
      | exact ex142 hh
      | exact ex146 hh
      | exact ex158 hh
      | exact ex166 hh
      | exact ex178 hh
      | exact ex128 hh
  · rcases hex with h | h
    · exact Or.inl h
    · right
      have h64 : 64 ∣ e := Nat.dvd_of_mod_eq_zero h
      exact lift_divisor (lift_divisor (lift_divisor (lift_divisor (lift_divisor
        (lift_divisor (lift_divisor h64 ex64) ex128) ex256) ex512) ex1024) ex2048) ex4096


private lemma split_at_gap {u v p s D : ℕ} (hu : 0<u) (hv : 0<v) (hp : 0<p) (hs : 0<s)
    (hbalance : (u+1)*(1+v)*s = 2*u*v*p) (hgap : p ≤ D*(2*p-s)) :
    u ≤ 6*D ∨ v ≤ 6*D := by
  let G := 2*p-s
  have hslt : s < 2*p := by
    apply Nat.lt_of_mul_lt_mul_left (a := u*v)
    calc
      u*v*s < (u+1)*(1+v)*s := Nat.mul_lt_mul_of_pos_right (by nlinarith) hs
      _ = (u*v)*(2*p) := by rw [hbalance]; ring
  have hsub : G+s=2*p := Nat.sub_add_cancel hslt.le
  have hiden : u*v*G = (u+v+1)*s := by
    nlinarith only [congrArg (fun t : ℕ => u*v*t) hsub, hbalance]
  by_contra! h
  obtain ⟨hdu,hdv⟩ := h
  have hlarge : 2*D*(u+v+1)<u*v := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right hdu hv, Nat.mul_lt_mul_of_pos_right hdv hu,
      Nat.mul_le_mul_left (2*D) (show 1 ≤ v from hv)]
  change p ≤ D*G at hgap
  nlinarith only [Nat.mul_le_mul_left (u*v) hgap,
    Nat.mul_le_mul_left (D*(u+v+1)) hslt.le,
    Nat.mul_lt_mul_of_pos_right hlarge hp, congrArg (fun t : ℕ => D*t) hiden]

private lemma bound_from_binary_primes {a B : ℕ} (hs : Squarefree (2^a+1))
    (hb : ∀ q : ℕ, q.Prime → q ∣ 2^a+1 → q ≤ B) :
    a ≤ ∏ q ∈ Icc 1 B, q := by
  have hsub : (2^a+1).primeFactors ⊆ Icc 1 B := by
    intro q h
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).pos,
      hb q (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)⟩
  have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) hsub
  rw [Nat.prod_primeFactors_of_squarefree hs] at hdiv
  have bound := Nat.le_of_dvd (Finset.prod_pos (fun q (h : q ∈ Icc 1 B) => (mem_Icc.mp h).1)) hdiv
  have h := Nat.lt_two_pow_self (n := a)
  omega

def H1 : Prop :=
  ∀ e : ℕ, 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) → ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    ∀ q : ℕ, q.Prime → q ∣ 2^a+1 → q ≤ B

def H2 : Prop :=
  ∃ D : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) →
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    (∏ p ∈ P, p) ≤ D * (2*(∏ p ∈ P, p) - ∏ p ∈ P, (p+1))

lemma combine_bounds (fixed : H1) (gap : H2) : ∃ A : ℕ, ∀ (a e : ℕ) (P : Finset ℕ),
    194 ≤ e ∧ (e%4=2 ∨ 8192 ∣ e) → 64 ≤ a → a%4=2 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    a ≤ A := by
  classical
  obtain ⟨D,hD⟩ := gap
  let B (e : ℕ) : ℕ := if h : 194 ≤ e ∧ (e%4=2 ∨ 8192 ∣ e) then (fixed e h.1 h.2).choose else 0
  let F (e : ℕ) : ℕ := ∏ q ∈ Icc 1 (B e), q
  refine ⟨max (6*D) ((range (6*D+1)).sup F), ?_⟩
  intro a e P constraints ha ha4 hP zP incl excl E
  have hQ := hD a e P constraints.1 constraints.2 ha ha4 hP zP incl excl E
  have hp0 : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p h => (hP p h).1.pos)
  have hs0 : 0 < ∏ p ∈ P, (p+1) := Finset.prod_pos (fun p _ => Nat.zero_lt_succ p)
  have E' : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1))=2*2^a*11^e*(∏ p ∈ P, p) := by
    simpa [pow_succ, Nat.mul_comm (2^a) 2] using E
  rcases split_at_gap (by positivity) (by positivity) hp0 hs0 E' hQ with haSmall | heSmall
  · exact le_trans (le_trans (Nat.lt_two_pow_self (n := a)).le haSmall) (le_max_left _ _)
  · have heB : e < 6*D+1 := Nat.lt_succ_of_le ((Nat.lt_pow_self (n := e) (by decide : 1 < 11)).le.trans heSmall)
    have hb : ∀ q : ℕ, q.Prime → q ∣ 2^a+1 → q ≤ B e := by
      simpa only [B,dif_pos constraints] using
        ((fixed e constraints.1 constraints.2).choose_spec a P ha ha4 hP zP incl excl E)
    have square := (facts hP (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 11)) E).2.2.2.2.1
    have hs : Squarefree (2^a+1) := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hd
      have hdiv := (dvd_mul_right p p).trans hd
      by_cases h2 : p=2
      · subst p
        have pos : a≠0 := (lt_of_lt_of_le (by decide : 0 < 64) ha).ne'
        have heven : 2 ∣ 2^a := dvd_pow_self 2 pos
        exact (by decide : ¬ (2 : ℕ) ∣ 1) ((Nat.dvd_add_right heven).mp hdiv)
      by_cases h11 : p=11
      · subst p
        have even : Even a := Nat.even_iff.mpr (by rw [← Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4), ha4])
        exact Core11.eleven_not_seed even (by simpa [Nat.add_comm] using hdiv)
      exact square p hp h2 (by simpa using h11) hd
    exact le_trans (bound_from_binary_primes hs hb)
      (le_trans (Finset.le_sup (f := F) (mem_range.mpr heB)) (le_max_right _ _))

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1.H3 := by
  intro fixed gap
  obtain ⟨A,hA⟩ := combine_bounds fixed gap
  refine ⟨A, ?_⟩
  intro n hn hrepe ha ha4 _ _ _ prior _ he hex _ h3 h5 h7 h31 h43 h61 h127 h241 h13
  let a := padicValNat 2 n
  let e := n.factorization 11
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({11} : Finset ℕ))
  obtain ⟨hzn,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hrepe
  have hzpf := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 11),hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  have iffP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 11) : p ∈ P ↔ p ∣ n := by
    simp [P,Finset.mem_erase,h2,hz,Nat.mem_primeFactors,hp,hn.2.ne']
  have zP : 11 ∉ P := by simp [P]
  have excl : 13 ∉ P := fun h => h13 ((iffP 13 (by norm_num) (by decide) (by decide)).mp h)
  have incl : ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply (iffP _ (by norm_num) (by decide) (by decide)).mpr <;> assumption
  have constraints := exponent_sieve hP E ha4 (incl (by decide : 5 ∈ _)) (incl (by decide : 61 ∈ _)) excl hex he prior
  exact hA a e P constraints ha ha4 hP zP incl excl E

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1
