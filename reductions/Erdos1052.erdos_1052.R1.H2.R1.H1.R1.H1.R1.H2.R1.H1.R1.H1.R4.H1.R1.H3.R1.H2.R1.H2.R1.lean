import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R1

/-!
# At least one large prime divides the binary exponent

In the v₃(n) = 11 branch, the binary exponent a has at most two prime divisors.
Lucas-certified seed factors rule out divisibility by 269, 271, 311, 313, 347, 353, 383
through conflicts in the exact unitary balance. The remaining prime divisors of a up to
400 are among 3, 5, 7, 11 and 13. The earlier sieve bounds their full prime-power
contributions by 13, so a ≥ 262 has at least one prime divisor greater than 400.
The two residual steps distinguish one such divisor from two. Another 531 odd
residue classes are excluded by certified repeated suppliers in the unitary balance.

The proof uses the supplier lemmas of drdedge and the complementary sieve from PR #75520.
The Cunningham Project's November 2026 tables supplied candidate divisors of the
binary seeds. FactorDB supplied some factorizations used in Lucas certificates.
The binary modular-power proof follows the neighboring 409 case in PR #100990.
Every divisibility and primality fact used is checked by Lean.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 ≠ 409 →
    padicValNat 2 n % 802 ≠ 401 →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    (padicValNat 2 n).primeFactors.card ≤ 2 →
    padicValNat 2 n % 8 = 5 →
    (((padicValNat 2 n).primeFactors.filter (fun p => 400 < p)).card = 1) →
    (∀ p ∈ (padicValNat 2 n).primeFactors, p ≤ 400 → p ^ (padicValNat 2 n).factorization p ≤ 13) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 818 ≠ 409 →
    padicValNat 2 n % 802 ≠ 401 →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    (padicValNat 2 n).primeFactors.card ≤ 2 →
    padicValNat 2 n % 8 = 5 →
    (padicValNat 2 n).primeFactors.card = 2 →
    (∀ p ∈ (padicValNat 2 n).primeFactors, 400 < p) →
    padicValNat 2 n ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R1_H2_R1

/-
# Small prime divisors in the ternary exponent eleven case

The Cunningham Project's November 2026 tables suggest prime divisors of the binary seed.
For larger factors, Lucas primality certificates are generated from factorizations of the
numbers minus one. The binary modular power check follows the method of the neighboring
409 case in PR #100990. Every divisibility and primality claim is verified here.
-/

namespace ElevenSmallClasses

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

private theorem binary_power {m : ℕ} (a : ZMod m) (e : ℕ) :
    npowBinRec e a = a ^ e := by
  induction e with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]
private theorem lucasList (p a : ℕ) (fs : List ℕ) (prod : p - 1 = fs.prod)
    (primes : ∀ q ∈ fs, Nat.Prime q)
    (full : npowBinRec (p - 1) (a : ZMod p) = 1)
    (partialPowers : fs.all (fun q => decide (npowBinRec ((p - 1) / q) (a : ZMod p) ≠ 1)) = true) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p) (by simpa only [binary_power] using full)
  intro q hq hd
  rw [prod] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes r hr)).mp hqr
  rw [← binary_power]
  exact of_decide_eq_true ((List.all_eq_true.mp partialPowers) _ hr)

set_option maxRecDepth 4096 in
private theorem prime_1003241 : Nat.Prime 1003241 := by
  apply lucasList 1003241 3 [2, 2, 2, 5, 7, 3583]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 5, 7, 3583] : List ℕ) ⊆ [2, 5, 7, 3583] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1325771 : Nat.Prime 1325771 := by
  apply lucasList 1325771 2 [2, 5, 233, 569]
  · decide
  · intro q hq
    have hsub : ([2, 5, 233, 569] : List ℕ) ⊆ [2, 5, 233, 569] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1505447 : Nat.Prime 1505447 := by
  apply lucasList 1505447 5 [2, 19, 173, 229]
  · decide
  · intro q hq
    have hsub : ([2, 19, 173, 229] : List ℕ) ⊆ [2, 19, 173, 229] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1676281 : Nat.Prime 1676281 := by
  apply lucasList 1676281 7 [2, 2, 2, 3, 5, 61, 229]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 3, 5, 61, 229] : List ℕ) ⊆ [2, 3, 5, 61, 229] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_2038373 : Nat.Prime 2038373 := by
  apply lucasList 2038373 2 [2, 2, 7, 43, 1693]
  · decide
  · intro q hq
    have hsub : ([2, 2, 7, 43, 1693] : List ℕ) ⊆ [2, 7, 43, 1693] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_2934583 : Nat.Prime 2934583 := by
  apply lucasList 2934583 5 [2, 3, 7, 107, 653]
  · decide
  · intro q hq
    have hsub : ([2, 3, 7, 107, 653] : List ℕ) ⊆ [2, 3, 7, 107, 653] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_4220269 : Nat.Prime 4220269 := by
  apply lucasList 4220269 14 [2, 2, 3, 13, 13, 2081]
  · decide
  · intro q hq
    have hsub : ([2, 2, 3, 13, 13, 2081] : List ℕ) ⊆ [2, 3, 13, 2081] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_6667457 : Nat.Prime 6667457 := by
  apply lucasList 6667457 3 [2, 2, 2, 2, 2, 2, 104179]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 2, 2, 2, 104179] : List ℕ) ⊆ [2, 104179] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_16384237 : Nat.Prime 16384237 := by
  apply lucasList 16384237 2 [2, 2, 3, 11, 124123]
  · decide
  · intro q hq
    have hsub : ([2, 2, 3, 11, 124123] : List ℕ) ⊆ [2, 3, 11, 124123] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_22366891 : Nat.Prime 22366891 := by
  apply lucasList 22366891 3 [2, 3, 3, 5, 7, 13, 2731]
  · decide
  · intro q hq
    have hsub : ([2, 3, 3, 5, 7, 13, 2731] : List ℕ) ⊆ [2, 3, 5, 7, 13, 2731] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_24656971 : Nat.Prime 24656971 := by
  apply lucasList 24656971 10 [2, 3, 5, 13, 17, 3719]
  · decide
  · intro q hq
    have hsub : ([2, 3, 5, 13, 17, 3719] : List ℕ) ⊆ [2, 3, 5, 13, 17, 3719] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_32873221 : Nat.Prime 32873221 := by
  apply lucasList 32873221 6 [2, 2, 3, 3, 5, 181, 1009]
  · decide
  · intro q hq
    have hsub : ([2, 2, 3, 3, 5, 181, 1009] : List ℕ) ⊆ [2, 3, 5, 181, 1009] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_38123159 : Nat.Prime 38123159 := by
  apply lucasList 38123159 7 [2, 19, 1003241]
  · decide
  · intro q hq
    have hsub : ([2, 19, 1003241] : List ℕ) ⊆ [2, 19, 1003241] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1003241
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_76246319 : Nat.Prime 76246319 := by
  apply lucasList 76246319 7 [2, 38123159]
  · decide
  · intro q hq
    have hsub : ([2, 38123159] : List ℕ) ⊆ [2, 38123159] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl
    · norm_num
    · exact prime_38123159
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_91870409 : Nat.Prime 91870409 := by
  apply lucasList 91870409 3 [2, 2, 2, 7, 37, 101, 439]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 7, 37, 101, 439] : List ℕ) ⊆ [2, 7, 37, 101, 439] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_98305423 : Nat.Prime 98305423 := by
  apply lucasList 98305423 6 [2, 3, 16384237]
  · decide
  · intro q hq
    have hsub : ([2, 3, 16384237] : List ℕ) ⊆ [2, 3, 16384237] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_16384237
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_308761441 : Nat.Prime 308761441 := by
  apply lucasList 308761441 17 [2, 2, 2, 2, 2, 3, 5, 13, 49481]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 2, 2, 3, 5, 13, 49481] : List ℕ) ⊆ [2, 3, 5, 13, 49481] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_441710011 : Nat.Prime 441710011 := by
  apply lucasList 441710011 2 [2, 3, 3, 3, 3, 5, 7, 7, 31, 359]
  · decide
  · intro q hq
    have hsub : ([2, 3, 3, 3, 3, 5, 7, 7, 31, 359] : List ℕ) ⊆ [2, 3, 5, 7, 31, 359] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_516319099 : Nat.Prime 516319099 := by
  apply lucasList 516319099 2 [2, 3, 977, 88079]
  · decide
  · intro q hq
    have hsub : ([2, 3, 977, 88079] : List ℕ) ⊆ [2, 3, 977, 88079] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1002640523 : Nat.Prime 1002640523 := by
  apply lucasList 1002640523 2 [2, 13, 103, 374399]
  · decide
  · intro q hq
    have hsub : ([2, 13, 103, 374399] : List ℕ) ⊆ [2, 13, 103, 374399] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1393915463 : Nat.Prime 1393915463 := by
  apply lucasList 1393915463 5 [2, 2063, 337837]
  · decide
  · intro q hq
    have hsub : ([2, 2063, 337837] : List ℕ) ⊆ [2, 2063, 337837] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_26245739171 : Nat.Prime 26245739171 := by
  apply lucasList 26245739171 2 [2, 5, 7, 7, 7, 7, 17, 64301]
  · decide
  · intro q hq
    have hsub : ([2, 5, 7, 7, 7, 7, 17, 64301] : List ℕ) ⊆ [2, 5, 7, 17, 64301] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_28046273581 : Nat.Prime 28046273581 := by
  apply lucasList 28046273581 2 [2, 2, 3, 3, 5, 13, 307, 39041]
  · decide
  · intro q hq
    have hsub : ([2, 2, 3, 3, 5, 13, 307, 39041] : List ℕ) ⊆ [2, 3, 5, 13, 307, 39041] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_35374479827 : Nat.Prime 35374479827 := by
  apply lucasList 35374479827 7 [2, 7, 23, 173, 635021]
  · decide
  · intro q hq
    have hsub : ([2, 7, 23, 173, 635021] : List ℕ) ⊆ [2, 7, 23, 173, 635021] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_47635010587 : Nat.Prime 47635010587 := by
  apply lucasList 47635010587 3 [2, 3, 3, 173, 2437, 6277]
  · decide
  · intro q hq
    have hsub : ([2, 3, 3, 173, 2437, 6277] : List ℕ) ⊆ [2, 3, 173, 2437, 6277] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_179299534877 : Nat.Prime 179299534877 := by
  apply lucasList 179299534877 2 [2, 2, 7, 11, 53, 73, 379, 397]
  · decide
  · intro q hq
    have hsub : ([2, 2, 7, 11, 53, 73, 379, 397] : List ℕ) ⊆ [2, 7, 11, 53, 73, 379, 397] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_369054083513 : Nat.Prime 369054083513 := by
  apply lucasList 369054083513 3 [2, 2, 2, 17, 643, 4220269]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 17, 643, 4220269] : List ℕ) ⊆ [2, 17, 643, 4220269] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4220269
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_406072181461 : Nat.Prime 406072181461 := by
  apply lucasList 406072181461 2 [2, 2, 3, 5, 11, 4871, 126311]
  · decide
  · intro q hq
    have hsub : ([2, 2, 3, 5, 11, 4871, 126311] : List ℕ) ⊆ [2, 3, 5, 11, 4871, 126311] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1262887409479 : Nat.Prime 1262887409479 := by
  apply lucasList 1262887409479 6 [2, 3, 151, 1393915463]
  · decide
  · intro q hq
    have hsub : ([2, 3, 151, 1393915463] : List ℕ) ⊆ [2, 3, 151, 1393915463] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1393915463
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_4195047948233 : Nat.Prime 4195047948233 := by
  apply lucasList 4195047948233 3 [2, 2, 2, 523, 1002640523]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 523, 1002640523] : List ℕ) ⊆ [2, 523, 1002640523] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1002640523
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_22165207135937 : Nat.Prime 22165207135937 := by
  apply lucasList 22165207135937 3 [2, 2, 2, 2, 2, 2, 659, 1217, 431833]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 2, 2, 2, 659, 1217, 431833] : List ℕ) ⊆ [2, 659, 1217, 431833] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_24276644805109 : Nat.Prime 24276644805109 := by
  apply lucasList 24276644805109 6 [2, 2, 3, 271, 7621, 979549]
  · decide
  · intro q hq
    have hsub : ([2, 2, 3, 271, 7621, 979549] : List ℕ) ⊆ [2, 3, 271, 7621, 979549] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_810861401403659 : Nat.Prime 810861401403659 := by
  apply lucasList 810861401403659 2 [2, 11, 11, 31, 67, 4441, 363257]
  · decide
  · intro q hq
    have hsub : ([2, 11, 11, 31, 67, 4441, 363257] : List ℕ) ⊆ [2, 11, 31, 67, 4441, 363257] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_17670495028872163 : Nat.Prime 17670495028872163 := by
  apply lucasList 17670495028872163 2 [2, 3, 6667457, 441710011]
  · decide
  · intro q hq
    have hsub : ([2, 3, 6667457, 441710011] : List ℕ) ⊆ [2, 3, 6667457, 441710011] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6667457
    · exact prime_441710011
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_70084436712553223 : Nat.Prime 70084436712553223 := by
  apply lucasList 70084436712553223 5 [2, 173, 3181, 37987, 1676281]
  · decide
  · intro q hq
    have hsub : ([2, 173, 3181, 37987, 1676281] : List ℕ) ⊆ [2, 173, 3181, 37987, 1676281] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1676281
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_42007034230754173811 : Nat.Prime 42007034230754173811 := by
  apply lucasList 42007034230754173811 2 [2, 5, 17, 19, 32027, 406072181461]
  · decide
  · intro q hq
    have hsub : ([2, 5, 17, 19, 32027, 406072181461] : List ℕ) ⊆ [2, 5, 17, 19, 32027, 406072181461] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_406072181461
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_155285743288572277679887 : Nat.Prime 155285743288572277679887 := by
  apply lucasList 155285743288572277679887 7 [2, 3, 7, 37, 37, 83, 173, 1049, 179299534877]
  · decide
  · intro q hq
    have hsub : ([2, 3, 7, 37, 37, 83, 173, 1049, 179299534877] : List ℕ) ⊆ [2, 3, 7, 37, 83, 173, 1049, 179299534877] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_179299534877
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_424255915796187428893811 : Nat.Prime 424255915796187428893811 := by
  apply lucasList 424255915796187428893811 7 [2, 5, 13, 269, 32873221, 369054083513]
  · decide
  · intro q hq
    have hsub : ([2, 5, 13, 269, 32873221, 369054083513] : List ℕ) ⊆ [2, 5, 13, 269, 32873221, 369054083513] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_32873221
    · exact prime_369054083513
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1274316975003805884449279 : Nat.Prime 1274316975003805884449279 := by
  apply lucasList 1274316975003805884449279 7 [2, 26245739171, 24276644805109]
  · decide
  · intro q hq
    have hsub : ([2, 26245739171, 24276644805109] : List ℕ) ⊆ [2, 26245739171, 24276644805109] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · exact prime_26245739171
    · exact prime_24276644805109
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1643464247728189221623609 : Nat.Prime 1643464247728189221623609 := by
  apply lucasList 1643464247728189221623609 3 [2, 2, 2, 17, 173, 22541, 110491, 28046273581]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 17, 173, 22541, 110491, 28046273581] : List ℕ) ⊆ [2, 17, 173, 22541, 110491, 28046273581] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_28046273581
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_5609122817914313723820539 : Nat.Prime 5609122817914313723820539 := by
  apply lucasList 5609122817914313723820539 6 [2, 19, 383, 91870409, 4195047948233]
  · decide
  · intro q hq
    have hsub : ([2, 19, 383, 91870409, 4195047948233] : List ℕ) ⊆ [2, 19, 383, 91870409, 4195047948233] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_91870409
    · exact prime_4195047948233
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_20390349929234344504446761 : Nat.Prime 20390349929234344504446761 := by
  apply lucasList 20390349929234344504446761 15 [2, 2, 2, 5, 11, 19, 83, 1325771, 22165207135937]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 5, 11, 19, 83, 1325771, 22165207135937] : List ℕ) ⊆ [2, 5, 11, 19, 83, 1325771, 22165207135937] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1325771
    · exact prime_22165207135937
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 := by
  apply lucasList 84159375948762099254554456081 83 [2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 257, 421, 673, 859, 90841, 137089]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 257, 421, 673, 859, 90841, 137089] : List ℕ) ⊆ [2, 3, 5, 7, 13, 17, 97, 257, 421, 673, 859, 90841, 137089] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1292321638187455252994177180183 : Nat.Prime 1292321638187455252994177180183 := by
  apply lucasList 1292321638187455252994177180183 5 [2, 631, 1262887409479, 810861401403659]
  · decide
  · intro q hq
    have hsub : ([2, 631, 1262887409479, 810861401403659] : List ℕ) ⊆ [2, 631, 1262887409479, 810861401403659] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1262887409479
    · exact prime_810861401403659
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1561512307516024940642967698779 : Nat.Prime 1561512307516024940642967698779 := by
  apply lucasList 1561512307516024940642967698779 2 [2, 3, 13, 13, 216493, 2934583, 24656971, 98305423]
  · decide
  · intro q hq
    have hsub : ([2, 3, 13, 13, 216493, 2934583, 24656971, 98305423] : List ℕ) ⊆ [2, 3, 13, 216493, 2934583, 24656971, 98305423] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2934583
    · exact prime_24656971
    · exact prime_98305423
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_27862517585222514399929848174373 : Nat.Prime 27862517585222514399929848174373 := by
  apply lucasList 27862517585222514399929848174373 2 [2, 2, 7, 19, 73, 563, 1274316975003805884449279]
  · decide
  · intro q hq
    have hsub : ([2, 2, 7, 19, 73, 563, 1274316975003805884449279] : List ℕ) ⊆ [2, 7, 19, 73, 563, 1274316975003805884449279] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1274316975003805884449279
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_167553393621084508180871720014384259 : Nat.Prime 167553393621084508180871720014384259 := by
  apply lucasList 167553393621084508180871720014384259 2 [2, 13, 4127, 1561512307516024940642967698779]
  · decide
  · intro q hq
    have hsub : ([2, 13, 4127, 1561512307516024940642967698779] : List ℕ) ⊆ [2, 13, 4127, 1561512307516024940642967698779] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1561512307516024940642967698779
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_3803909572078746837295094051706948091 : Nat.Prime 3803909572078746837295094051706948091 := by
  apply lucasList 3803909572078746837295094051706948091 10 [2, 3, 5, 23, 31, 31, 353, 797, 20390349929234344504446761]
  · decide
  · intro q hq
    have hsub : ([2, 3, 5, 23, 31, 31, 353, 797, 20390349929234344504446761] : List ℕ) ⊆ [2, 3, 5, 23, 31, 353, 797, 20390349929234344504446761] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_20390349929234344504446761
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_1453023029482044854944519555964740294049 : Nat.Prime 1453023029482044854944519555964740294049 := by
  apply lucasList 1453023029482044854944519555964740294049 3 [2, 2, 2, 2, 2, 271, 167553393621084508180871720014384259]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 2, 2, 271, 167553393621084508180871720014384259] : List ℕ) ⊆ [2, 271, 167553393621084508180871720014384259] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_167553393621084508180871720014384259
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_54733412703264370909432846151205240471277069 : Nat.Prime 54733412703264370909432846151205240471277069 := by
  apply lucasList 54733412703264370909432846151205240471277069 6 [2, 2, 3, 19, 113, 76246319, 27862517585222514399929848174373]
  · decide
  · intro q hq
    have hsub : ([2, 2, 3, 19, 113, 76246319, 27862517585222514399929848174373] : List ℕ) ⊆ [2, 3, 19, 113, 76246319, 27862517585222514399929848174373] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_76246319
    · exact prime_27862517585222514399929848174373
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_2521466861066124066063469119228606939494800458020787113 : Nat.Prime 2521466861066124066063469119228606939494800458020787113 := by
  apply lucasList 2521466861066124066063469119228606939494800458020787113 3 [2, 2, 2, 5791, 994391, 54733412703264370909432846151205240471277069]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 5791, 994391, 54733412703264370909432846151205240471277069] : List ℕ) ⊆ [2, 5791, 994391, 54733412703264370909432846151205240471277069] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_54733412703264370909432846151205240471277069
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_866140553743041477859225887851118773868045256339779536563782349481 : Nat.Prime 866140553743041477859225887851118773868045256339779536563782349481 := by
  apply lucasList 866140553743041477859225887851118773868045256339779536563782349481 3 [2, 2, 2, 5, 11, 383, 2038373, 2521466861066124066063469119228606939494800458020787113]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 5, 11, 383, 2038373, 2521466861066124066063469119228606939494800458020787113] : List ℕ) ⊆ [2, 5, 11, 383, 2038373, 2521466861066124066063469119228606939494800458020787113] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2038373
    · exact prime_2521466861066124066063469119228606939494800458020787113
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 : Nat.Prime 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 := by
  apply lucasList 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 7 [2, 2, 2, 3, 311, 39439, 148873, 516319099, 17670495028872163, 42007034230754173811, 1292321638187455252994177180183]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 3, 311, 39439, 148873, 516319099, 17670495028872163, 42007034230754173811, 1292321638187455252994177180183] : List ℕ) ⊆ [2, 3, 311, 39439, 148873, 516319099, 17670495028872163, 42007034230754173811, 1292321638187455252994177180183] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_516319099
    · exact prime_17670495028872163
    · exact prime_42007034230754173811
    · exact prime_1292321638187455252994177180183
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 := by
  apply lucasList 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 7 [2, 3, 5, 7, 13, 13, 17, 53, 79, 157, 241, 313, 1249, 1613, 2731, 3121, 8191, 21841, 121369, 858001, 22366891, 308761441, 84159375948762099254554456081]
  · decide
  · intro q hq
    have hsub : ([2, 3, 5, 7, 13, 13, 17, 53, 79, 157, 241, 313, 1249, 1613, 2731, 3121, 8191, 21841, 121369, 858001, 22366891, 308761441, 84159375948762099254554456081] : List ℕ) ⊆ [2, 3, 5, 7, 13, 17, 53, 79, 157, 241, 313, 1249, 1613, 2731, 3121, 8191, 21841, 121369, 858001, 22366891, 308761441, 84159375948762099254554456081] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22366891
    · exact prime_308761441
    · exact prime_84159375948762099254554456081
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 : Nat.Prime 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 := by
  apply lucasList 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 5 [2, 347, 4153, 730753, 1505447, 35374479827, 47635010587, 70084436712553223, 155285743288572277679887, 1643464247728189221623609]
  · decide
  · intro q hq
    have hsub : ([2, 347, 4153, 730753, 1505447, 35374479827, 47635010587, 70084436712553223, 155285743288572277679887, 1643464247728189221623609] : List ℕ) ⊆ [2, 347, 4153, 730753, 1505447, 35374479827, 47635010587, 70084436712553223, 155285743288572277679887, 1643464247728189221623609] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1505447
    · exact prime_35374479827
    · exact prime_47635010587
    · exact prime_70084436712553223
    · exact prime_155285743288572277679887
    · exact prime_1643464247728189221623609
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem excluded {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({269, 271, 311, 313, 347, 353, 383} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, _, _, square, ternary, _⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have p67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
  have p661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
  intro d hd ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hb : 424255915796187428893811 ∣ 2 ^ a + 1 := by
      have ha' := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 269) ha
      simp only [add_comm 1] at ha'
      have hfactor : 424255915796187428893811 ∣ (2 ^ 200) ^ 1 * 2 ^ 69 + 1 := by decide
      rw [← pow_mul, ← pow_add] at hfactor
      exact hfactor.trans ha'
    have hp : 424255915796187428893811 ∈ P := binary _ prime_424255915796187428893811 (by decide) (outside (by decide)) hb
    exact (by decide : 424255915796187428893811 ≠ 67)
      (unique 17 (by norm_num) (by decide) (outside (by decide)) _ hp 67 p67 (by decide) (by decide))
  · have hb : 1453023029482044854944519555964740294049 ∣ 2 ^ a + 1 := by
      have ha' := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 271) ha
      simp only [add_comm 1] at ha'
      have hfactor : 1453023029482044854944519555964740294049 ∣ (2 ^ 200) ^ 1 * 2 ^ 71 + 1 := by decide
      rw [← pow_mul, ← pow_add] at hfactor
      exact hfactor.trans ha'
    have hp : 1453023029482044854944519555964740294049 ∈ P := binary _ prime_1453023029482044854944519555964740294049 (by decide) (outside (by decide)) hb
    exact square 5 (by norm_num) (by decide) (outside (by decide)) _ hp (by decide)
  · have hb : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∣ 2 ^ a + 1 := by
      have ha' := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 311) ha
      simp only [add_comm 1] at ha'
      have hfactor : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∣ (2 ^ 200) ^ 1 * 2 ^ 111 + 1 := by decide
      rw [← pow_mul, ← pow_add] at hfactor
      exact hfactor.trans ha'
    have hp : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∈ P := binary _ prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by decide) (outside (by decide)) hb
    exact square 5 (by norm_num) (by decide) (outside (by decide)) _ hp (by decide)
  · have hb : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 ∣ 2 ^ a + 1 := by
      have ha' := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 313) ha
      simp only [add_comm 1] at ha'
      have hfactor : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 ∣ (2 ^ 200) ^ 1 * 2 ^ 113 + 1 := by decide
      rw [← pow_mul, ← pow_add] at hfactor
      exact hfactor.trans ha'
    have hp : 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 ∈ P := binary _ prime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by decide) (outside (by decide)) hb
    have hr : 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 ∈ P :=
      child _ prime_21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 (by decide) (outside (by decide)) _ hp (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) _ hr (by decide)
  · have hb : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 ∣ 2 ^ a + 1 := by
      have ha' := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 347) ha
      simp only [add_comm 1] at ha'
      have hfactor : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 ∣ (2 ^ 200) ^ 1 * 2 ^ 147 + 1 := by decide
      rw [← pow_mul, ← pow_add] at hfactor
      exact hfactor.trans ha'
    have hp : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 ∈ P := binary _ prime_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 (by decide) (outside (by decide)) hb
    exact (by decide : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 ≠ 661)
      (unique 331 (by norm_num) (by decide) (outside (by decide)) _ hp 661 p661 (by decide) (by decide))
  · have hb : 3803909572078746837295094051706948091 ∣ 2 ^ a + 1 := by
      have ha' := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 353) ha
      simp only [add_comm 1] at ha'
      have hfactor : 3803909572078746837295094051706948091 ∣ (2 ^ 200) ^ 1 * 2 ^ 153 + 1 := by decide
      rw [← pow_mul, ← pow_add] at hfactor
      exact hfactor.trans ha'
    have hp : 3803909572078746837295094051706948091 ∈ P := binary _ prime_3803909572078746837295094051706948091 (by decide) (outside (by decide)) hb
    exact (by decide : 3803909572078746837295094051706948091 ≠ 67)
      (unique 17 (by norm_num) (by decide) (outside (by decide)) _ hp 67 p67 (by decide) (by decide))
  · have hb : 866140553743041477859225887851118773868045256339779536563782349481 ∣ 2 ^ a + 1 := by
      have ha' := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 383) ha
      simp only [add_comm 1] at ha'
      have hfactor : 866140553743041477859225887851118773868045256339779536563782349481 ∣ (2 ^ 200) ^ 1 * 2 ^ 183 + 1 := by decide
      rw [← pow_mul, ← pow_add] at hfactor
      exact hfactor.trans ha'
    have hp : 866140553743041477859225887851118773868045256339779536563782349481 ∈ P := binary _ prime_866140553743041477859225887851118773868045256339779536563782349481 (by decide) (outside (by decide)) hb
    have h79 : 79 ∈ P := child 79 (by norm_num) (by decide) (outside (by decide)) _ hp (by decide)
    have hr : 5609122817914313723820539 ∈ P := by
      have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 383) ha
      simp only [add_comm 1] at hd
      exact binary _ prime_5609122817914313723820539 (by decide) (outside (by decide))
        ((by decide : 5609122817914313723820539 ∣ 2 ^ 383 + 1).trans hd)
    exact (by decide : 5609122817914313723820539 ≠ 79)
      (unique 5 (by norm_num) (by decide) (outside (by decide)) _ hr 79 h79 (by decide) (by decide))

end ElevenSmallClasses


/- Residue exclusions from coincident or repeated ordinary-prime suppliers. -/

namespace ElevenSieveExtension

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk0 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({6005, 6033, 6053, 6067, 6079, 6085, 6113, 6151, 6155, 6163, 6173, 6189, 6197, 6199, 6269, 6287, 6295, 6317, 6331, 6337} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6005) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6005 = (2 ^ 200) ^ 30 * 2 ^ 5 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 5 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp12011 : 12011 ∈ P := binary 12011 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 12011 (by norm_num))
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 12011 hp12011 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6033) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6033 = (2 ^ 200) ^ 30 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 33 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp736027 : 736027 ∈ P := binary 736027 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 736027 (by norm_num))
    have hp184007 : 184007 ∈ P := child 184007 (by norm_num) (by decide) (outside (by decide)) 736027 hp736027 (by decide)
    exact (by decide : 67 ≠ 184007) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 184007 hp184007 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6053) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6053 = (2 ^ 200) ^ 30 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3631801 : 3631801 ∈ P := binary 3631801 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3631801 (by norm_num))
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 3631801 hp3631801 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6067) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6067 = (2 ^ 200) ^ 30 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 67 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1783699 : 1783699 ∈ P := binary 1783699 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1783699 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 1783699 hp1783699 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6079) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6079 = (2 ^ 200) ^ 30 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 79 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp145897 : 145897 ∈ P := binary 145897 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 145897 (by norm_num))
    have hp72949 : 72949 ∈ P := child 72949 (by norm_num) (by decide) (outside (by decide)) 145897 hp145897 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 72949 hp72949 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6085) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6085 = (2 ^ 200) ^ 30 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 85 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp292081 : 292081 ∈ P := binary 292081 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 292081 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 292081) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 292081 hp292081 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6113) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6113 = (2 ^ 200) ^ 30 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 113 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp12227 : 12227 ∈ P := binary 12227 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 12227 (by norm_num))
    have hp1019 : 1019 ∈ P := child 1019 (by norm_num) (by decide) (outside (by decide)) 12227 hp12227 (by decide)
    exact (by decide : 67 ≠ 1019) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 1019 hp1019 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6151) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6151 = (2 ^ 200) ^ 30 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 151 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3432259 : 3432259 ∈ P := binary 3432259 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3432259 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 3432259 hp3432259 (by decide)
    have hp307 : 307 ∈ P := child 307 (by norm_num) (by decide) (outside (by decide)) 3432259 hp3432259 (by decide)
    exact (by decide : 13 ≠ 307) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 307 hp307 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6155) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6155 = (2 ^ 200) ^ 30 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 155 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp640121 : 640121 ∈ P := binary 640121 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 640121 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 640121) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 640121 hp640121 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6163) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6163 = (2 ^ 200) ^ 30 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 163 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp36979 : 36979 ∈ P := binary 36979 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 36979 (by norm_num))
    exact square 43 (by norm_num) (by decide) (outside (by decide)) 36979 hp36979 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6173) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6173 = (2 ^ 200) ^ 30 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 173 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp12347 : 12347 ∈ P := binary 12347 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 12347 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 12347 hp12347 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6189) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6189 = (2 ^ 200) ^ 30 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 189 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp12379 : 12379 ∈ P := binary 12379 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 12379 (by norm_num))
    have hp619 : 619 ∈ P := child 619 (by norm_num) (by decide) (outside (by decide)) 12379 hp12379 (by decide)
    exact (by decide : 619 ≠ 12379) (unique 5 (by norm_num) (by decide) (outside (by decide)) 619 hp619 12379 hp12379 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6197) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6197 = (2 ^ 200) ^ 30 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 197 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp644489 : 644489 ∈ P := binary 644489 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 644489 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 644489) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 644489 hp644489 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6199) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6199 = (2 ^ 200) ^ 30 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 30 * 2 ^ 199 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp892657 : 892657 ∈ P := binary 892657 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 892657 (by norm_num))
    exact square 13 (by norm_num) (by decide) (outside (by decide)) 892657 hp892657 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6269) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6269 = (2 ^ 200) ^ 31 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 69 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp12539 : 12539 ∈ P := binary 12539 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 12539 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 12539 hp12539 (by decide)
    exact (by decide : 19 ≠ 12539) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 12539 hp12539 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6287) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6287 = (2 ^ 200) ^ 31 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 87 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp502961 : 502961 ∈ P := binary 502961 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 502961 (by norm_num))
    exact (by decide : 67 ≠ 502961) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 502961 hp502961 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6295) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6295 = (2 ^ 200) ^ 31 * 2 ^ 95 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 95 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4368731 : 4368731 ∈ P := binary 4368731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4368731 (by norm_num))
    have hp2411 : 2411 ∈ P := child 2411 (by norm_num) (by decide) (outside (by decide)) 4368731 hp4368731 (by decide)
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 2411 hp2411 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6317) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6317 = (2 ^ 200) ^ 31 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 117 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1478179 : 1478179 ∈ P := binary 1478179 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1478179 (by norm_num))
    have hp6719 : 6719 ∈ P := child 6719 (by norm_num) (by decide) (outside (by decide)) 1478179 hp1478179 (by decide)
    exact (by decide : 6719 ≠ 1478179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 6719 hp6719 1478179 hp1478179 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6331) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6331 = (2 ^ 200) ^ 31 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 131 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp37987 : 37987 ∈ P := binary 37987 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 37987 (by norm_num))
    have hp9497 : 9497 ∈ P := child 9497 (by norm_num) (by decide) (outside (by decide)) 37987 hp37987 (by decide)
    have hp1583 : 1583 ∈ P := child 1583 (by norm_num) (by decide) (outside (by decide)) 9497 hp9497 (by decide)
    have hp5925817 : 5925817 ∈ P := binary 5925817 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5925817 (by norm_num))
    have hp773 : 773 ∈ P := child 773 (by norm_num) (by decide) (outside (by decide)) 5925817 hp5925817 (by decide)
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 773 hp773 (by decide)
    exact (by decide : 43 ≠ 1583) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 1583 hp1583 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6337) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6337 = (2 ^ 200) ^ 31 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 137 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp215459 : 215459 ∈ P := binary 215459 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 215459 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 215459 hp215459 (by decide)
    exact (by decide : 19 ≠ 215459) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 215459 hp215459 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk1 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({6343, 6361, 6379, 6381, 6397, 6449, 6451, 6455, 6485, 6521, 6537, 6569, 6589, 6621, 6653, 6661, 6691, 6709, 6737, 6753} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6343) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6343 = (2 ^ 200) ^ 31 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 143 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp761161 : 761161 ∈ P := binary 761161 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 761161 (by norm_num))
    have hp16547 : 16547 ∈ P := child 16547 (by norm_num) (by decide) (outside (by decide)) 761161 hp761161 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 16547) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 16547 hp16547 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6361) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6361 = (2 ^ 200) ^ 31 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 161 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp7442371 : 7442371 ∈ P := binary 7442371 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 7442371 (by norm_num))
    have hp2029 : 2029 ∈ P := child 2029 (by norm_num) (by decide) (outside (by decide)) 7442371 hp7442371 (by decide)
    exact (by decide : 2029 ≠ 7442371) (unique 7 (by norm_num) (by decide) (outside (by decide)) 2029 hp2029 7442371 hp7442371 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6379) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6379 = (2 ^ 200) ^ 31 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 179 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp10295707 : 10295707 ∈ P := binary 10295707 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 10295707 (by norm_num))
    have hp2573927 : 2573927 ∈ P := child 2573927 (by norm_num) (by decide) (outside (by decide)) 10295707 hp10295707 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 2573927) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 2573927 hp2573927 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6381) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6381 = (2 ^ 200) ^ 31 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 181 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp19 : 19 ∈ P := binary 19 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19 (by norm_num))
    have hp114859 : 114859 ∈ P := binary 114859 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 114859 (by norm_num))
    exact (by decide : 19 ≠ 114859) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 114859 hp114859 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6397) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6397 = (2 ^ 200) ^ 31 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 31 * 2 ^ 197 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp614113 : 614113 ∈ P := binary 614113 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 614113 (by norm_num))
    have hp199 : 199 ∈ P := child 199 (by norm_num) (by decide) (outside (by decide)) 614113 hp614113 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 199 hp199 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6449) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6449 = (2 ^ 200) ^ 32 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 32 * 2 ^ 49 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp12899 : 12899 ∈ P := binary 12899 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 12899 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 12899 hp12899 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6451) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6451 = (2 ^ 200) ^ 32 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 32 * 2 ^ 51 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp8966891 : 8966891 ∈ P := binary 8966891 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 8966891 (by norm_num))
    have hp67931 : 67931 ∈ P := child 67931 (by norm_num) (by decide) (outside (by decide)) 8966891 hp8966891 (by decide)
    exact (by decide : 67 ≠ 67931) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 67931 hp67931 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6455) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6455 = (2 ^ 200) ^ 32 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 32 * 2 ^ 55 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp28403 : 28403 ∈ P := binary 28403 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 28403 (by norm_num))
    have hp263 : 263 ∈ P := child 263 (by norm_num) (by decide) (outside (by decide)) 28403 hp28403 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 263 hp263 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6485) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6485 = (2 ^ 200) ^ 32 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 32 * 2 ^ 85 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5343641 : 5343641 ∈ P := binary 5343641 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5343641 (by norm_num))
    have hp307 : 307 ∈ P := child 307 (by norm_num) (by decide) (outside (by decide)) 5343641 hp5343641 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 307 hp307 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6521) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6521 = (2 ^ 200) ^ 32 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 32 * 2 ^ 121 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp13043 : 13043 ∈ P := binary 13043 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 13043 (by norm_num))
    have hp1087 : 1087 ∈ P := child 1087 (by norm_num) (by decide) (outside (by decide)) 13043 hp13043 (by decide)
    exact (by decide : 67 ≠ 1087) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 1087 hp1087 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6537) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6537 = (2 ^ 200) ^ 32 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 32 * 2 ^ 137 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp104593 : 104593 ∈ P := binary 104593 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 104593 (by norm_num))
    have hp241 : 241 ∈ P := child 241 (by norm_num) (by decide) (outside (by decide)) 104593 hp104593 (by decide)
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 241 hp241 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6569) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6569 = (2 ^ 200) ^ 32 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 32 * 2 ^ 169 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp52553 : 52553 ∈ P := binary 52553 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 52553 (by norm_num))
    have hp461 : 461 ∈ P := child 461 (by norm_num) (by decide) (outside (by decide)) 52553 hp52553 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 461) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 461 hp461 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6589) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6589 = (2 ^ 200) ^ 32 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 32 * 2 ^ 189 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp382163 : 382163 ∈ P := binary 382163 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 382163 (by norm_num))
    have hp31847 : 31847 ∈ P := child 31847 (by norm_num) (by decide) (outside (by decide)) 382163 hp382163 (by decide)
    have hp1327 : 1327 ∈ P := child 1327 (by norm_num) (by decide) (outside (by decide)) 31847 hp31847 (by decide)
    exact (by decide : 331 ≠ 1327) (unique 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 1327 hp1327 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6621) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6621 = (2 ^ 200) ^ 33 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 21 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp119179 : 119179 ∈ P := binary 119179 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 119179 (by norm_num))
    have hp59 : 59 ∈ P := child 59 (by norm_num) (by decide) (outside (by decide)) 119179 hp119179 (by decide)
    exact (by decide : 59 ≠ 119179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 hp59 119179 hp119179 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6653) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6653 = (2 ^ 200) ^ 33 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp971339 : 971339 ∈ P := binary 971339 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 971339 (by norm_num))
    have hp159673 : 159673 ∈ P := binary 159673 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 159673 (by norm_num))
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 159673 hp159673 (by decide)
    exact (by decide : 29 ≠ 971339) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 971339 hp971339 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6661) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6661 = (2 ^ 200) ^ 33 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 61 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp319729 : 319729 ∈ P := binary 319729 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 319729 (by norm_num))
    have hp31973 : 31973 ∈ P := child 31973 (by norm_num) (by decide) (outside (by decide)) 319729 hp319729 (by decide)
    exact square 73 (by norm_num) (by decide) (outside (by decide)) 31973 hp31973 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6691) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6691 = (2 ^ 200) ^ 33 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 91 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp107057 : 107057 ∈ P := binary 107057 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 107057 (by norm_num))
    have hp200731 : 200731 ∈ P := binary 200731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 200731 (by norm_num))
    exact (by decide : 107057 ≠ 200731) (unique 7 (by norm_num) (by decide) (outside (by decide)) 107057 hp107057 200731 hp200731 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6709) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6709 = (2 ^ 200) ^ 33 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 109 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp161017 : 161017 ∈ P := binary 161017 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 161017 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 161017 hp161017 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6737) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6737 = (2 ^ 200) ^ 33 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 137 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp121267 : 121267 ∈ P := binary 121267 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 121267 (by norm_num))
    have hp53897 : 53897 ∈ P := binary 53897 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 53897 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 53897 hp53897 (by decide)
    exact (by decide : 13 ≠ 121267) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 121267 hp121267 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6753) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6753 = (2 ^ 200) ^ 33 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 153 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1188529 : 1188529 ∈ P := binary 1188529 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1188529 (by norm_num))
    have hp36017 : 36017 ∈ P := binary 36017 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 36017 (by norm_num))
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 36017 hp36017 (by decide)
    exact (by decide : 29 ≠ 1188529) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 1188529 hp1188529 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk2 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({6761, 6773, 6793, 6801, 6803, 6809, 6823, 6843, 6849, 6863, 6865, 6871, 6905, 6911, 6947, 6949, 6961, 7001, 7045, 7053} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6761) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6761 = (2 ^ 200) ^ 33 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 161 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp13523 : 13523 ∈ P := binary 13523 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 13523 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 13523 hp13523 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6773) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6773 = (2 ^ 200) ^ 33 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 173 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp501203 : 501203 ∈ P := binary 501203 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 501203 (by norm_num))
    have hp2438281 : 2438281 ∈ P := binary 2438281 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2438281 (by norm_num))
    exact (by decide : 501203 ≠ 2438281) (unique 11 (by norm_num) (by decide) (outside (by decide)) 501203 hp501203 2438281 hp2438281 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6793) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6793 = (2 ^ 200) ^ 33 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 33 * 2 ^ 193 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp67931 : 67931 ∈ P := binary 67931 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 67931 (by norm_num))
    exact (by decide : 67 ≠ 67931) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 67931 hp67931 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6801) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6801 = (2 ^ 200) ^ 34 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 1 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp54409 : 54409 ∈ P := binary 54409 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 54409 (by norm_num))
    have hp5441 : 5441 ∈ P := child 5441 (by norm_num) (by decide) (outside (by decide)) 54409 hp54409 (by decide)
    have hp907 : 907 ∈ P := child 907 (by norm_num) (by decide) (outside (by decide)) 5441 hp5441 (by decide)
    have hp227 : 227 ∈ P := child 227 (by norm_num) (by decide) (outside (by decide)) 907 hp907 (by decide)
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 227 hp227 (by decide)
    exact (by decide : 19 ≠ 54409) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 54409 hp54409 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6803) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6803 = (2 ^ 200) ^ 34 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 3 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp40819 : 40819 ∈ P := binary 40819 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 40819 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 40819 hp40819 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6809) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6809 = (2 ^ 200) ^ 34 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 9 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp13619 : 13619 ∈ P := binary 13619 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 13619 (by norm_num))
    have hp683 : 683 ∈ P := binary 683 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 683 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 683 hp683 (by decide)
    exact (by decide : 19 ≠ 13619) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 13619 hp13619 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6823) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6823 = (2 ^ 200) ^ 34 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 23 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp150107 : 150107 ∈ P := binary 150107 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 150107 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 150107) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 150107 hp150107 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6843) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6843 = (2 ^ 200) ^ 34 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 43 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp862219 : 862219 ∈ P := binary 862219 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 862219 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 862219 hp862219 (by decide)
    exact (by decide : 19 ≠ 862219) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 862219 hp862219 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6849) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6849 = (2 ^ 200) ^ 34 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 49 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp19 : 19 ∈ P := binary 19 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19 (by norm_num))
    have hp10355689 : 10355689 ∈ P := binary 10355689 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 10355689 (by norm_num))
    exact (by decide : 19 ≠ 10355689) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 10355689 hp10355689 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6863) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6863 = (2 ^ 200) ^ 34 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 63 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1043177 : 1043177 ∈ P := binary 1043177 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1043177 (by norm_num))
    exact square 37 (by norm_num) (by decide) (outside (by decide)) 1043177 hp1043177 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6865) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6865 = (2 ^ 200) ^ 34 * 2 ^ 65 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 65 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp1112131 : 1112131 ∈ P := binary 1112131 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1112131 (by norm_num))
    have hp39719 : 39719 ∈ P := child 39719 (by norm_num) (by decide) (outside (by decide)) 1112131 hp1112131 (by decide)
    exact (by decide : 661 ≠ 39719) (unique 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 39719 hp39719 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6871) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6871 = (2 ^ 200) ^ 34 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 71 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp109937 : 109937 ∈ P := binary 109937 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 109937 (by norm_num))
    have hp251 : 251 ∈ P := child 251 (by norm_num) (by decide) (outside (by decide)) 109937 hp109937 (by decide)
    have hp1484137 : 1484137 ∈ P := binary 1484137 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1484137 (by norm_num))
    have hp742069 : 742069 ∈ P := child 742069 (by norm_num) (by decide) (outside (by decide)) 1484137 hp1484137 (by decide)
    exact (by decide : 251 ≠ 742069) (unique 7 (by norm_num) (by decide) (outside (by decide)) 251 hp251 742069 hp742069 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6905) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6905 = (2 ^ 200) ^ 34 * 2 ^ 105 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 105 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp11821361 : 11821361 ∈ P := binary 11821361 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11821361 (by norm_num))
    have hp149 : 149 ∈ P := child 149 (by norm_num) (by decide) (outside (by decide)) 11821361 hp11821361 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 149 hp149 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6911) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6911 = (2 ^ 200) ^ 34 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 111 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp6634561 : 6634561 ∈ P := binary 6634561 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 6634561 (by norm_num))
    have hp10399 : 10399 ∈ P := child 10399 (by norm_num) (by decide) (outside (by decide)) 6634561 hp6634561 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 10399 hp10399 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6947) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6947 = (2 ^ 200) ^ 34 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 147 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp97259 : 97259 ∈ P := binary 97259 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 97259 (by norm_num))
    have hp1621 : 1621 ∈ P := child 1621 (by norm_num) (by decide) (outside (by decide)) 97259 hp97259 (by decide)
    have hp811 : 811 ∈ P := child 811 (by norm_num) (by decide) (outside (by decide)) 1621 hp1621 (by decide)
    exact (by decide : 83 ≠ 811) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 811 hp811 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6949) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6949 = (2 ^ 200) ^ 34 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 149 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp1278617 : 1278617 ∈ P := binary 1278617 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1278617 (by norm_num))
    have hp19373 : 19373 ∈ P := child 19373 (by norm_num) (by decide) (outside (by decide)) 1278617 hp1278617 (by decide)
    have hp3229 : 3229 ∈ P := child 3229 (by norm_num) (by decide) (outside (by decide)) 19373 hp19373 (by decide)
    exact (by decide : 67 ≠ 3229) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 3229 hp3229 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 6961) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 6961 = (2 ^ 200) ^ 34 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 34 * 2 ^ 161 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp125299 : 125299 ∈ P := binary 125299 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 125299 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 125299 hp125299 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7001) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7001 = (2 ^ 200) ^ 35 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 1 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp126019 : 126019 ∈ P := binary 126019 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 126019 (by norm_num))
    have hp294043 : 294043 ∈ P := binary 294043 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 294043 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 294043 hp294043 (by decide)
    exact (by decide : 19 ≠ 126019) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 126019 hp126019 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7045) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7045 = (2 ^ 200) ^ 35 * 2 ^ 45 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 45 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2819 : 2819 ∈ P := binary 2819 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2819 (by norm_num))
    have hp70451 : 70451 ∈ P := binary 70451 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 70451 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 70451 hp70451 (by decide)
    exact (by decide : 19 ≠ 2819) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 2819 hp2819 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7053) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7053 = (2 ^ 200) ^ 35 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp14107 : 14107 ∈ P := binary 14107 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 14107 (by norm_num))
    have hp3527 : 3527 ∈ P := child 3527 (by norm_num) (by decide) (outside (by decide)) 14107 hp14107 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 3527 hp3527 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk3 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({7079, 7111, 7113, 7131, 7145, 7151, 7159, 7165, 7167, 7183, 7193, 7207, 7211, 7217, 7219, 7229, 7253, 7283, 7297, 7299} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7079) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7079 = (2 ^ 200) ^ 35 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 79 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3270499 : 3270499 ∈ P := binary 3270499 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3270499 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 3270499 hp3270499 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7111) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7111 = (2 ^ 200) ^ 35 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 111 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp42667 : 42667 ∈ P := binary 42667 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 42667 (by norm_num))
    have hp10667 : 10667 ∈ P := child 10667 (by norm_num) (by decide) (outside (by decide)) 42667 hp42667 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 10667) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 10667 hp10667 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7113) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7113 = (2 ^ 200) ^ 35 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 113 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp113809 : 113809 ∈ P := binary 113809 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 113809 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 113809 hp113809 (by decide)
    exact (by decide : 19 ≠ 113809) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 113809 hp113809 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7131) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7131 = (2 ^ 200) ^ 35 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 131 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp137867 : 137867 ∈ P := binary 137867 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 137867 (by norm_num))
    have hp11489 : 11489 ∈ P := child 11489 (by norm_num) (by decide) (outside (by decide)) 137867 hp137867 (by decide)
    have hp42787 : 42787 ∈ P := binary 42787 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 42787 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 42787 hp42787 (by decide)
    exact (by decide : 19 ≠ 11489) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 11489 hp11489 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7145) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7145 = (2 ^ 200) ^ 35 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 145 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp7559411 : 7559411 ∈ P := binary 7559411 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 7559411 (by norm_num))
    have hp2903 : 2903 ∈ P := child 2903 (by norm_num) (by decide) (outside (by decide)) 7559411 hp7559411 (by decide)
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 2903 hp2903 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7151) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7151 = (2 ^ 200) ^ 35 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 151 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3260857 : 3260857 ∈ P := binary 3260857 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3260857 (by norm_num))
    have hp1630429 : 1630429 ∈ P := child 1630429 (by norm_num) (by decide) (outside (by decide)) 3260857 hp3260857 (by decide)
    have hp3469 : 3469 ∈ P := child 3469 (by norm_num) (by decide) (outside (by decide)) 1630429 hp1630429 (by decide)
    exact (by decide : 3469 ≠ 1630429) (unique 5 (by norm_num) (by decide) (outside (by decide)) 3469 hp3469 1630429 hp1630429 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7159) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7159 = (2 ^ 200) ^ 35 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 159 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp859081 : 859081 ∈ P := binary 859081 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 859081 (by norm_num))
    have hp61363 : 61363 ∈ P := child 61363 (by norm_num) (by decide) (outside (by decide)) 859081 hp859081 (by decide)
    exact square 23 (by norm_num) (by decide) (outside (by decide)) 61363 hp61363 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7165) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7165 = (2 ^ 200) ^ 35 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 165 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1031761 : 1031761 ∈ P := binary 1031761 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1031761 (by norm_num))
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 1031761 hp1031761 (by decide)
    have hp17789 : 17789 ∈ P := child 17789 (by norm_num) (by decide) (outside (by decide)) 1031761 hp1031761 (by decide)
    exact (by decide : 29 ≠ 17789) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 17789 hp17789 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7167) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7167 = (2 ^ 200) ^ 35 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 167 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43003 : 43003 ∈ P := binary 43003 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43003 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 43003 hp43003 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7183) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7183 = (2 ^ 200) ^ 35 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp683 : 683 ∈ P := binary 683 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 683 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 683 hp683 (by decide)
    have hp1307 : 1307 ∈ P := binary 1307 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1307 (by norm_num))
    have hp109 : 109 ∈ P := child 109 (by norm_num) (by decide) (outside (by decide)) 1307 hp1307 (by decide)
    exact (by decide : 19 ≠ 109) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 109 hp109 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7193) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7193 = (2 ^ 200) ^ 35 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 35 * 2 ^ 193 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp14387 : 14387 ∈ P := binary 14387 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 14387 (by norm_num))
    have hp109 : 109 ∈ P := child 109 (by norm_num) (by decide) (outside (by decide)) 14387 hp14387 (by decide)
    exact (by decide : 109 ≠ 14387) (unique 11 (by norm_num) (by decide) (outside (by decide)) 109 hp109 14387 hp14387 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7207) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7207 = (2 ^ 200) ^ 36 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 7 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp562147 : 562147 ∈ P := binary 562147 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 562147 (by norm_num))
    have hp449 : 449 ∈ P := child 449 (by norm_num) (by decide) (outside (by decide)) 562147 hp562147 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 449 hp449 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7211) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7211 = (2 ^ 200) ^ 36 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 11 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3908363 : 3908363 ∈ P := binary 3908363 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3908363 (by norm_num))
    have hp325697 : 325697 ∈ P := child 325697 (by norm_num) (by decide) (outside (by decide)) 3908363 hp3908363 (by decide)
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 325697 hp325697 (by decide)
    have hp2857 : 2857 ∈ P := child 2857 (by norm_num) (by decide) (outside (by decide)) 325697 hp325697 (by decide)
    have hp1429 : 1429 ∈ P := child 1429 (by norm_num) (by decide) (outside (by decide)) 2857 hp2857 (by decide)
    exact (by decide : 19 ≠ 1429) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 1429 hp1429 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7217) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7217 = (2 ^ 200) ^ 36 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 17 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp173209 : 173209 ∈ P := binary 173209 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 173209 (by norm_num))
    have hp17321 : 17321 ∈ P := child 17321 (by norm_num) (by decide) (outside (by decide)) 173209 hp173209 (by decide)
    have hp2887 : 2887 ∈ P := child 2887 (by norm_num) (by decide) (outside (by decide)) 17321 hp17321 (by decide)
    exact square 19 (by norm_num) (by decide) (outside (by decide)) 2887 hp2887 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7219) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7219 = (2 ^ 200) ^ 36 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 19 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp216571 : 216571 ∈ P := binary 216571 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 216571 (by norm_num))
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 216571 hp216571 (by decide)
    have hp1328297 : 1328297 ∈ P := binary 1328297 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1328297 (by norm_num))
    have hp2069 : 2069 ∈ P := child 2069 (by norm_num) (by decide) (outside (by decide)) 1328297 hp1328297 (by decide)
    exact (by decide : 29 ≠ 2069) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 2069 hp2069 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7229) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7229 = (2 ^ 200) ^ 36 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 29 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp173497 : 173497 ∈ P := binary 173497 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 173497 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 173497 hp173497 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7253) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7253 = (2 ^ 200) ^ 36 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp188579 : 188579 ∈ P := binary 188579 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 188579 (by norm_num))
    have hp449 : 449 ∈ P := child 449 (by norm_num) (by decide) (outside (by decide)) 188579 hp188579 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 449 hp449 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7283) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7283 = (2 ^ 200) ^ 36 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 83 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp757433 : 757433 ∈ P := binary 757433 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 757433 (by norm_num))
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 757433 hp757433 (by decide)
    have hp3079 : 3079 ∈ P := child 3079 (by norm_num) (by decide) (outside (by decide)) 757433 hp757433 (by decide)
    exact (by decide : 41 ≠ 3079) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 3079 hp3079 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7297) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7297 = (2 ^ 200) ^ 36 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 97 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2743673 : 2743673 ∈ P := binary 2743673 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2743673 (by norm_num))
    have hp457279 : 457279 ∈ P := child 457279 (by norm_num) (by decide) (outside (by decide)) 2743673 hp2743673 (by decide)
    have hp1429 : 1429 ∈ P := child 1429 (by norm_num) (by decide) (outside (by decide)) 457279 hp457279 (by decide)
    exact (by decide : 1429 ≠ 457279) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1429 hp1429 457279 hp457279 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7299) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7299 = (2 ^ 200) ^ 36 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 99 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp58393 : 58393 ∈ P := binary 58393 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 58393 (by norm_num))
    have hp97 : 97 ∈ P := child 97 (by norm_num) (by decide) (outside (by decide)) 58393 hp58393 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 hp97 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk4 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({7309, 7311, 7319, 7333, 7349, 7377, 7403, 7427, 7433, 7443, 7445, 7461, 7507, 7517, 7541, 7559, 7561, 7563, 7573, 7589} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7309) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7309 = (2 ^ 200) ^ 36 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 109 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp11694401 : 11694401 ∈ P := binary 11694401 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11694401 (by norm_num))
    exact (by decide : 67 ≠ 11694401) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 11694401 hp11694401 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7311) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7311 = (2 ^ 200) ^ 36 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 111 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43867 : 43867 ∈ P := binary 43867 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43867 (by norm_num))
    have hp997 : 997 ∈ P := child 997 (by norm_num) (by decide) (outside (by decide)) 43867 hp43867 (by decide)
    have hp499 : 499 ∈ P := child 499 (by norm_num) (by decide) (outside (by decide)) 997 hp997 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 499 hp499 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7319) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7319 = (2 ^ 200) ^ 36 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 119 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1405249 : 1405249 ∈ P := binary 1405249 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1405249 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 1405249 hp1405249 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7333) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7333 = (2 ^ 200) ^ 36 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 133 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp175993 : 175993 ∈ P := binary 175993 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 175993 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 175993 hp175993 (by decide)
    exact (by decide : 13 ≠ 175993) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 175993 hp175993 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7349) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7349 = (2 ^ 200) ^ 36 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 149 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp14699 : 14699 ∈ P := binary 14699 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 14699 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 14699 hp14699 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7377) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7377 = (2 ^ 200) ^ 36 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 36 * 2 ^ 177 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp8970433 : 8970433 ∈ P := binary 8970433 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 8970433 (by norm_num))
    have hp407747 : 407747 ∈ P := child 407747 (by norm_num) (by decide) (outside (by decide)) 8970433 hp8970433 (by decide)
    exact (by decide : 407747 ≠ 8970433) (unique 11 (by norm_num) (by decide) (outside (by decide)) 407747 hp407747 8970433 hp8970433 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7403) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7403 = (2 ^ 200) ^ 37 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 3 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2665081 : 2665081 ∈ P := binary 2665081 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2665081 (by norm_num))
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 2665081 hp2665081 (by decide)
    exact (by decide : 41 ≠ 2665081) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 2665081 hp2665081 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7427) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7427 = (2 ^ 200) ^ 37 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 27 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43 : 43 ∈ P := binary 43 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43 (by norm_num))
    have hp44563 : 44563 ∈ P := binary 44563 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 44563 (by norm_num))
    have hp857 : 857 ∈ P := child 857 (by norm_num) (by decide) (outside (by decide)) 44563 hp44563 (by decide)
    exact (by decide : 43 ≠ 857) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 857 hp857 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7433) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7433 = (2 ^ 200) ^ 37 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 33 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp7626259 : 7626259 ∈ P := binary 7626259 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 7626259 (by norm_num))
    have hp14867 : 14867 ∈ P := binary 14867 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 14867 (by norm_num))
    have hp59 : 59 ∈ P := child 59 (by norm_num) (by decide) (outside (by decide)) 14867 hp14867 (by decide)
    exact (by decide : 59 ≠ 7626259) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 hp59 7626259 hp7626259 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7443) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7443 = (2 ^ 200) ^ 37 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 43 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3751273 : 3751273 ∈ P := binary 3751273 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3751273 (by norm_num))
    have hp9521 : 9521 ∈ P := child 9521 (by norm_num) (by decide) (outside (by decide)) 3751273 hp3751273 (by decide)
    exact square 23 (by norm_num) (by decide) (outside (by decide)) 9521 hp9521 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7445) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7445 = (2 ^ 200) ^ 37 * 2 ^ 45 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 45 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp14891 : 14891 ∈ P := binary 14891 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 14891 (by norm_num))
    exact (by decide : 67 ≠ 14891) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 14891 hp14891 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7461) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7461 = (2 ^ 200) ^ 37 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 61 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp14923 : 14923 ∈ P := binary 14923 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 14923 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 14923 hp14923 (by decide)
    exact (by decide : 13 ≠ 14923) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 14923 hp14923 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7507) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7507 = (2 ^ 200) ^ 37 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 107 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3107899 : 3107899 ∈ P := binary 3107899 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3107899 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 3107899 hp3107899 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7517) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7517 = (2 ^ 200) ^ 37 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 117 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4344827 : 4344827 ∈ P := binary 4344827 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4344827 (by norm_num))
    have hp362069 : 362069 ∈ P := child 362069 (by norm_num) (by decide) (outside (by decide)) 4344827 hp4344827 (by decide)
    have hp149 : 149 ∈ P := child 149 (by norm_num) (by decide) (outside (by decide)) 362069 hp362069 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 149 hp149 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7541) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7541 = (2 ^ 200) ^ 37 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 141 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp15083 : 15083 ∈ P := binary 15083 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 15083 (by norm_num))
    have hp419 : 419 ∈ P := child 419 (by norm_num) (by decide) (outside (by decide)) 15083 hp15083 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 419) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 419 hp419 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7559) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7559 = (2 ^ 200) ^ 37 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 159 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp771019 : 771019 ∈ P := binary 771019 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 771019 (by norm_num))
    have hp1375739 : 1375739 ∈ P := binary 1375739 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1375739 (by norm_num))
    exact (by decide : 771019 ≠ 1375739) (unique 5 (by norm_num) (by decide) (outside (by decide)) 771019 hp771019 1375739 hp1375739 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7561) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7561 = (2 ^ 200) ^ 37 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 161 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp136099 : 136099 ∈ P := binary 136099 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 136099 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 136099 hp136099 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7563) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7563 = (2 ^ 200) ^ 37 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 163 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp11314249 : 11314249 ∈ P := binary 11314249 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11314249 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 11314249 hp11314249 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7573) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7573 = (2 ^ 200) ^ 37 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 173 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp121169 : 121169 ∈ P := binary 121169 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 121169 (by norm_num))
    have hp577 : 577 ∈ P := child 577 (by norm_num) (by decide) (outside (by decide)) 121169 hp121169 (by decide)
    exact square 17 (by norm_num) (by decide) (outside (by decide)) 577 hp577 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7589) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7589 = (2 ^ 200) ^ 37 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 189 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5524793 : 5524793 ∈ P := binary 5524793 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5524793 (by norm_num))
    have hp131 : 131 ∈ P := child 131 (by norm_num) (by decide) (outside (by decide)) 5524793 hp5524793 (by decide)
    exact (by decide : 131 ≠ 5524793) (unique 11 (by norm_num) (by decide) (outside (by decide)) 131 hp131 5524793 hp5524793 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk5 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({7593, 7603, 7607, 7609, 7617, 7621, 7649, 7653, 7655, 7681, 7691, 7699, 7703, 7715, 7717, 7753, 7817, 7819, 7829, 7861} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7593) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7593 = (2 ^ 200) ^ 37 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 37 * 2 ^ 193 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp75931 : 75931 ∈ P := binary 75931 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 75931 (by norm_num))
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 75931 hp75931 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7603) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7603 = (2 ^ 200) ^ 38 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 3 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3588617 : 3588617 ∈ P := binary 3588617 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3588617 (by norm_num))
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 3588617 hp3588617 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7607) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7607 = (2 ^ 200) ^ 38 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 7 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp289067 : 289067 ∈ P := binary 289067 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 289067 (by norm_num))
    exact (by decide : 67 ≠ 289067) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 289067 hp289067 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7609) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7609 = (2 ^ 200) ^ 38 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 9 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1765289 : 1765289 ∈ P := binary 1765289 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1765289 (by norm_num))
    exact square 19 (by norm_num) (by decide) (outside (by decide)) 1765289 hp1765289 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7617) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7617 = (2 ^ 200) ^ 38 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 17 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1660507 : 1660507 ∈ P := binary 1660507 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1660507 (by norm_num))
    have hp18049 : 18049 ∈ P := child 18049 (by norm_num) (by decide) (outside (by decide)) 1660507 hp1660507 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 18049 hp18049 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7621) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7621 = (2 ^ 200) ^ 38 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 21 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp365809 : 365809 ∈ P := binary 365809 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 365809 (by norm_num))
    have hp157 : 157 ∈ P := child 157 (by norm_num) (by decide) (outside (by decide)) 365809 hp365809 (by decide)
    have hp79 : 79 ∈ P := child 79 (by norm_num) (by decide) (outside (by decide)) 157 hp157 (by decide)
    exact (by decide : 79 ≠ 365809) (unique 5 (by norm_num) (by decide) (outside (by decide)) 79 hp79 365809 hp365809 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7649) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7649 = (2 ^ 200) ^ 38 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 49 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp15299 : 15299 ∈ P := binary 15299 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 15299 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 15299 hp15299 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7653) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7653 = (2 ^ 200) ^ 38 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp15307 : 15307 ∈ P := binary 15307 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 15307 (by norm_num))
    have hp89 : 89 ∈ P := child 89 (by norm_num) (by decide) (outside (by decide)) 15307 hp15307 (by decide)
    have hp3321403 : 3321403 ∈ P := binary 3321403 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3321403 (by norm_num))
    have hp15667 : 15667 ∈ P := child 15667 (by norm_num) (by decide) (outside (by decide)) 3321403 hp3321403 (by decide)
    have hp3917 : 3917 ∈ P := child 3917 (by norm_num) (by decide) (outside (by decide)) 15667 hp15667 (by decide)
    have hp653 : 653 ∈ P := child 653 (by norm_num) (by decide) (outside (by decide)) 3917 hp3917 (by decide)
    have hp109 : 109 ∈ P := child 109 (by norm_num) (by decide) (outside (by decide)) 653 hp653 (by decide)
    exact (by decide : 89 ≠ 109) (unique 5 (by norm_num) (by decide) (outside (by decide)) 89 hp89 109 hp109 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7655) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7655 = (2 ^ 200) ^ 38 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 55 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp107171 : 107171 ∈ P := binary 107171 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 107171 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 107171 hp107171 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7681) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7681 = (2 ^ 200) ^ 38 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 81 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp629843 : 629843 ∈ P := binary 629843 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 629843 (by norm_num))
    have hp719 : 719 ∈ P := child 719 (by norm_num) (by decide) (outside (by decide)) 629843 hp629843 (by decide)
    have hp73 : 73 ∈ P := child 73 (by norm_num) (by decide) (outside (by decide)) 629843 hp629843 (by decide)
    have hp37 : 37 ∈ P := child 37 (by norm_num) (by decide) (outside (by decide)) 73 hp73 (by decide)
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 37 hp37 (by decide)
    exact (by decide : 19 ≠ 719) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 719 hp719 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7691) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7691 = (2 ^ 200) ^ 38 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 91 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp430697 : 430697 ∈ P := binary 430697 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 430697 (by norm_num))
    have hp3121 : 3121 ∈ P := child 3121 (by norm_num) (by decide) (outside (by decide)) 430697 hp430697 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 3121) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 3121 hp3121 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7699) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7699 = (2 ^ 200) ^ 38 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 99 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp11317531 : 11317531 ∈ P := binary 11317531 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11317531 (by norm_num))
    have hp2829383 : 2829383 ∈ P := child 2829383 (by norm_num) (by decide) (outside (by decide)) 11317531 hp11317531 (by decide)
    have hp13099 : 13099 ∈ P := child 13099 (by norm_num) (by decide) (outside (by decide)) 2829383 hp2829383 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 13099 hp13099 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7703) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7703 = (2 ^ 200) ^ 38 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 103 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp46219 : 46219 ∈ P := binary 46219 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 46219 (by norm_num))
    have hp2311 : 2311 ∈ P := child 2311 (by norm_num) (by decide) (outside (by decide)) 46219 hp46219 (by decide)
    exact square 17 (by norm_num) (by decide) (outside (by decide)) 2311 hp2311 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7715) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7715 = (2 ^ 200) ^ 38 * 2 ^ 115 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 115 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp108011 : 108011 ∈ P := binary 108011 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 108011 (by norm_num))
    have hp9001 : 9001 ∈ P := child 9001 (by norm_num) (by decide) (outside (by decide)) 108011 hp108011 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 9001) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 9001 hp9001 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7717) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7717 = (2 ^ 200) ^ 38 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 117 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3843067 : 3843067 ∈ P := binary 3843067 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3843067 (by norm_num))
    have hp419 : 419 ∈ P := child 419 (by norm_num) (by decide) (outside (by decide)) 3843067 hp3843067 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 419) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 419 hp419 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7753) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7753 = (2 ^ 200) ^ 38 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 38 * 2 ^ 153 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1007891 : 1007891 ∈ P := binary 1007891 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1007891 (by norm_num))
    have hp27997 : 27997 ∈ P := child 27997 (by norm_num) (by decide) (outside (by decide)) 1007891 hp1007891 (by decide)
    have hp13999 : 13999 ∈ P := child 13999 (by norm_num) (by decide) (outside (by decide)) 27997 hp27997 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 13999 hp13999 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7817) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7817 = (2 ^ 200) ^ 39 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 17 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp515923 : 515923 ∈ P := binary 515923 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 515923 (by norm_num))
    have hp128981 : 128981 ∈ P := child 128981 (by norm_num) (by decide) (outside (by decide)) 515923 hp515923 (by decide)
    exact (by decide : 331 ≠ 128981) (unique 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 128981 hp128981 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7819) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7819 = (2 ^ 200) ^ 39 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 19 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp234571 : 234571 ∈ P := binary 234571 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 234571 (by norm_num))
    exact square 13 (by norm_num) (by decide) (outside (by decide)) 234571 hp234571 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7829) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7829 = (2 ^ 200) ^ 39 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 29 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp955139 : 955139 ∈ P := binary 955139 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 955139 (by norm_num))
    have hp15919 : 15919 ∈ P := child 15919 (by norm_num) (by decide) (outside (by decide)) 955139 hp955139 (by decide)
    exact (by decide : 15919 ≠ 955139) (unique 5 (by norm_num) (by decide) (outside (by decide)) 15919 hp15919 955139 hp955139 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7861) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7861 = (2 ^ 200) ^ 39 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 61 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp141499 : 141499 ∈ P := binary 141499 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 141499 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 141499 hp141499 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk6 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({7873, 7899, 7901, 7903, 7909, 7933, 7949, 7963, 7969, 7971, 7985, 8005, 8011, 8013, 8061, 8069, 8087, 8093, 8095, 8117} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7873) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7873 = (2 ^ 200) ^ 39 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 73 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2598091 : 2598091 ∈ P := binary 2598091 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2598091 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 2598091) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 2598091 hp2598091 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7899) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7899 = (2 ^ 200) ^ 39 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 99 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2701459 : 2701459 ∈ P := binary 2701459 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2701459 (by norm_num))
    have hp293 : 293 ∈ P := child 293 (by norm_num) (by decide) (outside (by decide)) 2701459 hp2701459 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 293 hp293 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7901) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7901 = (2 ^ 200) ^ 39 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 101 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3176203 : 3176203 ∈ P := binary 3176203 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3176203 (by norm_num))
    have hp7027 : 7027 ∈ P := child 7027 (by norm_num) (by decide) (outside (by decide)) 3176203 hp3176203 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 7027) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 7027 hp7027 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7903) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7903 = (2 ^ 200) ^ 39 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 103 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2070587 : 2070587 ∈ P := binary 2070587 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2070587 (by norm_num))
    exact square 13 (by norm_num) (by decide) (outside (by decide)) 2070587 hp2070587 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7909) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7909 = (2 ^ 200) ^ 39 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 109 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp683 : 683 ∈ P := binary 683 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 683 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 683 hp683 (by decide)
    have hp34513 : 34513 ∈ P := binary 34513 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 34513 (by norm_num))
    have hp17257 : 17257 ∈ P := child 17257 (by norm_num) (by decide) (outside (by decide)) 34513 hp34513 (by decide)
    have hp8629 : 8629 ∈ P := child 8629 (by norm_num) (by decide) (outside (by decide)) 17257 hp17257 (by decide)
    exact (by decide : 19 ≠ 8629) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 8629 hp8629 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7933) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7933 = (2 ^ 200) ^ 39 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 133 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp1665931 : 1665931 ∈ P := binary 1665931 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1665931 (by norm_num))
    exact (by decide : 67 ≠ 1665931) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 1665931 hp1665931 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7949) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7949 = (2 ^ 200) ^ 39 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 149 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1144657 : 1144657 ∈ P := binary 1144657 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1144657 (by norm_num))
    have hp572329 : 572329 ∈ P := child 572329 (by norm_num) (by decide) (outside (by decide)) 1144657 hp1144657 (by decide)
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 572329 hp572329 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7963) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7963 = (2 ^ 200) ^ 39 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 163 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp47779 : 47779 ∈ P := binary 47779 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 47779 (by norm_num))
    have hp1082969 : 1082969 ∈ P := binary 1082969 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1082969 (by norm_num))
    exact (by decide : 47779 ≠ 1082969) (unique 5 (by norm_num) (by decide) (outside (by decide)) 47779 hp47779 1082969 hp1082969 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7969) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7969 = (2 ^ 200) ^ 39 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 169 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp956281 : 956281 ∈ P := binary 956281 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 956281 (by norm_num))
    have hp149 : 149 ∈ P := child 149 (by norm_num) (by decide) (outside (by decide)) 956281 hp956281 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 149 hp149 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7971) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7971 = (2 ^ 200) ^ 39 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 171 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1211593 : 1211593 ∈ P := binary 1211593 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1211593 (by norm_num))
    have hp26339 : 26339 ∈ P := child 26339 (by norm_num) (by decide) (outside (by decide)) 1211593 hp1211593 (by decide)
    have hp439 : 439 ∈ P := child 439 (by norm_num) (by decide) (outside (by decide)) 26339 hp26339 (by decide)
    exact (by decide : 439 ≠ 26339) (unique 5 (by norm_num) (by decide) (outside (by decide)) 439 hp439 26339 hp26339 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 7985) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 7985 = (2 ^ 200) ^ 39 * 2 ^ 185 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 39 * 2 ^ 185 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp15971 : 15971 ∈ P := binary 15971 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 15971 (by norm_num))
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 15971 hp15971 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8005) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8005 = (2 ^ 200) ^ 40 * 2 ^ 5 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 5 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3203 : 3203 ∈ P := binary 3203 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3203 (by norm_num))
    have hp89 : 89 ∈ P := child 89 (by norm_num) (by decide) (outside (by decide)) 3203 hp3203 (by decide)
    have hp8981611 : 8981611 ∈ P := binary 8981611 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 8981611 (by norm_num))
    have hp709 : 709 ∈ P := child 709 (by norm_num) (by decide) (outside (by decide)) 8981611 hp8981611 (by decide)
    exact (by decide : 89 ≠ 709) (unique 5 (by norm_num) (by decide) (outside (by decide)) 89 hp89 709 hp709 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8011) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8011 = (2 ^ 200) ^ 40 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 11 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp817123 : 817123 ∈ P := binary 817123 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 817123 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 817123 hp817123 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8013) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8013 = (2 ^ 200) ^ 40 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 13 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1282081 : 1282081 ∈ P := binary 1282081 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1282081 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 1282081 hp1282081 (by decide)
    have hp33739 : 33739 ∈ P := child 33739 (by norm_num) (by decide) (outside (by decide)) 1282081 hp1282081 (by decide)
    exact (by decide : 19 ≠ 33739) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 33739 hp33739 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8061) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8061 = (2 ^ 200) ^ 40 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 61 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp64489 : 64489 ∈ P := binary 64489 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 64489 (by norm_num))
    have hp6449 : 6449 ∈ P := child 6449 (by norm_num) (by decide) (outside (by decide)) 64489 hp64489 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 6449 hp6449 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8069) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8069 = (2 ^ 200) ^ 40 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 69 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp16139 : 16139 ∈ P := binary 16139 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 16139 (by norm_num))
    have hp269 : 269 ∈ P := child 269 (by norm_num) (by decide) (outside (by decide)) 16139 hp16139 (by decide)
    exact (by decide : 269 ≠ 16139) (unique 5 (by norm_num) (by decide) (outside (by decide)) 269 hp269 16139 hp16139 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8087) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8087 = (2 ^ 200) ^ 40 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 87 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp48523 : 48523 ∈ P := binary 48523 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 48523 (by norm_num))
    have hp1733 : 1733 ∈ P := child 1733 (by norm_num) (by decide) (outside (by decide)) 48523 hp48523 (by decide)
    exact square 17 (by norm_num) (by decide) (outside (by decide)) 1733 hp1733 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8093) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8093 = (2 ^ 200) ^ 40 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 93 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp258977 : 258977 ∈ P := binary 258977 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 258977 (by norm_num))
    exact (by decide : 67 ≠ 258977) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 258977 hp258977 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8095) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8095 = (2 ^ 200) ^ 40 * 2 ^ 95 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 95 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp178091 : 178091 ∈ P := binary 178091 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 178091 (by norm_num))
    exact (by decide : 67 ≠ 178091) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 178091 hp178091 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8117) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8117 = (2 ^ 200) ^ 40 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 117 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp974041 : 974041 ∈ P := binary 974041 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 974041 (by norm_num))
    have hp487021 : 487021 ∈ P := child 487021 (by norm_num) (by decide) (outside (by decide)) 974041 hp974041 (by decide)
    have hp101 : 101 ∈ P := child 101 (by norm_num) (by decide) (outside (by decide)) 487021 hp487021 (by decide)
    exact (by decide : 67 ≠ 101) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 101 hp101 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk7 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({8123, 8129, 8147, 8167, 8179, 8185, 8187, 8221, 8233, 8237, 8243, 8263, 8273, 8297, 8301, 8309, 8363, 8371, 8377, 8407} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8123) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8123 = (2 ^ 200) ^ 40 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 123 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp113723 : 113723 ∈ P := binary 113723 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 113723 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 113723 hp113723 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8129) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8129 = (2 ^ 200) ^ 40 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 129 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp65033 : 65033 ∈ P := binary 65033 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 65033 (by norm_num))
    have hp3613 : 3613 ∈ P := child 3613 (by norm_num) (by decide) (outside (by decide)) 65033 hp65033 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 3613 hp3613 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8147) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8147 = (2 ^ 200) ^ 40 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 147 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp391057 : 391057 ∈ P := binary 391057 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 391057 (by norm_num))
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 391057 hp391057 (by decide)
    have hp251 : 251 ∈ P := child 251 (by norm_num) (by decide) (outside (by decide)) 391057 hp391057 (by decide)
    exact (by decide : 41 ≠ 251) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 251 hp251 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8167) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8167 = (2 ^ 200) ^ 40 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 167 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp522689 : 522689 ∈ P := binary 522689 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 522689 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 522689 hp522689 (by decide)
    exact (by decide : 19 ≠ 522689) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 522689 hp522689 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8179) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8179 = (2 ^ 200) ^ 40 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 179 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp179939 : 179939 ∈ P := binary 179939 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 179939 (by norm_num))
    have hp2999 : 2999 ∈ P := child 2999 (by norm_num) (by decide) (outside (by decide)) 179939 hp179939 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 2999 hp2999 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8185) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8185 = (2 ^ 200) ^ 40 * 2 ^ 185 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 185 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp147331 : 147331 ∈ P := binary 147331 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 147331 (by norm_num))
    have hp36833 : 36833 ∈ P := child 36833 (by norm_num) (by decide) (outside (by decide)) 147331 hp147331 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 36833) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 36833 hp36833 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8187) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8187 = (2 ^ 200) ^ 40 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 40 * 2 ^ 187 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp6336739 : 6336739 ∈ P := binary 6336739 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 6336739 (by norm_num))
    have hp1309921 : 1309921 ∈ P := binary 1309921 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1309921 (by norm_num))
    have hp179 : 179 ∈ P := child 179 (by norm_num) (by decide) (outside (by decide)) 1309921 hp1309921 (by decide)
    exact (by decide : 179 ≠ 6336739) (unique 5 (by norm_num) (by decide) (outside (by decide)) 179 hp179 6336739 hp6336739 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8221) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8221 = (2 ^ 200) ^ 41 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 21 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1463339 : 1463339 ∈ P := binary 1463339 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1463339 (by norm_num))
    exact square 29 (by norm_num) (by decide) (outside (by decide)) 1463339 hp1463339 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8233) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8233 = (2 ^ 200) ^ 41 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 33 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp543379 : 543379 ∈ P := binary 543379 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 543379 (by norm_num))
    have hp101 : 101 ∈ P := child 101 (by norm_num) (by decide) (outside (by decide)) 543379 hp543379 (by decide)
    exact (by decide : 67 ≠ 101) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 101 hp101 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8237) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8237 = (2 ^ 200) ^ 41 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 37 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp214163 : 214163 ∈ P := binary 214163 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 214163 (by norm_num))
    exact sepTernary 661 (by norm_num) (by decide) (outside (by decide)) (by decide) 214163 hp214163 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8243) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8243 = (2 ^ 200) ^ 41 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 43 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1648601 : 1648601 ∈ P := binary 1648601 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1648601 (by norm_num))
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 1648601 hp1648601 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8263) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8263 = (2 ^ 200) ^ 41 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 63 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp181787 : 181787 ∈ P := binary 181787 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 181787 (by norm_num))
    have hp15149 : 15149 ∈ P := child 15149 (by norm_num) (by decide) (outside (by decide)) 181787 hp181787 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 15149 hp15149 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8273) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8273 = (2 ^ 200) ^ 41 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 73 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp16547 : 16547 ∈ P := binary 16547 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 16547 (by norm_num))
    have hp197 : 197 ∈ P := child 197 (by norm_num) (by decide) (outside (by decide)) 16547 hp16547 (by decide)
    have hp1191313 : 1191313 ∈ P := binary 1191313 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1191313 (by norm_num))
    have hp131 : 131 ∈ P := child 131 (by norm_num) (by decide) (outside (by decide)) 1191313 hp1191313 (by decide)
    exact (by decide : 131 ≠ 197) (unique 11 (by norm_num) (by decide) (outside (by decide)) 131 hp131 197 hp197 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8297) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8297 = (2 ^ 200) ^ 41 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 97 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp66377 : 66377 ∈ P := binary 66377 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 66377 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 66377 hp66377 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8301) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8301 = (2 ^ 200) ^ 41 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 101 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp16603 : 16603 ∈ P := binary 16603 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 16603 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 16603) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 16603 hp16603 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8309) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8309 = (2 ^ 200) ^ 41 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 109 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp16619 : 16619 ∈ P := binary 16619 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 16619 (by norm_num))
    have hp277 : 277 ∈ P := child 277 (by norm_num) (by decide) (outside (by decide)) 16619 hp16619 (by decide)
    have hp139 : 139 ∈ P := child 139 (by norm_num) (by decide) (outside (by decide)) 277 hp277 (by decide)
    exact (by decide : 139 ≠ 16619) (unique 5 (by norm_num) (by decide) (outside (by decide)) 139 hp139 16619 hp16619 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8363) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8363 = (2 ^ 200) ^ 41 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 163 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp200713 : 200713 ∈ P := binary 200713 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 200713 (by norm_num))
    have hp100357 : 100357 ∈ P := child 100357 (by norm_num) (by decide) (outside (by decide)) 200713 hp200713 (by decide)
    exact square 19 (by norm_num) (by decide) (outside (by decide)) 100357 hp100357 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8371) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8371 = (2 ^ 200) ^ 41 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 171 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp401809 : 401809 ∈ P := binary 401809 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 401809 (by norm_num))
    have hp683 : 683 ∈ P := binary 683 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 683 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 683 hp683 (by decide)
    exact (by decide : 19 ≠ 401809) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 401809 hp401809 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8377) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8377 = (2 ^ 200) ^ 41 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 41 * 2 ^ 177 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp552883 : 552883 ∈ P := binary 552883 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 552883 (by norm_num))
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 552883 hp552883 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8407) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8407 = (2 ^ 200) ^ 42 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 7 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43 : 43 ∈ P := binary 43 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43 (by norm_num))
    have hp1924003 : 1924003 ∈ P := binary 1924003 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1924003 (by norm_num))
    have hp481001 : 481001 ∈ P := child 481001 (by norm_num) (by decide) (outside (by decide)) 1924003 hp1924003 (by decide)
    have hp80167 : 80167 ∈ P := child 80167 (by norm_num) (by decide) (outside (by decide)) 481001 hp481001 (by decide)
    exact (by decide : 43 ≠ 80167) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 80167 hp80167 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk8 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({8409, 8431, 8447, 8465, 8467, 8489, 8513, 8571, 8583, 8609, 8637, 8677, 8691, 8693, 8719, 8727, 8731, 8737, 8753, 8765} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8409) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8409 = (2 ^ 200) ^ 42 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 9 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp353179 : 353179 ∈ P := binary 353179 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 353179 (by norm_num))
    have hp17659 : 17659 ∈ P := child 17659 (by norm_num) (by decide) (outside (by decide)) 353179 hp353179 (by decide)
    exact (by decide : 17659 ≠ 353179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 17659 hp17659 353179 hp353179 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8431) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8431 = (2 ^ 200) ^ 42 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 31 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp50587 : 50587 ∈ P := binary 50587 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 50587 (by norm_num))
    have hp12647 : 12647 ∈ P := child 12647 (by norm_num) (by decide) (outside (by decide)) 50587 hp50587 (by decide)
    exact (by decide : 67 ≠ 12647) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 12647 hp12647 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8447) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8447 = (2 ^ 200) ^ 42 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 47 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp202729 : 202729 ∈ P := binary 202729 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 202729 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 202729 hp202729 (by decide)
    exact (by decide : 19 ≠ 202729) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 202729 hp202729 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8465) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8465 = (2 ^ 200) ^ 42 * 2 ^ 65 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 65 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp16931 : 16931 ∈ P := binary 16931 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 16931 (by norm_num))
    exact (by decide : 67 ≠ 16931) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 16931 hp16931 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8467) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8467 = (2 ^ 200) ^ 42 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 67 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp2286091 : 2286091 ∈ P := binary 2286091 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2286091 (by norm_num))
    exact (by decide : 67 ≠ 2286091) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 2286091 hp2286091 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8489) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8489 = (2 ^ 200) ^ 42 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 89 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp16979 : 16979 ∈ P := binary 16979 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 16979 (by norm_num))
    have hp1307 : 1307 ∈ P := binary 1307 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1307 (by norm_num))
    have hp109 : 109 ∈ P := child 109 (by norm_num) (by decide) (outside (by decide)) 1307 hp1307 (by decide)
    exact (by decide : 109 ≠ 16979) (unique 5 (by norm_num) (by decide) (outside (by decide)) 109 hp109 16979 hp16979 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8513) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8513 = (2 ^ 200) ^ 42 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 113 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp17027 : 17027 ∈ P := binary 17027 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 17027 (by norm_num))
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 17027 hp17027 (by decide)
    exact (by decide : 43 ≠ 17027) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 17027 hp17027 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8571) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8571 = (2 ^ 200) ^ 42 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 171 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp342841 : 342841 ∈ P := binary 342841 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 342841 (by norm_num))
    have hp37 : 37 ∈ P := child 37 (by norm_num) (by decide) (outside (by decide)) 342841 hp342841 (by decide)
    have hp113 : 113 ∈ P := child 113 (by norm_num) (by decide) (outside (by decide)) 342841 hp342841 (by decide)
    exact (by decide : 37 ≠ 113) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 hp37 113 hp113 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8583) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8583 = (2 ^ 200) ^ 42 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 42 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp8171017 : 8171017 ∈ P := binary 8171017 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 8171017 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    exact (by decide : 331 ≠ 8171017) (unique 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 8171017 hp8171017 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8609) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8609 = (2 ^ 200) ^ 43 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 9 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp4907131 : 4907131 ∈ P := binary 4907131 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4907131 (by norm_num))
    have hp1226783 : 1226783 ∈ P := child 1226783 (by norm_num) (by decide) (outside (by decide)) 4907131 hp4907131 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 1226783 hp1226783 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8637) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8637 = (2 ^ 200) ^ 43 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 37 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp86371 : 86371 ∈ P := binary 86371 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 86371 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 86371 hp86371 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8677) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8677 = (2 ^ 200) ^ 43 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 77 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp86771 : 86771 ∈ P := binary 86771 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 86771 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 86771) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 86771 hp86771 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8691) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8691 = (2 ^ 200) ^ 43 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 91 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp486697 : 486697 ∈ P := binary 486697 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 486697 (by norm_num))
    have hp6577 : 6577 ∈ P := child 6577 (by norm_num) (by decide) (outside (by decide)) 486697 hp486697 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 6577 hp6577 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8693) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8693 = (2 ^ 200) ^ 43 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 93 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp573739 : 573739 ∈ P := binary 573739 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 573739 (by norm_num))
    have hp1269179 : 1269179 ∈ P := binary 1269179 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1269179 (by norm_num))
    exact (by decide : 573739 ≠ 1269179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 573739 hp573739 1269179 hp1269179 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8719) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8719 = (2 ^ 200) ^ 43 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 119 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp680083 : 680083 ∈ P := binary 680083 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 680083 (by norm_num))
    have hp170021 : 170021 ∈ P := child 170021 (by norm_num) (by decide) (outside (by decide)) 680083 hp680083 (by decide)
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 170021 hp170021 (by decide)
    have hp659 : 659 ∈ P := child 659 (by norm_num) (by decide) (outside (by decide)) 170021 hp170021 (by decide)
    exact (by decide : 43 ≠ 659) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 659 hp659 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8727) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8727 = (2 ^ 200) ^ 43 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 127 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp52363 : 52363 ∈ P := binary 52363 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 52363 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 52363 hp52363 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8731) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8731 = (2 ^ 200) ^ 43 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 131 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1239803 : 1239803 ∈ P := binary 1239803 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1239803 (by norm_num))
    have hp34439 : 34439 ∈ P := child 34439 (by norm_num) (by decide) (outside (by decide)) 1239803 hp1239803 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 34439) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 34439 hp34439 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8737) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8737 = (2 ^ 200) ^ 43 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 137 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1188233 : 1188233 ∈ P := binary 1188233 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1188233 (by norm_num))
    have hp251 : 251 ∈ P := child 251 (by norm_num) (by decide) (outside (by decide)) 1188233 hp1188233 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 251) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 251 hp251 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8753) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8753 = (2 ^ 200) ^ 43 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 153 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp280097 : 280097 ∈ P := binary 280097 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 280097 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 280097 hp280097 (by decide)
    exact (by decide : 13 ≠ 280097) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 280097 hp280097 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8765) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8765 = (2 ^ 200) ^ 43 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 165 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp70121 : 70121 ∈ P := binary 70121 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 70121 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 70121 hp70121 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk9 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({8779, 8783, 8813, 8923, 8933, 8935, 8969, 8983, 8999, 9011, 9029, 9033, 9037, 9043, 9057, 9091, 9113, 9123, 9147, 9181} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8779) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8779 = (2 ^ 200) ^ 43 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 179 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp193139 : 193139 ∈ P := binary 193139 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 193139 (by norm_num))
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 193139 hp193139 (by decide)
    exact (by decide : 29 ≠ 193139) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 193139 hp193139 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8783) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8783 = (2 ^ 200) ^ 43 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 43 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp122963 : 122963 ∈ P := binary 122963 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 122963 (by norm_num))
    have hp10247 : 10247 ∈ P := child 10247 (by norm_num) (by decide) (outside (by decide)) 122963 hp122963 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 10247) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 10247 hp10247 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8813) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8813 = (2 ^ 200) ^ 44 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 44 * 2 ^ 13 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1075187 : 1075187 ∈ P := binary 1075187 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1075187 (by norm_num))
    have hp89599 : 89599 ∈ P := child 89599 (by norm_num) (by decide) (outside (by decide)) 1075187 hp1075187 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 89599 hp89599 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8923) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8923 = (2 ^ 200) ^ 44 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 44 * 2 ^ 123 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp11350057 : 11350057 ∈ P := binary 11350057 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11350057 (by norm_num))
    have hp5675029 : 5675029 ∈ P := child 5675029 (by norm_num) (by decide) (outside (by decide)) 11350057 hp11350057 (by decide)
    have hp7993 : 7993 ∈ P := child 7993 (by norm_num) (by decide) (outside (by decide)) 5675029 hp5675029 (by decide)
    exact (by decide : 83 ≠ 7993) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 7993 hp7993 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8933) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8933 = (2 ^ 200) ^ 44 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 44 * 2 ^ 133 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5216873 : 5216873 ∈ P := binary 5216873 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5216873 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 5216873 hp5216873 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8935) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8935 = (2 ^ 200) ^ 44 * 2 ^ 135 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 44 * 2 ^ 135 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp53611 : 53611 ∈ P := binary 53611 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 53611 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 53611 hp53611 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8969) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8969 = (2 ^ 200) ^ 44 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 44 * 2 ^ 169 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp17939 : 17939 ∈ P := binary 17939 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 17939 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 17939 hp17939 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8983) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8983 = (2 ^ 200) ^ 44 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 44 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp4940651 : 4940651 ∈ P := binary 4940651 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4940651 (by norm_num))
    have hp411721 : 411721 ∈ P := child 411721 (by norm_num) (by decide) (outside (by decide)) 4940651 hp4940651 (by decide)
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 411721 hp411721 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8999) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 8999 = (2 ^ 200) ^ 44 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 44 * 2 ^ 199 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3239641 : 3239641 ∈ P := binary 3239641 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3239641 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 3239641) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 3239641 hp3239641 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9011) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9011 = (2 ^ 200) ^ 45 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 11 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp865057 : 865057 ∈ P := binary 865057 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 865057 (by norm_num))
    have hp7331 : 7331 ∈ P := child 7331 (by norm_num) (by decide) (outside (by decide)) 865057 hp865057 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 7331 hp7331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9029) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9029 = (2 ^ 200) ^ 45 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 29 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp18059 : 18059 ∈ P := binary 18059 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 18059 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 18059) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 18059 hp18059 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9033) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9033 = (2 ^ 200) ^ 45 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 33 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp596179 : 596179 ∈ P := binary 596179 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 596179 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 596179 hp596179 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9037) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9037 = (2 ^ 200) ^ 45 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 37 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43 : 43 ∈ P := binary 43 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43 (by norm_num))
    have hp28403 : 28403 ∈ P := binary 28403 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 28403 (by norm_num))
    have hp263 : 263 ∈ P := child 263 (by norm_num) (by decide) (outside (by decide)) 28403 hp28403 (by decide)
    exact (by decide : 43 ≠ 263) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 263 hp263 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9043) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9043 = (2 ^ 200) ^ 45 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 43 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp850043 : 850043 ∈ P := binary 850043 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 850043 (by norm_num))
    have hp5449 : 5449 ∈ P := child 5449 (by norm_num) (by decide) (outside (by decide)) 850043 hp850043 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 5449 hp5449 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9057) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9057 = (2 ^ 200) ^ 45 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 57 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp9872131 : 9872131 ∈ P := binary 9872131 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 9872131 (by norm_num))
    have hp21841 : 21841 ∈ P := child 21841 (by norm_num) (by decide) (outside (by decide)) 9872131 hp9872131 (by decide)
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 21841 hp21841 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9091) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9091 = (2 ^ 200) ^ 45 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 91 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp54547 : 54547 ∈ P := binary 54547 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 54547 (by norm_num))
    have hp1049 : 1049 ∈ P := child 1049 (by norm_num) (by decide) (outside (by decide)) 54547 hp54547 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 1049 hp1049 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9113) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9113 = (2 ^ 200) ^ 45 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 113 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2731 : 2731 ∈ P := binary 2731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2731 (by norm_num))
    have hp683 : 683 ∈ P := child 683 (by norm_num) (by decide) (outside (by decide)) 2731 hp2731 (by decide)
    have hp729041 : 729041 ∈ P := binary 729041 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 729041 (by norm_num))
    have hp121507 : 121507 ∈ P := child 121507 (by norm_num) (by decide) (outside (by decide)) 729041 hp729041 (by decide)
    have hp37 : 37 ∈ P := child 37 (by norm_num) (by decide) (outside (by decide)) 121507 hp121507 (by decide)
    exact (by decide : 37 ≠ 683) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 hp37 683 hp683 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9123) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9123 = (2 ^ 200) ^ 45 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 123 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2025307 : 2025307 ∈ P := binary 2025307 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2025307 (by norm_num))
    have hp506327 : 506327 ∈ P := child 506327 (by norm_num) (by decide) (outside (by decide)) 2025307 hp2025307 (by decide)
    exact square 17 (by norm_num) (by decide) (outside (by decide)) 506327 hp506327 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9147) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9147 = (2 ^ 200) ^ 45 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 147 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp347587 : 347587 ∈ P := binary 347587 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 347587 (by norm_num))
    have hp769 : 769 ∈ P := child 769 (by norm_num) (by decide) (outside (by decide)) 347587 hp347587 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 769) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 769 hp769 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9181) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9181 = (2 ^ 200) ^ 45 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 45 * 2 ^ 181 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3011369 : 3011369 ∈ P := binary 3011369 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3011369 (by norm_num))
    have hp100379 : 100379 ∈ P := child 100379 (by norm_num) (by decide) (outside (by decide)) 3011369 hp3011369 (by decide)
    exact (by decide : 100379 ≠ 3011369) (unique 5 (by norm_num) (by decide) (outside (by decide)) 100379 hp100379 3011369 hp3011369 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk10 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({9203, 9227, 9247, 9293, 9305, 9347, 9365, 9419, 9433, 9461, 9463, 9473, 9489, 9493, 9497, 9521, 9543, 9549, 9587, 9611} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9203) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9203 = (2 ^ 200) ^ 46 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 46 * 2 ^ 3 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp6847033 : 6847033 ∈ P := binary 6847033 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 6847033 (by norm_num))
    have hp3423517 : 3423517 ∈ P := child 3423517 (by norm_num) (by decide) (outside (by decide)) 6847033 hp6847033 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 3423517) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 3423517 hp3423517 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9227) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9227 = (2 ^ 200) ^ 46 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 46 * 2 ^ 27 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp4945673 : 4945673 ∈ P := binary 4945673 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4945673 (by norm_num))
    exact (by decide : 67 ≠ 4945673) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 4945673 hp4945673 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9247) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9247 = (2 ^ 200) ^ 46 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 46 * 2 ^ 47 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43 : 43 ∈ P := binary 43 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43 (by norm_num))
    have hp2274763 : 2274763 ∈ P := binary 2274763 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2274763 (by norm_num))
    have hp568691 : 568691 ∈ P := child 568691 (by norm_num) (by decide) (outside (by decide)) 2274763 hp2274763 (by decide)
    have hp15797 : 15797 ∈ P := child 15797 (by norm_num) (by decide) (outside (by decide)) 568691 hp568691 (by decide)
    have hp2633 : 2633 ∈ P := child 2633 (by norm_num) (by decide) (outside (by decide)) 15797 hp15797 (by decide)
    have hp439 : 439 ∈ P := child 439 (by norm_num) (by decide) (outside (by decide)) 2633 hp2633 (by decide)
    exact (by decide : 43 ≠ 439) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 439 hp439 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9293) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9293 = (2 ^ 200) ^ 46 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 46 * 2 ^ 93 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp18587 : 18587 ∈ P := binary 18587 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 18587 (by norm_num))
    have hp1549 : 1549 ∈ P := child 1549 (by norm_num) (by decide) (outside (by decide)) 18587 hp18587 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 1549 hp1549 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9305) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9305 = (2 ^ 200) ^ 46 * 2 ^ 105 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 46 * 2 ^ 105 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp74441 : 74441 ∈ P := binary 74441 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 74441 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 74441 hp74441 (by decide)
    have hp653 : 653 ∈ P := child 653 (by norm_num) (by decide) (outside (by decide)) 74441 hp74441 (by decide)
    have hp109 : 109 ∈ P := child 109 (by norm_num) (by decide) (outside (by decide)) 653 hp653 (by decide)
    exact (by decide : 19 ≠ 109) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 109 hp109 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9347) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9347 = (2 ^ 200) ^ 46 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 46 * 2 ^ 147 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2731 : 2731 ∈ P := binary 2731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2731 (by norm_num))
    have hp683 : 683 ∈ P := child 683 (by norm_num) (by decide) (outside (by decide)) 2731 hp2731 (by decide)
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 683 hp683 (by decide)
    have hp34513 : 34513 ∈ P := binary 34513 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 34513 (by norm_num))
    have hp17257 : 17257 ∈ P := child 17257 (by norm_num) (by decide) (outside (by decide)) 34513 hp34513 (by decide)
    have hp8629 : 8629 ∈ P := child 8629 (by norm_num) (by decide) (outside (by decide)) 17257 hp17257 (by decide)
    exact (by decide : 19 ≠ 8629) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 8629 hp8629 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9365) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9365 = (2 ^ 200) ^ 46 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 46 * 2 ^ 165 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp18731 : 18731 ∈ P := binary 18731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 18731 (by norm_num))
    have hp223 : 223 ∈ P := child 223 (by norm_num) (by decide) (outside (by decide)) 18731 hp18731 (by decide)
    exact (by decide : 223 ≠ 18731) (unique 7 (by norm_num) (by decide) (outside (by decide)) 223 hp223 18731 hp18731 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9419) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9419 = (2 ^ 200) ^ 47 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 19 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp75353 : 75353 ∈ P := binary 75353 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 75353 (by norm_num))
    exact sepTernary 661 (by norm_num) (by decide) (outside (by decide)) (by decide) 75353 hp75353 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9433) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9433 = (2 ^ 200) ^ 47 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 33 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2414849 : 2414849 ∈ P := binary 2414849 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2414849 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 2414849 hp2414849 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9461) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9461 = (2 ^ 200) ^ 47 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 61 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp756881 : 756881 ∈ P := binary 756881 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 756881 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 756881) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 756881 hp756881 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9463) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9463 = (2 ^ 200) ^ 47 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 63 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp1192339 : 1192339 ∈ P := binary 1192339 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1192339 (by norm_num))
    have hp59617 : 59617 ∈ P := child 59617 (by norm_num) (by decide) (outside (by decide)) 1192339 hp1192339 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 59617 hp59617 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9473) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9473 = (2 ^ 200) ^ 47 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 73 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp18947 : 18947 ∈ P := binary 18947 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 18947 (by norm_num))
    have hp1579 : 1579 ∈ P := child 1579 (by norm_num) (by decide) (outside (by decide)) 18947 hp18947 (by decide)
    have hp79 : 79 ∈ P := child 79 (by norm_num) (by decide) (outside (by decide)) 1579 hp1579 (by decide)
    exact (by decide : 79 ≠ 1579) (unique 5 (by norm_num) (by decide) (outside (by decide)) 79 hp79 1579 hp1579 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9489) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9489 = (2 ^ 200) ^ 47 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 89 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp18979 : 18979 ∈ P := binary 18979 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 18979 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 18979 hp18979 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9493) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9493 = (2 ^ 200) ^ 47 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 93 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp379721 : 379721 ∈ P := binary 379721 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 379721 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 379721) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 379721 hp379721 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9497) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9497 = (2 ^ 200) ^ 47 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 97 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp6173051 : 6173051 ∈ P := binary 6173051 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 6173051 (by norm_num))
    have hp59 : 59 ∈ P := child 59 (by norm_num) (by decide) (outside (by decide)) 6173051 hp6173051 (by decide)
    have hp8719 : 8719 ∈ P := child 8719 (by norm_num) (by decide) (outside (by decide)) 6173051 hp6173051 (by decide)
    exact (by decide : 59 ≠ 8719) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 hp59 8719 hp8719 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9521) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9521 = (2 ^ 200) ^ 47 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 121 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp4817627 : 4817627 ∈ P := binary 4817627 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4817627 (by norm_num))
    have hp163 : 163 ∈ P := child 163 (by norm_num) (by decide) (outside (by decide)) 4817627 hp4817627 (by decide)
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 163 hp163 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9543) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9543 = (2 ^ 200) ^ 47 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 143 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp11661547 : 11661547 ∈ P := binary 11661547 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11661547 (by norm_num))
    have hp337 : 337 ∈ P := child 337 (by norm_num) (by decide) (outside (by decide)) 11661547 hp11661547 (by decide)
    exact square 13 (by norm_num) (by decide) (outside (by decide)) 337 hp337 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9549) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9549 = (2 ^ 200) ^ 47 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 149 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp19 : 19 ∈ P := binary 19 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19 (by norm_num))
    have hp783019 : 783019 ∈ P := binary 783019 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 783019 (by norm_num))
    exact (by decide : 19 ≠ 783019) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 783019 hp783019 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9587) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9587 = (2 ^ 200) ^ 47 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 47 * 2 ^ 187 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2070793 : 2070793 ∈ P := binary 2070793 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2070793 (by norm_num))
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 2070793 hp2070793 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9611) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9611 = (2 ^ 200) ^ 48 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 11 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp57667 : 57667 ∈ P := binary 57667 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 57667 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 57667 hp57667 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk11 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({9623, 9631, 9643, 9649, 9667, 9677, 9687, 9689, 9753, 9755, 9769, 9781, 9783, 9787, 9841, 9857, 9923, 9965, 9977, 9981} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9623) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9623 = (2 ^ 200) ^ 48 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 23 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2367259 : 2367259 ∈ P := binary 2367259 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2367259 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 2367259) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 2367259 hp2367259 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9631) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9631 = (2 ^ 200) ^ 48 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 31 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1309817 : 1309817 ∈ P := binary 1309817 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1309817 (by norm_num))
    have hp199 : 199 ∈ P := child 199 (by norm_num) (by decide) (outside (by decide)) 1309817 hp1309817 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 199 hp199 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9643) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9643 = (2 ^ 200) ^ 48 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 43 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2082889 : 2082889 ∈ P := binary 2082889 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2082889 (by norm_num))
    have hp6719 : 6719 ∈ P := child 6719 (by norm_num) (by decide) (outside (by decide)) 2082889 hp2082889 (by decide)
    exact (by decide : 6719 ≠ 2082889) (unique 5 (by norm_num) (by decide) (outside (by decide)) 6719 hp6719 2082889 hp2082889 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9649) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9649 = (2 ^ 200) ^ 48 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 49 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4033283 : 4033283 ∈ P := binary 4033283 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4033283 (by norm_num))
    exact square 17 (by norm_num) (by decide) (outside (by decide)) 4033283 hp4033283 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9667) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9667 = (2 ^ 200) ^ 48 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 67 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1160041 : 1160041 ∈ P := binary 1160041 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1160041 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 1160041 hp1160041 (by decide)
    have hp44617 : 44617 ∈ P := child 44617 (by norm_num) (by decide) (outside (by decide)) 1160041 hp1160041 (by decide)
    exact (by decide : 13 ≠ 44617) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 44617 hp44617 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9677) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9677 = (2 ^ 200) ^ 48 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 77 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp77417 : 77417 ∈ P := binary 77417 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 77417 (by norm_num))
    exact (by decide : 67 ≠ 77417) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 77417 hp77417 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9687) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9687 = (2 ^ 200) ^ 48 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 87 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3777931 : 3777931 ∈ P := binary 3777931 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3777931 (by norm_num))
    have hp587 : 587 ∈ P := child 587 (by norm_num) (by decide) (outside (by decide)) 3777931 hp3777931 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 587 hp587 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9689) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9689 = (2 ^ 200) ^ 48 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 89 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp19379 : 19379 ∈ P := binary 19379 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19379 (by norm_num))
    exact (by decide : 67 ≠ 19379) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 19379 hp19379 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9753) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9753 = (2 ^ 200) ^ 48 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 153 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp19507 : 19507 ∈ P := binary 19507 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19507 (by norm_num))
    have hp4877 : 4877 ∈ P := child 4877 (by norm_num) (by decide) (outside (by decide)) 19507 hp19507 (by decide)
    have hp271 : 271 ∈ P := child 271 (by norm_num) (by decide) (outside (by decide)) 4877 hp4877 (by decide)
    exact (by decide : 67 ≠ 271) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 271 hp271 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9755) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9755 = (2 ^ 200) ^ 48 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 155 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp78041 : 78041 ∈ P := binary 78041 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 78041 (by norm_num))
    have hp13007 : 13007 ∈ P := child 13007 (by norm_num) (by decide) (outside (by decide)) 78041 hp78041 (by decide)
    have hp271 : 271 ∈ P := child 271 (by norm_num) (by decide) (outside (by decide)) 13007 hp13007 (by decide)
    exact (by decide : 67 ≠ 271) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 271 hp271 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9769) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9769 = (2 ^ 200) ^ 48 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 169 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp410299 : 410299 ∈ P := binary 410299 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 410299 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 410299 hp410299 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9781) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9781 = (2 ^ 200) ^ 48 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 181 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp2347441 : 2347441 ∈ P := binary 2347441 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2347441 (by norm_num))
    have hp101 : 101 ∈ P := child 101 (by norm_num) (by decide) (outside (by decide)) 2347441 hp2347441 (by decide)
    exact (by decide : 67 ≠ 101) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 101 hp101 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9783) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9783 = (2 ^ 200) ^ 48 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp136963 : 136963 ∈ P := binary 136963 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 136963 (by norm_num))
    have hp97 : 97 ∈ P := child 97 (by norm_num) (by decide) (outside (by decide)) 136963 hp136963 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 hp97 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9787) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9787 = (2 ^ 200) ^ 48 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 48 * 2 ^ 187 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp919979 : 919979 ∈ P := binary 919979 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 919979 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 919979 hp919979 (by decide)
    exact (by decide : 19 ≠ 919979) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 919979 hp919979 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9841) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9841 = (2 ^ 200) ^ 49 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 49 * 2 ^ 41 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4408769 : 4408769 ∈ P := binary 4408769 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4408769 (by norm_num))
    have hp179 : 179 ∈ P := child 179 (by norm_num) (by decide) (outside (by decide)) 4408769 hp4408769 (by decide)
    exact (by decide : 179 ≠ 4408769) (unique 5 (by norm_num) (by decide) (outside (by decide)) 179 hp179 4408769 hp4408769 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9857) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9857 = (2 ^ 200) ^ 49 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 49 * 2 ^ 57 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp946273 : 946273 ∈ P := binary 946273 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 946273 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 946273) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 946273 hp946273 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9923) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9923 = (2 ^ 200) ^ 49 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 49 * 2 ^ 123 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp138923 : 138923 ∈ P := binary 138923 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 138923 (by norm_num))
    exact (by decide : 67 ≠ 138923) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 138923 hp138923 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9965) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9965 = (2 ^ 200) ^ 49 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 49 * 2 ^ 165 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3109081 : 3109081 ∈ P := binary 3109081 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3109081 (by norm_num))
    have hp113 : 113 ∈ P := child 113 (by norm_num) (by decide) (outside (by decide)) 3109081 hp3109081 (by decide)
    have hp13757 : 13757 ∈ P := child 13757 (by norm_num) (by decide) (outside (by decide)) 3109081 hp3109081 (by decide)
    have hp2293 : 2293 ∈ P := child 2293 (by norm_num) (by decide) (outside (by decide)) 13757 hp13757 (by decide)
    have hp37 : 37 ∈ P := child 37 (by norm_num) (by decide) (outside (by decide)) 2293 hp2293 (by decide)
    exact (by decide : 37 ≠ 113) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 hp37 113 hp113 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9977) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9977 = (2 ^ 200) ^ 49 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 49 * 2 ^ 177 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp79817 : 79817 ∈ P := binary 79817 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 79817 (by norm_num))
    have hp251 : 251 ∈ P := child 251 (by norm_num) (by decide) (outside (by decide)) 79817 hp79817 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 251) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 251 hp251 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9981) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9981 = (2 ^ 200) ^ 49 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 49 * 2 ^ 181 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp19963 : 19963 ∈ P := binary 19963 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19963 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 19963) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 19963 hp19963 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk12 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({9995, 10003, 10015, 10029, 10053, 10061, 10079, 10133, 10161, 10169, 10195, 10221, 10247, 10253, 10259, 10265, 10271, 10299, 10301, 10357} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9995) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 9995 = (2 ^ 200) ^ 49 * 2 ^ 195 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 49 * 2 ^ 195 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp59971 : 59971 ∈ P := binary 59971 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 59971 (by norm_num))
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 59971 hp59971 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10003) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10003 = (2 ^ 200) ^ 50 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 3 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp160049 : 160049 ∈ P := binary 160049 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 160049 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 160049 hp160049 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10015) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10015 = (2 ^ 200) ^ 50 * 2 ^ 15 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 15 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp781171 : 781171 ∈ P := binary 781171 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 781171 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 781171) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 781171 hp781171 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10029) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10029 = (2 ^ 200) ^ 50 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 29 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp100291 : 100291 ∈ P := binary 100291 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 100291 (by norm_num))
    have hp25073 : 25073 ∈ P := child 25073 (by norm_num) (by decide) (outside (by decide)) 100291 hp100291 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 25073) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 25073 hp25073 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10053) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10053 = (2 ^ 200) ^ 50 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp20107 : 20107 ∈ P := binary 20107 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 20107 (by norm_num))
    have hp9892153 : 9892153 ∈ P := binary 9892153 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 9892153 (by norm_num))
    have hp307 : 307 ∈ P := child 307 (by norm_num) (by decide) (outside (by decide)) 9892153 hp9892153 (by decide)
    exact (by decide : 307 ≠ 20107) (unique 11 (by norm_num) (by decide) (outside (by decide)) 307 hp307 20107 hp20107 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10061) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10061 = (2 ^ 200) ^ 50 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 61 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp20123 : 20123 ∈ P := binary 20123 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 20123 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 20123 hp20123 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10079) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10079 = (2 ^ 200) ^ 50 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 79 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1693273 : 1693273 ∈ P := binary 1693273 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1693273 (by norm_num))
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 1693273 hp1693273 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10133) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10133 = (2 ^ 200) ^ 50 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 133 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp729577 : 729577 ∈ P := binary 729577 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 729577 (by norm_num))
    have hp1607 : 1607 ∈ P := child 1607 (by norm_num) (by decide) (outside (by decide)) 729577 hp729577 (by decide)
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 1607 hp1607 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10161) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10161 = (2 ^ 200) ^ 50 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 161 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp20323 : 20323 ∈ P := binary 20323 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 20323 (by norm_num))
    have hp5081 : 5081 ∈ P := child 5081 (by norm_num) (by decide) (outside (by decide)) 20323 hp20323 (by decide)
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 5081 hp5081 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10169) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10169 = (2 ^ 200) ^ 50 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 169 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1403323 : 1403323 ∈ P := binary 1403323 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1403323 (by norm_num))
    have hp26987 : 26987 ∈ P := child 26987 (by norm_num) (by decide) (outside (by decide)) 1403323 hp1403323 (by decide)
    exact (by decide : 26987 ≠ 1403323) (unique 13 (by norm_num) (by decide) (outside (by decide)) 26987 hp26987 1403323 hp1403323 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10195) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10195 = (2 ^ 200) ^ 50 * 2 ^ 195 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 50 * 2 ^ 195 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp224291 : 224291 ∈ P := binary 224291 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 224291 (by norm_num))
    have hp18691 : 18691 ∈ P := child 18691 (by norm_num) (by decide) (outside (by decide)) 224291 hp224291 (by decide)
    have hp4673 : 4673 ∈ P := child 4673 (by norm_num) (by decide) (outside (by decide)) 18691 hp18691 (by decide)
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 4673 hp4673 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10221) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10221 = (2 ^ 200) ^ 51 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 21 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp7815659 : 7815659 ∈ P := binary 7815659 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 7815659 (by norm_num))
    have hp81769 : 81769 ∈ P := binary 81769 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 81769 (by norm_num))
    exact (by decide : 81769 ≠ 7815659) (unique 5 (by norm_num) (by decide) (outside (by decide)) 81769 hp81769 7815659 hp7815659 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10247) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10247 = (2 ^ 200) ^ 51 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 47 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1721497 : 1721497 ∈ P := binary 1721497 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1721497 (by norm_num))
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 1721497 hp1721497 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10253) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10253 = (2 ^ 200) ^ 51 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp20507 : 20507 ∈ P := binary 20507 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 20507 (by norm_num))
    have hp1709 : 1709 ∈ P := child 1709 (by norm_num) (by decide) (outside (by decide)) 20507 hp20507 (by decide)
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 1709 hp1709 (by decide)
    exact (by decide : 19 ≠ 1709) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 1709 hp1709 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10259) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10259 = (2 ^ 200) ^ 51 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 59 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp82073 : 82073 ∈ P := binary 82073 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 82073 (by norm_num))
    have hp13679 : 13679 ∈ P := child 13679 (by norm_num) (by decide) (outside (by decide)) 82073 hp82073 (by decide)
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 13679 hp13679 (by decide)
    exact (by decide : 19 ≠ 13679) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 13679 hp13679 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10265) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10265 = (2 ^ 200) ^ 51 * 2 ^ 65 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 65 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp266891 : 266891 ∈ P := binary 266891 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 266891 (by norm_num))
    have hp967 : 967 ∈ P := child 967 (by norm_num) (by decide) (outside (by decide)) 266891 hp266891 (by decide)
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 967 hp967 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10271) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10271 = (2 ^ 200) ^ 51 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 71 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp61627 : 61627 ∈ P := binary 61627 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 61627 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 61627) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 61627 hp61627 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10299) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10299 = (2 ^ 200) ^ 51 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 99 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp82393 : 82393 ∈ P := binary 82393 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 82393 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 82393 hp82393 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10301) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10301 = (2 ^ 200) ^ 51 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 101 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3461137 : 3461137 ∈ P := binary 3461137 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3461137 (by norm_num))
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 3461137 hp3461137 (by decide)
    have hp42209 : 42209 ∈ P := child 42209 (by norm_num) (by decide) (outside (by decide)) 3461137 hp3461137 (by decide)
    exact (by decide : 41 ≠ 42209) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 42209 hp42209 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10357) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10357 = (2 ^ 200) ^ 51 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 157 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp248569 : 248569 ∈ P := binary 248569 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 248569 (by norm_num))
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 248569 hp248569 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk13 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({10391, 10401, 10407, 10427, 10483, 10497, 10529, 10555, 10567, 10581, 10589, 10607, 10651, 10663, 10683, 10685, 10709, 10733, 10781, 10805} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10391) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10391 = (2 ^ 200) ^ 51 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 51 * 2 ^ 191 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp62347 : 62347 ∈ P := binary 62347 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 62347 (by norm_num))
    have hp109 : 109 ∈ P := child 109 (by norm_num) (by decide) (outside (by decide)) 62347 hp62347 (by decide)
    exact (by decide : 109 ≠ 62347) (unique 11 (by norm_num) (by decide) (outside (by decide)) 109 hp109 62347 hp62347 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10401) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10401 = (2 ^ 200) ^ 52 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 1 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp5429323 : 5429323 ∈ P := binary 5429323 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5429323 (by norm_num))
    exact (by decide : 67 ≠ 5429323) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 5429323 hp5429323 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10407) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10407 = (2 ^ 200) ^ 52 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 7 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4662337 : 4662337 ∈ P := binary 4662337 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4662337 (by norm_num))
    have hp139 : 139 ∈ P := child 139 (by norm_num) (by decide) (outside (by decide)) 4662337 hp4662337 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 139) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 139 hp139 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10427) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10427 = (2 ^ 200) ^ 52 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 27 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp62563 : 62563 ∈ P := binary 62563 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 62563 (by norm_num))
    have hp15641 : 15641 ∈ P := child 15641 (by norm_num) (by decide) (outside (by decide)) 62563 hp62563 (by decide)
    have hp83417 : 83417 ∈ P := binary 83417 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 83417 (by norm_num))
    have hp13903 : 13903 ∈ P := child 13903 (by norm_num) (by decide) (outside (by decide)) 83417 hp83417 (by decide)
    exact (by decide : 13903 ≠ 15641) (unique 11 (by norm_num) (by decide) (outside (by decide)) 13903 hp13903 15641 hp15641 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10483) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10483 = (2 ^ 200) ^ 52 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 83 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp167729 : 167729 ∈ P := binary 167729 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 167729 (by norm_num))
    have hp683 : 683 ∈ P := binary 683 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 683 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 683 hp683 (by decide)
    exact (by decide : 19 ≠ 167729) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 167729 hp167729 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10497) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10497 = (2 ^ 200) ^ 52 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 97 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp167953 : 167953 ∈ P := binary 167953 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 167953 (by norm_num))
    have hp1063 : 1063 ∈ P := child 1063 (by norm_num) (by decide) (outside (by decide)) 167953 hp167953 (by decide)
    have hp7977721 : 7977721 ∈ P := binary 7977721 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 7977721 (by norm_num))
    have hp23057 : 23057 ∈ P := child 23057 (by norm_num) (by decide) (outside (by decide)) 7977721 hp7977721 (by decide)
    exact (by decide : 1063 ≠ 23057) (unique 7 (by norm_num) (by decide) (outside (by decide)) 1063 hp1063 23057 hp23057 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10529) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10529 = (2 ^ 200) ^ 52 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 129 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp21059 : 21059 ∈ P := binary 21059 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 21059 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 21059 hp21059 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10555) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10555 = (2 ^ 200) ^ 52 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 155 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp253321 : 253321 ∈ P := binary 253321 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 253321 (by norm_num))
    have hp5507 : 5507 ∈ P := child 5507 (by norm_num) (by decide) (outside (by decide)) 253321 hp253321 (by decide)
    exact (by decide : 67 ≠ 5507) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 5507 hp5507 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10567) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10567 = (2 ^ 200) ^ 52 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 167 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5072161 : 5072161 ∈ P := binary 5072161 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5072161 (by norm_num))
    have hp433 : 433 ∈ P := child 433 (by norm_num) (by decide) (outside (by decide)) 5072161 hp5072161 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 433) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 433 hp433 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10581) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10581 = (2 ^ 200) ^ 52 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 181 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp84649 : 84649 ∈ P := binary 84649 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 84649 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 84649 hp84649 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10589) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10589 = (2 ^ 200) ^ 52 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 52 * 2 ^ 189 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp21179 : 21179 ∈ P := binary 21179 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 21179 (by norm_num))
    have hp353 : 353 ∈ P := child 353 (by norm_num) (by decide) (outside (by decide)) 21179 hp21179 (by decide)
    have hp59 : 59 ∈ P := child 59 (by norm_num) (by decide) (outside (by decide)) 353 hp353 (by decide)
    exact (by decide : 59 ≠ 21179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 hp59 21179 hp21179 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10607) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10607 = (2 ^ 200) ^ 53 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 53 * 2 ^ 7 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp84857 : 84857 ∈ P := binary 84857 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 84857 (by norm_num))
    have hp14143 : 14143 ∈ P := child 14143 (by norm_num) (by decide) (outside (by decide)) 84857 hp84857 (by decide)
    exact (by decide : 67 ≠ 14143) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 14143 hp14143 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10651) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10651 = (2 ^ 200) ^ 53 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 53 * 2 ^ 51 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3387019 : 3387019 ∈ P := binary 3387019 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3387019 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 3387019 hp3387019 (by decide)
    exact (by decide : 13 ≠ 3387019) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 3387019 hp3387019 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10663) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10663 = (2 ^ 200) ^ 53 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 53 * 2 ^ 63 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp746411 : 746411 ∈ P := binary 746411 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 746411 (by norm_num))
    have hp62201 : 62201 ∈ P := child 62201 (by norm_num) (by decide) (outside (by decide)) 746411 hp746411 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 62201) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 62201 hp62201 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10683) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10683 = (2 ^ 200) ^ 53 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 53 * 2 ^ 83 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp19 : 19 ∈ P := binary 19 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19 (by norm_num))
    have hp7435369 : 7435369 ∈ P := binary 7435369 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 7435369 (by norm_num))
    exact (by decide : 19 ≠ 7435369) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 7435369 hp7435369 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10685) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10685 = (2 ^ 200) ^ 53 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 53 * 2 ^ 85 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp256441 : 256441 ∈ P := binary 256441 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 256441 (by norm_num))
    have hp128221 : 128221 ∈ P := child 128221 (by norm_num) (by decide) (outside (by decide)) 256441 hp256441 (by decide)
    have hp1051 : 1051 ∈ P := child 1051 (by norm_num) (by decide) (outside (by decide)) 128221 hp128221 (by decide)
    have hp263 : 263 ∈ P := child 263 (by norm_num) (by decide) (outside (by decide)) 1051 hp1051 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 263 hp263 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10709) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10709 = (2 ^ 200) ^ 53 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 53 * 2 ^ 109 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp21419 : 21419 ∈ P := binary 21419 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 21419 (by norm_num))
    exact (by decide : 67 ≠ 21419) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 21419 hp21419 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10733) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10733 = (2 ^ 200) ^ 53 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 53 * 2 ^ 133 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp21467 : 21467 ∈ P := binary 21467 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 21467 (by norm_num))
    have hp1789 : 1789 ∈ P := child 1789 (by norm_num) (by decide) (outside (by decide)) 21467 hp21467 (by decide)
    have hp536651 : 536651 ∈ P := binary 536651 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 536651 (by norm_num))
    have hp4969 : 4969 ∈ P := child 4969 (by norm_num) (by decide) (outside (by decide)) 536651 hp536651 (by decide)
    exact (by decide : 1789 ≠ 4969) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1789 hp1789 4969 hp4969 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10781) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10781 = (2 ^ 200) ^ 53 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 53 * 2 ^ 181 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp21563 : 21563 ∈ P := binary 21563 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 21563 (by norm_num))
    have hp599 : 599 ∈ P := child 599 (by norm_num) (by decide) (outside (by decide)) 21563 hp21563 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 599 hp599 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10805) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10805 = (2 ^ 200) ^ 54 * 2 ^ 5 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 5 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp21611 : 21611 ∈ P := binary 21611 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 21611 (by norm_num))
    have hp1801 : 1801 ∈ P := child 1801 (by norm_num) (by decide) (outside (by decide)) 21611 hp21611 (by decide)
    exact (by decide : 67 ≠ 1801) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 1801 hp1801 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk14 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({10809, 10813, 10821, 10831, 10839, 10843, 10851, 10853, 10861, 10869, 10871, 10889, 10903, 10911, 10937, 10949, 10957, 10979, 10987, 11003} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10809) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10809 = (2 ^ 200) ^ 54 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 9 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1924003 : 1924003 ∈ P := binary 1924003 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1924003 (by norm_num))
    have hp481001 : 481001 ∈ P := child 481001 (by norm_num) (by decide) (outside (by decide)) 1924003 hp1924003 (by decide)
    have hp80167 : 80167 ∈ P := child 80167 (by norm_num) (by decide) (outside (by decide)) 481001 hp481001 (by decide)
    have hp911 : 911 ∈ P := child 911 (by norm_num) (by decide) (outside (by decide)) 80167 hp80167 (by decide)
    exact sepBinary 19 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19 (by norm_num)) 911 hp911 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10813) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10813 = (2 ^ 200) ^ 54 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 13 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp683 : 683 ∈ P := binary 683 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 683 (by norm_num))
    have hp886667 : 886667 ∈ P := binary 886667 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 886667 (by norm_num))
    have hp37 : 37 ∈ P := child 37 (by norm_num) (by decide) (outside (by decide)) 886667 hp886667 (by decide)
    exact (by decide : 37 ≠ 683) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 hp37 683 hp683 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10821) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10821 = (2 ^ 200) ^ 54 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 21 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp173137 : 173137 ∈ P := binary 173137 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 173137 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    exact (by decide : 331 ≠ 173137) (unique 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 173137 hp173137 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10831) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10831 = (2 ^ 200) ^ 54 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 31 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp9617929 : 9617929 ∈ P := binary 9617929 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 9617929 (by norm_num))
    have hp137399 : 137399 ∈ P := child 137399 (by norm_num) (by decide) (outside (by decide)) 9617929 hp9617929 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 137399 hp137399 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10839) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10839 = (2 ^ 200) ^ 54 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 39 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp758731 : 758731 ∈ P := binary 758731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 758731 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 758731 hp758731 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10843) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10843 = (2 ^ 200) ^ 54 * 2 ^ 43 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 43 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43 : 43 ∈ P := binary 43 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43 (by norm_num))
    have hp4142027 : 4142027 ∈ P := binary 4142027 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4142027 (by norm_num))
    exact (by decide : 43 ≠ 4142027) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 4142027 hp4142027 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10851) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10851 = (2 ^ 200) ^ 54 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 51 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp173617 : 173617 ∈ P := binary 173617 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 173617 (by norm_num))
    have hp1847 : 1847 ∈ P := child 1847 (by norm_num) (by decide) (outside (by decide)) 173617 hp173617 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 1847) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 1847 hp1847 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10853) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10853 = (2 ^ 200) ^ 54 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1562833 : 1562833 ∈ P := binary 1562833 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1562833 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 1562833 hp1562833 (by decide)
    exact (by decide : 13 ≠ 1562833) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 1562833 hp1562833 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10861) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10861 = (2 ^ 200) ^ 54 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 61 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp173777 : 173777 ∈ P := binary 173777 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 173777 (by norm_num))
    have hp2633 : 2633 ∈ P := child 2633 (by norm_num) (by decide) (outside (by decide)) 173777 hp173777 (by decide)
    have hp439 : 439 ∈ P := child 439 (by norm_num) (by decide) (outside (by decide)) 2633 hp2633 (by decide)
    exact (by decide : 439 ≠ 173777) (unique 11 (by norm_num) (by decide) (outside (by decide)) 439 hp439 173777 hp173777 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10869) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10869 = (2 ^ 200) ^ 54 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 69 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp21739 : 21739 ∈ P := binary 21739 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 21739 (by norm_num))
    have hp1652089 : 1652089 ∈ P := binary 1652089 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1652089 (by norm_num))
    exact (by decide : 21739 ≠ 1652089) (unique 5 (by norm_num) (by decide) (outside (by decide)) 21739 hp21739 1652089 hp1652089 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10871) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10871 = (2 ^ 200) ^ 54 * 2 ^ 71 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 71 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp8348929 : 8348929 ∈ P := binary 8348929 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 8348929 (by norm_num))
    have hp834893 : 834893 ∈ P := child 834893 (by norm_num) (by decide) (outside (by decide)) 8348929 hp8348929 (by decide)
    have hp15461 : 15461 ∈ P := child 15461 (by norm_num) (by decide) (outside (by decide)) 834893 hp834893 (by decide)
    have hp859 : 859 ∈ P := child 859 (by norm_num) (by decide) (outside (by decide)) 15461 hp15461 (by decide)
    exact (by decide : 859 ≠ 8348929) (unique 5 (by norm_num) (by decide) (outside (by decide)) 859 hp859 8348929 hp8348929 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10889) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10889 = (2 ^ 200) ^ 54 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 89 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1241347 : 1241347 ∈ P := binary 1241347 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1241347 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    exact (by decide : 331 ≠ 1241347) (unique 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 1241347 hp1241347 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10903) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10903 = (2 ^ 200) ^ 54 * 2 ^ 103 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 103 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp65419 : 65419 ∈ P := binary 65419 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 65419 (by norm_num))
    have hp3271 : 3271 ∈ P := child 3271 (by norm_num) (by decide) (outside (by decide)) 65419 hp65419 (by decide)
    have hp409 : 409 ∈ P := child 409 (by norm_num) (by decide) (outside (by decide)) 3271 hp3271 (by decide)
    exact (by decide : 409 ≠ 65419) (unique 5 (by norm_num) (by decide) (outside (by decide)) 409 hp409 65419 hp65419 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10911) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10911 = (2 ^ 200) ^ 54 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 111 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp240043 : 240043 ∈ P := binary 240043 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 240043 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 240043) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 240043 hp240043 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10937) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10937 = (2 ^ 200) ^ 54 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 137 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp262489 : 262489 ∈ P := binary 262489 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 262489 (by norm_num))
    have hp26249 : 26249 ∈ P := child 26249 (by norm_num) (by decide) (outside (by decide)) 262489 hp262489 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 26249 hp26249 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10949) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10949 = (2 ^ 200) ^ 54 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 149 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1861331 : 1861331 ∈ P := binary 1861331 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1861331 (by norm_num))
    have hp59 : 59 ∈ P := child 59 (by norm_num) (by decide) (outside (by decide)) 1861331 hp1861331 (by decide)
    have hp239 : 239 ∈ P := child 239 (by norm_num) (by decide) (outside (by decide)) 1861331 hp1861331 (by decide)
    exact (by decide : 59 ≠ 239) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 hp59 239 hp239 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10957) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10957 = (2 ^ 200) ^ 54 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 157 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp438281 : 438281 ∈ P := binary 438281 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 438281 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 438281 hp438281 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10979) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10979 = (2 ^ 200) ^ 54 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 179 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2964331 : 2964331 ∈ P := binary 2964331 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2964331 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 2964331) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 2964331 hp2964331 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10987) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 10987 = (2 ^ 200) ^ 54 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 54 * 2 ^ 187 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp703169 : 703169 ∈ P := binary 703169 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 703169 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 703169 hp703169 (by decide)
    have hp601 : 601 ∈ P := child 601 (by norm_num) (by decide) (outside (by decide)) 703169 hp703169 (by decide)
    exact (by decide : 13 ≠ 601) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 601 hp601 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11003) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11003 = (2 ^ 200) ^ 55 * 2 ^ 3 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 3 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp2442667 : 2442667 ∈ P := binary 2442667 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2442667 (by norm_num))
    have hp610667 : 610667 ∈ P := child 610667 (by norm_num) (by decide) (outside (by decide)) 2442667 hp2442667 (by decide)
    have hp16963 : 16963 ∈ P := child 16963 (by norm_num) (by decide) (outside (by decide)) 610667 hp610667 (by decide)
    have hp4241 : 4241 ∈ P := child 4241 (by norm_num) (by decide) (outside (by decide)) 16963 hp16963 (by decide)
    exact (by decide : 83 ≠ 4241) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 4241 hp4241 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk15 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({11027, 11057, 11065, 11087, 11093, 11141, 11159, 11161, 11199, 11207, 11219, 11255, 11257, 11273, 11287, 11301, 11311, 11317, 11321, 11335} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11027) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11027 = (2 ^ 200) ^ 55 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 27 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp1058593 : 1058593 ∈ P := binary 1058593 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1058593 (by norm_num))
    have hp8677 : 8677 ∈ P := child 8677 (by norm_num) (by decide) (outside (by decide)) 1058593 hp1058593 (by decide)
    have hp4339 : 4339 ∈ P := child 4339 (by norm_num) (by decide) (outside (by decide)) 8677 hp8677 (by decide)
    exact (by decide : 83 ≠ 4339) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 4339 hp4339 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11057) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11057 = (2 ^ 200) ^ 55 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 57 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp8580233 : 8580233 ∈ P := binary 8580233 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 8580233 (by norm_num))
    have hp11167571 : 11167571 ∈ P := binary 11167571 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11167571 (by norm_num))
    exact (by decide : 8580233 ≠ 11167571) (unique 13 (by norm_num) (by decide) (outside (by decide)) 8580233 hp8580233 11167571 hp11167571 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11065) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11065 = (2 ^ 200) ^ 55 * 2 ^ 65 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 65 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp531121 : 531121 ∈ P := binary 531121 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 531121 (by norm_num))
    have hp265561 : 265561 ∈ P := child 265561 (by norm_num) (by decide) (outside (by decide)) 531121 hp531121 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 265561 hp265561 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11087) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11087 = (2 ^ 200) ^ 55 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 87 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp1396963 : 1396963 ∈ P := binary 1396963 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1396963 (by norm_num))
    have hp349241 : 349241 ∈ P := child 349241 (by norm_num) (by decide) (outside (by decide)) 1396963 hp1396963 (by decide)
    have hp58207 : 58207 ∈ P := child 58207 (by norm_num) (by decide) (outside (by decide)) 349241 hp349241 (by decide)
    exact (by decide : 67 ≠ 58207) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 58207 hp58207 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11093) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11093 = (2 ^ 200) ^ 55 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 93 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp798697 : 798697 ∈ P := binary 798697 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 798697 (by norm_num))
    have hp97 : 97 ∈ P := child 97 (by norm_num) (by decide) (outside (by decide)) 798697 hp798697 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 hp97 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11141) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11141 = (2 ^ 200) ^ 55 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 141 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp22283 : 22283 ∈ P := binary 22283 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 22283 (by norm_num))
    have hp619 : 619 ∈ P := child 619 (by norm_num) (by decide) (outside (by decide)) 22283 hp22283 (by decide)
    have hp2731 : 2731 ∈ P := binary 2731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2731 (by norm_num))
    have hp683 : 683 ∈ P := child 683 (by norm_num) (by decide) (outside (by decide)) 2731 hp2731 (by decide)
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 683 hp683 (by decide)
    exact (by decide : 19 ≠ 619) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 619 hp619 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11159) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11159 = (2 ^ 200) ^ 55 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 159 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2209483 : 2209483 ∈ P := binary 2209483 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2209483 (by norm_num))
    have hp223 : 223 ∈ P := child 223 (by norm_num) (by decide) (outside (by decide)) 2209483 hp2209483 (by decide)
    have hp2477 : 2477 ∈ P := child 2477 (by norm_num) (by decide) (outside (by decide)) 2209483 hp2209483 (by decide)
    exact (by decide : 223 ≠ 2477) (unique 7 (by norm_num) (by decide) (outside (by decide)) 223 hp223 2477 hp2477 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11161) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11161 = (2 ^ 200) ^ 55 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 161 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp446441 : 446441 ∈ P := binary 446441 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 446441 (by norm_num))
    have hp2011 : 2011 ∈ P := child 2011 (by norm_num) (by decide) (outside (by decide)) 446441 hp446441 (by decide)
    have hp503 : 503 ∈ P := child 503 (by norm_num) (by decide) (outside (by decide)) 2011 hp2011 (by decide)
    exact (by decide : 83 ≠ 503) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 503 hp503 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11199) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11199 = (2 ^ 200) ^ 55 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 55 * 2 ^ 199 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp425563 : 425563 ∈ P := binary 425563 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 425563 (by norm_num))
    have hp106391 : 106391 ∈ P := child 106391 (by norm_num) (by decide) (outside (by decide)) 425563 hp425563 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 106391 hp106391 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11207) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11207 = (2 ^ 200) ^ 56 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 7 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp89657 : 89657 ∈ P := binary 89657 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 89657 (by norm_num))
    exact (by decide : 67 ≠ 89657) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 89657 hp89657 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11219) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11219 = (2 ^ 200) ^ 56 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 19 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp269257 : 269257 ∈ P := binary 269257 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 269257 (by norm_num))
    have hp12239 : 12239 ∈ P := child 12239 (by norm_num) (by decide) (outside (by decide)) 269257 hp269257 (by decide)
    exact (by decide : 67 ≠ 12239) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 12239 hp12239 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11255) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11255 = (2 ^ 200) ^ 56 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 55 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67531 : 67531 ∈ P := binary 67531 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 67531 (by norm_num))
    have hp16883 : 16883 ∈ P := child 16883 (by norm_num) (by decide) (outside (by decide)) 67531 hp67531 (by decide)
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 16883 hp16883 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11257) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11257 = (2 ^ 200) ^ 56 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 57 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp9635993 : 9635993 ∈ P := binary 9635993 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 9635993 (by norm_num))
    have hp535333 : 535333 ∈ P := child 535333 (by norm_num) (by decide) (outside (by decide)) 9635993 hp9635993 (by decide)
    have hp267667 : 267667 ∈ P := child 267667 (by norm_num) (by decide) (outside (by decide)) 535333 hp535333 (by decide)
    have hp1097 : 1097 ∈ P := child 1097 (by norm_num) (by decide) (outside (by decide)) 267667 hp267667 (by decide)
    exact (by decide : 1097 ≠ 267667) (unique 61 (by norm_num) (by decide) (outside (by decide)) 1097 hp1097 267667 hp267667 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11273) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11273 = (2 ^ 200) ^ 56 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 73 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp293099 : 293099 ∈ P := binary 293099 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 293099 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 293099 hp293099 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11287) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11287 = (2 ^ 200) ^ 56 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 87 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp67723 : 67723 ∈ P := binary 67723 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 67723 (by norm_num))
    have hp16931 : 16931 ∈ P := child 16931 (by norm_num) (by decide) (outside (by decide)) 67723 hp67723 (by decide)
    exact (by decide : 67 ≠ 16931) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 16931 hp16931 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11301) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11301 = (2 ^ 200) ^ 56 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 101 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2463619 : 2463619 ∈ P := binary 2463619 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2463619 (by norm_num))
    have hp199 : 199 ∈ P := child 199 (by norm_num) (by decide) (outside (by decide)) 2463619 hp2463619 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 199 hp199 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11311) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11311 = (2 ^ 200) ^ 56 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 111 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3981473 : 3981473 ∈ P := binary 3981473 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3981473 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 3981473) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 3981473 hp3981473 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11317) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11317 = (2 ^ 200) ^ 56 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 117 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp1086433 : 1086433 ∈ P := binary 1086433 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1086433 (by norm_num))
    have hp543217 : 543217 ∈ P := child 543217 (by norm_num) (by decide) (outside (by decide)) 1086433 hp1086433 (by decide)
    exact (by decide : 67 ≠ 543217) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 543217 hp543217 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11321) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11321 = (2 ^ 200) ^ 56 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 121 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp22643 : 22643 ∈ P := binary 22643 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 22643 (by norm_num))
    exact (by decide : 67 ≠ 22643) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 22643 hp22643 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11335) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11335 = (2 ^ 200) ^ 56 * 2 ^ 135 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 135 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp181361 : 181361 ∈ P := binary 181361 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 181361 (by norm_num))
    have hp167 : 167 ∈ P := child 167 (by norm_num) (by decide) (outside (by decide)) 181361 hp181361 (by decide)
    have hp181 : 181 ∈ P := child 181 (by norm_num) (by decide) (outside (by decide)) 181361 hp181361 (by decide)
    exact (by decide : 167 ≠ 181) (unique 7 (by norm_num) (by decide) (outside (by decide)) 167 hp167 181 hp181 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk16 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({11369, 11399, 11405, 11435, 11459, 11485, 11519, 11527, 11541, 11545, 11549, 11555, 11579, 11587, 11619, 11621, 11633, 11681, 11717, 11743} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11369) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11369 = (2 ^ 200) ^ 56 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 169 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp22739 : 22739 ∈ P := binary 22739 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 22739 (by norm_num))
    have hp1841779 : 1841779 ∈ P := binary 1841779 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1841779 (by norm_num))
    exact (by decide : 22739 ≠ 1841779) (unique 5 (by norm_num) (by decide) (outside (by decide)) 22739 hp22739 1841779 hp1841779 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11399) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11399 = (2 ^ 200) ^ 56 * 2 ^ 199 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 56 * 2 ^ 199 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp9461171 : 9461171 ∈ P := binary 9461171 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 9461171 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 9461171) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 9461171 hp9461171 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11405) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11405 = (2 ^ 200) ^ 57 * 2 ^ 5 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 5 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp95803 : 95803 ∈ P := binary 95803 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 95803 (by norm_num))
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 95803 hp95803 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 43 hp43 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11435) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11435 = (2 ^ 200) ^ 57 * 2 ^ 35 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 35 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp274441 : 274441 ∈ P := binary 274441 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 274441 (by norm_num))
    have hp19603 : 19603 ∈ P := child 19603 (by norm_num) (by decide) (outside (by decide)) 274441 hp274441 (by decide)
    exact square 13 (by norm_num) (by decide) (outside (by decide)) 19603 hp19603 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11459) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11459 = (2 ^ 200) ^ 57 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 59 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43 : 43 ∈ P := binary 43 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43 (by norm_num))
    have hp91673 : 91673 ∈ P := binary 91673 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 91673 (by norm_num))
    exact (by decide : 43 ≠ 91673) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 91673 hp91673 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11485) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11485 = (2 ^ 200) ^ 57 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 85 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp482371 : 482371 ∈ P := binary 482371 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 482371 (by norm_num))
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 482371 hp482371 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11519) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11519 = (2 ^ 200) ^ 57 * 2 ^ 119 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 119 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp898483 : 898483 ∈ P := binary 898483 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 898483 (by norm_num))
    exact (by decide : 67 ≠ 898483) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 898483 hp898483 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11527) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11527 = (2 ^ 200) ^ 57 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 127 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp737729 : 737729 ∈ P := binary 737729 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 737729 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 737729) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 737729 hp737729 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11541) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11541 = (2 ^ 200) ^ 57 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 141 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1938889 : 1938889 ∈ P := binary 1938889 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1938889 (by norm_num))
    have hp4729 : 4729 ∈ P := child 4729 (by norm_num) (by decide) (outside (by decide)) 1938889 hp1938889 (by decide)
    exact (by decide : 4729 ≠ 1938889) (unique 5 (by norm_num) (by decide) (outside (by decide)) 4729 hp4729 1938889 hp1938889 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11545) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11545 = (2 ^ 200) ^ 57 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 145 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp184721 : 184721 ∈ P := binary 184721 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 184721 (by norm_num))
    exact (by decide : 67 ≠ 184721) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 184721 hp184721 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11549) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11549 = (2 ^ 200) ^ 57 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 149 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp23099 : 23099 ∈ P := binary 23099 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 23099 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 23099 hp23099 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11555) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11555 = (2 ^ 200) ^ 57 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 155 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp161771 : 161771 ∈ P := binary 161771 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 161771 (by norm_num))
    exact (by decide : 67 ≠ 161771) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 161771 hp161771 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11579) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11579 = (2 ^ 200) ^ 57 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 179 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3496859 : 3496859 ∈ P := binary 3496859 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3496859 (by norm_num))
    have hp19427 : 19427 ∈ P := child 19427 (by norm_num) (by decide) (outside (by decide)) 3496859 hp3496859 (by decide)
    have hp1619 : 1619 ∈ P := child 1619 (by norm_num) (by decide) (outside (by decide)) 19427 hp19427 (by decide)
    exact (by decide : 1619 ≠ 3496859) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1619 hp1619 3496859 hp3496859 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11587) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11587 = (2 ^ 200) ^ 57 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 57 * 2 ^ 187 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp556177 : 556177 ∈ P := binary 556177 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 556177 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 556177) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 556177 hp556177 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11619) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11619 = (2 ^ 200) ^ 58 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 58 * 2 ^ 19 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp19 : 19 ∈ P := binary 19 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19 (by norm_num))
    have hp348571 : 348571 ∈ P := binary 348571 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 348571 (by norm_num))
    have hp59 : 59 ∈ P := child 59 (by norm_num) (by decide) (outside (by decide)) 348571 hp348571 (by decide)
    exact (by decide : 19 ≠ 59) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 59 hp59 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11621) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11621 = (2 ^ 200) ^ 58 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 58 * 2 ^ 21 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp209179 : 209179 ∈ P := binary 209179 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 209179 (by norm_num))
    have hp10459 : 10459 ∈ P := child 10459 (by norm_num) (by decide) (outside (by decide)) 209179 hp209179 (by decide)
    exact (by decide : 10459 ≠ 209179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 10459 hp10459 209179 hp209179 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11633) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11633 = (2 ^ 200) ^ 58 * 2 ^ 33 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 58 * 2 ^ 33 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp302459 : 302459 ∈ P := binary 302459 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 302459 (by norm_num))
    exact square 71 (by norm_num) (by decide) (outside (by decide)) 302459 hp302459 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11681) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11681 = (2 ^ 200) ^ 58 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 58 * 2 ^ 81 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp1962409 : 1962409 ∈ P := binary 1962409 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1962409 (by norm_num))
    have hp311 : 311 ∈ P := child 311 (by norm_num) (by decide) (outside (by decide)) 1962409 hp1962409 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 311 hp311 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11717) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11717 = (2 ^ 200) ^ 58 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 58 * 2 ^ 117 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp562417 : 562417 ∈ P := binary 562417 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 562417 (by norm_num))
    have hp179 : 179 ∈ P := child 179 (by norm_num) (by decide) (outside (by decide)) 562417 hp562417 (by decide)
    have hp656153 : 656153 ∈ P := binary 656153 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 656153 (by norm_num))
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 656153 hp656153 (by decide)
    exact (by decide : 29 ≠ 179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 179 hp179 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11743) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11743 = (2 ^ 200) ^ 58 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 58 * 2 ^ 143 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp70459 : 70459 ∈ P := binary 70459 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 70459 (by norm_num))
    have hp271 : 271 ∈ P := child 271 (by norm_num) (by decide) (outside (by decide)) 70459 hp70459 (by decide)
    exact (by decide : 67 ≠ 271) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 271 hp271 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk17 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({11755, 11791, 11801, 11813, 11827, 11855, 11867, 11879, 11887, 11909, 11945, 11953, 11957, 11963, 12007, 12009, 12041, 12063, 12085, 12101} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11755) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11755 = (2 ^ 200) ^ 58 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 58 * 2 ^ 155 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp258611 : 258611 ∈ P := binary 258611 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 258611 (by norm_num))
    have hp937 : 937 ∈ P := child 937 (by norm_num) (by decide) (outside (by decide)) 258611 hp258611 (by decide)
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 937 hp937 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11791) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11791 = (2 ^ 200) ^ 58 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 58 * 2 ^ 191 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp471641 : 471641 ∈ P := binary 471641 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 471641 (by norm_num))
    have hp78607 : 78607 ∈ P := child 78607 (by norm_num) (by decide) (outside (by decide)) 471641 hp471641 (by decide)
    exact square 17 (by norm_num) (by decide) (outside (by decide)) 78607 hp78607 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11801) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11801 = (2 ^ 200) ^ 59 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 1 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp23603 : 23603 ∈ P := binary 23603 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 23603 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 23603) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 23603 hp23603 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11813) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11813 = (2 ^ 200) ^ 59 * 2 ^ 13 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 13 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp23627 : 23627 ∈ P := binary 23627 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 23627 (by norm_num))
    have hp179 : 179 ∈ P := child 179 (by norm_num) (by decide) (outside (by decide)) 23627 hp23627 (by decide)
    have hp6048257 : 6048257 ∈ P := binary 6048257 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 6048257 (by norm_num))
    have hp1008043 : 1008043 ∈ P := child 1008043 (by norm_num) (by decide) (outside (by decide)) 6048257 hp6048257 (by decide)
    have hp10957 : 10957 ∈ P := child 10957 (by norm_num) (by decide) (outside (by decide)) 1008043 hp1008043 (by decide)
    have hp5479 : 5479 ∈ P := child 5479 (by norm_num) (by decide) (outside (by decide)) 10957 hp10957 (by decide)
    exact (by decide : 179 ≠ 5479) (unique 5 (by norm_num) (by decide) (outside (by decide)) 179 hp179 5479 hp5479 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11827) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11827 = (2 ^ 200) ^ 59 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 27 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5085611 : 5085611 ∈ P := binary 5085611 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5085611 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 5085611 hp5085611 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11855) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11855 = (2 ^ 200) ^ 59 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 55 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4433771 : 4433771 ∈ P := binary 4433771 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4433771 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 4433771) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 4433771 hp4433771 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11867) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11867 = (2 ^ 200) ^ 59 * 2 ^ 67 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 67 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1305371 : 1305371 ∈ P := binary 1305371 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1305371 (by norm_num))
    have hp181 : 181 ∈ P := child 181 (by norm_num) (by decide) (outside (by decide)) 1305371 hp1305371 (by decide)
    have hp601 : 601 ∈ P := child 601 (by norm_num) (by decide) (outside (by decide)) 1305371 hp1305371 (by decide)
    exact (by decide : 181 ≠ 601) (unique 7 (by norm_num) (by decide) (outside (by decide)) 181 hp181 601 hp601 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11879) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11879 = (2 ^ 200) ^ 59 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 79 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp10358489 : 10358489 ∈ P := binary 10358489 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 10358489 (by norm_num))
    have hp709 : 709 ∈ P := child 709 (by norm_num) (by decide) (outside (by decide)) 10358489 hp10358489 (by decide)
    exact (by decide : 709 ≠ 10358489) (unique 5 (by norm_num) (by decide) (outside (by decide)) 709 hp709 10358489 hp10358489 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11887) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11887 = (2 ^ 200) ^ 59 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 87 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp7679003 : 7679003 ∈ P := binary 7679003 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 7679003 (by norm_num))
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 7679003 hp7679003 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11909) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11909 = (2 ^ 200) ^ 59 * 2 ^ 109 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 109 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp95273 : 95273 ∈ P := binary 95273 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 95273 (by norm_num))
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 95273 hp95273 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11945) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11945 = (2 ^ 200) ^ 59 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 145 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp955601 : 955601 ∈ P := binary 955601 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 955601 (by norm_num))
    have hp53089 : 53089 ∈ P := child 53089 (by norm_num) (by decide) (outside (by decide)) 955601 hp955601 (by decide)
    have hp5309 : 5309 ∈ P := child 5309 (by norm_num) (by decide) (outside (by decide)) 53089 hp53089 (by decide)
    exact (by decide : 5309 ≠ 53089) (unique 5 (by norm_num) (by decide) (outside (by decide)) 5309 hp5309 53089 hp53089 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11953) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11953 = (2 ^ 200) ^ 59 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 153 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp191249 : 191249 ∈ P := binary 191249 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 191249 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 191249 hp191249 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11957) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11957 = (2 ^ 200) ^ 59 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 157 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp10641731 : 10641731 ∈ P := binary 10641731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 10641731 (by norm_num))
    have hp38557 : 38557 ∈ P := child 38557 (by norm_num) (by decide) (outside (by decide)) 10641731 hp10641731 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 38557 hp38557 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 11963) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 11963 = (2 ^ 200) ^ 59 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 59 * 2 ^ 163 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp167483 : 167483 ∈ P := binary 167483 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 167483 (by norm_num))
    exact (by decide : 67 ≠ 167483) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 167483 hp167483 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12007) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12007 = (2 ^ 200) ^ 60 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 7 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp72043 : 72043 ∈ P := binary 72043 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 72043 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    exact (by decide : 331 ≠ 72043) (unique 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 72043 hp72043 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12009) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12009 = (2 ^ 200) ^ 60 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 9 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp24019 : 24019 ∈ P := binary 24019 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 24019 (by norm_num))
    have hp1201 : 1201 ∈ P := child 1201 (by norm_num) (by decide) (outside (by decide)) 24019 hp24019 (by decide)
    have hp601 : 601 ∈ P := child 601 (by norm_num) (by decide) (outside (by decide)) 1201 hp1201 (by decide)
    exact (by decide : 83 ≠ 601) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 601 hp601 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12041) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12041 = (2 ^ 200) ^ 60 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 41 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3756793 : 3756793 ∈ P := binary 3756793 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3756793 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 3756793 hp3756793 (by decide)
    have hp109 : 109 ∈ P := child 109 (by norm_num) (by decide) (outside (by decide)) 3756793 hp3756793 (by decide)
    exact (by decide : 19 ≠ 109) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 109 hp109 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12063) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12063 = (2 ^ 200) ^ 60 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 63 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp554899 : 554899 ∈ P := binary 554899 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 554899 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 554899 hp554899 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12085) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12085 = (2 ^ 200) ^ 60 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 85 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp120851 : 120851 ∈ P := binary 120851 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 120851 (by norm_num))
    have hp373 : 373 ∈ P := child 373 (by norm_num) (by decide) (outside (by decide)) 120851 hp120851 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 373 hp373 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12101) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12101 = (2 ^ 200) ^ 60 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 101 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp24203 : 24203 ∈ P := binary 24203 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 24203 (by norm_num))
    have hp2017 : 2017 ∈ P := child 2017 (by norm_num) (by decide) (outside (by decide)) 24203 hp24203 (by decide)
    have hp1009 : 1009 ∈ P := child 1009 (by norm_num) (by decide) (outside (by decide)) 2017 hp2017 (by decide)
    have hp101 : 101 ∈ P := child 101 (by norm_num) (by decide) (outside (by decide)) 1009 hp1009 (by decide)
    exact (by decide : 67 ≠ 101) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 101 hp101 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk18 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({12143, 12149, 12171, 12185, 12197, 12211, 12227, 12241, 12251, 12253, 12273, 12289, 12301, 12343, 12357, 12373, 12377, 12379, 12381, 12387} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12143) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12143 = (2 ^ 200) ^ 60 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 143 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1044299 : 1044299 ∈ P := binary 1044299 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1044299 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 1044299 hp1044299 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12149) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12149 = (2 ^ 200) ^ 60 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 149 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3304529 : 3304529 ∈ P := binary 3304529 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3304529 (by norm_num))
    have hp12239 : 12239 ∈ P := child 12239 (by norm_num) (by decide) (outside (by decide)) 3304529 hp3304529 (by decide)
    exact (by decide : 12239 ≠ 3304529) (unique 5 (by norm_num) (by decide) (outside (by decide)) 12239 hp12239 3304529 hp3304529 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12171) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12171 = (2 ^ 200) ^ 60 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 171 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2020387 : 2020387 ∈ P := binary 2020387 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2020387 (by norm_num))
    have hp505097 : 505097 ∈ P := child 505097 (by norm_num) (by decide) (outside (by decide)) 2020387 hp2020387 (by decide)
    have hp2551 : 2551 ∈ P := child 2551 (by norm_num) (by decide) (outside (by decide)) 505097 hp505097 (by decide)
    exact (by decide : 2551 ≠ 505097) (unique 11 (by norm_num) (by decide) (outside (by decide)) 2551 hp2551 505097 hp505097 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12185) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12185 = (2 ^ 200) ^ 60 * 2 ^ 185 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 185 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5653841 : 5653841 ∈ P := binary 5653841 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5653841 (by norm_num))
    have hp24371 : 24371 ∈ P := binary 24371 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 24371 (by norm_num))
    have hp677 : 677 ∈ P := child 677 (by norm_num) (by decide) (outside (by decide)) 24371 hp24371 (by decide)
    exact (by decide : 677 ≠ 5653841) (unique 113 (by norm_num) (by decide) (outside (by decide)) 677 hp677 5653841 hp5653841 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12197) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12197 = (2 ^ 200) ^ 60 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 60 * 2 ^ 197 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp97577 : 97577 ∈ P := binary 97577 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 97577 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 97577 hp97577 (by decide)
    have hp139 : 139 ∈ P := child 139 (by norm_num) (by decide) (outside (by decide)) 97577 hp97577 (by decide)
    exact (by decide : 13 ≠ 139) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 139 hp139 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12211) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12211 = (2 ^ 200) ^ 61 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 11 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1172257 : 1172257 ∈ P := binary 1172257 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1172257 (by norm_num))
    have hp586129 : 586129 ∈ P := child 586129 (by norm_num) (by decide) (outside (by decide)) 1172257 hp1172257 (by decide)
    have hp58613 : 58613 ∈ P := child 58613 (by norm_num) (by decide) (outside (by decide)) 586129 hp586129 (by decide)
    have hp9769 : 9769 ∈ P := child 9769 (by norm_num) (by decide) (outside (by decide)) 58613 hp58613 (by decide)
    exact (by decide : 9769 ≠ 586129) (unique 5 (by norm_num) (by decide) (outside (by decide)) 9769 hp9769 586129 hp586129 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12227) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12227 = (2 ^ 200) ^ 61 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 27 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp73363 : 73363 ∈ P := binary 73363 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 73363 (by norm_num))
    have hp18341 : 18341 ∈ P := child 18341 (by norm_num) (by decide) (outside (by decide)) 73363 hp73363 (by decide)
    have hp1019 : 1019 ∈ P := child 1019 (by norm_num) (by decide) (outside (by decide)) 18341 hp18341 (by decide)
    exact (by decide : 67 ≠ 1019) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 1019 hp1019 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12241) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12241 = (2 ^ 200) ^ 61 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 41 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2472683 : 2472683 ∈ P := binary 2472683 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2472683 (by norm_num))
    exact square 17 (by norm_num) (by decide) (outside (by decide)) 2472683 hp2472683 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12251) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12251 = (2 ^ 200) ^ 61 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 51 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp98009 : 98009 ∈ P := binary 98009 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 98009 (by norm_num))
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 98009 hp98009 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12253) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12253 = (2 ^ 200) ^ 61 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4043491 : 4043491 ∈ P := binary 4043491 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4043491 (by norm_num))
    have hp43951 : 43951 ∈ P := child 43951 (by norm_num) (by decide) (outside (by decide)) 4043491 hp4043491 (by decide)
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 43951 hp43951 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12273) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12273 = (2 ^ 200) ^ 61 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 73 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp24547 : 24547 ∈ P := binary 24547 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 24547 (by norm_num))
    exact (by decide : 67 ≠ 24547) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 24547 hp24547 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12289) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12289 = (2 ^ 200) ^ 61 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 89 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp122891 : 122891 ∈ P := binary 122891 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 122891 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 122891 hp122891 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12301) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12301 = (2 ^ 200) ^ 61 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 101 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp196817 : 196817 ∈ P := binary 196817 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 196817 (by norm_num))
    have hp32803 : 32803 ∈ P := child 32803 (by norm_num) (by decide) (outside (by decide)) 196817 hp196817 (by decide)
    have hp59 : 59 ∈ P := child 59 (by norm_num) (by decide) (outside (by decide)) 32803 hp32803 (by decide)
    have hp139 : 139 ∈ P := child 139 (by norm_num) (by decide) (outside (by decide)) 32803 hp32803 (by decide)
    exact (by decide : 59 ≠ 139) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 hp59 139 hp139 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12343) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12343 = (2 ^ 200) ^ 61 * 2 ^ 143 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 143 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4147249 : 4147249 ∈ P := binary 4147249 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4147249 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 4147249 hp4147249 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12357) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12357 = (2 ^ 200) ^ 61 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 157 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp197713 : 197713 ∈ P := binary 197713 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 197713 (by norm_num))
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 197713 hp197713 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12373) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12373 = (2 ^ 200) ^ 61 * 2 ^ 173 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 173 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3761393 : 3761393 ∈ P := binary 3761393 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3761393 (by norm_num))
    exact square 83 (by norm_num) (by decide) (outside (by decide)) 3761393 hp3761393 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12377) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12377 = (2 ^ 200) ^ 61 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 177 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp99017 : 99017 ∈ P := binary 99017 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 99017 (by norm_num))
    have hp5501 : 5501 ∈ P := child 5501 (by norm_num) (by decide) (outside (by decide)) 99017 hp99017 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 5501) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 5501 hp5501 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12379) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12379 = (2 ^ 200) ^ 61 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 179 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp11190617 : 11190617 ∈ P := binary 11190617 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11190617 (by norm_num))
    have hp621701 : 621701 ∈ P := child 621701 (by norm_num) (by decide) (outside (by decide)) 11190617 hp11190617 (by decide)
    have hp397 : 397 ∈ P := child 397 (by norm_num) (by decide) (outside (by decide)) 621701 hp621701 (by decide)
    have hp199 : 199 ∈ P := child 199 (by norm_num) (by decide) (outside (by decide)) 397 hp397 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 199 hp199 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12381) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12381 = (2 ^ 200) ^ 61 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 181 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1683817 : 1683817 ∈ P := binary 1683817 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1683817 (by norm_num))
    have hp24763 : 24763 ∈ P := binary 24763 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 24763 (by norm_num))
    have hp151 : 151 ∈ P := child 151 (by norm_num) (by decide) (outside (by decide)) 24763 hp24763 (by decide)
    exact (by decide : 151 ≠ 1683817) (unique 19 (by norm_num) (by decide) (outside (by decide)) 151 hp151 1683817 hp1683817 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12387) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12387 = (2 ^ 200) ^ 61 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 187 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp74323 : 74323 ∈ P := binary 74323 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 74323 (by norm_num))
    exact (by decide : 67 ≠ 74323) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 74323 hp74323 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk19 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({12389, 12419, 12421, 12459, 12477, 12487, 12539, 12577, 12583, 12601, 12611, 12637, 12651, 12653, 12657, 12677, 12681, 12689, 12693, 12713} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12389) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12389 = (2 ^ 200) ^ 61 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 61 * 2 ^ 189 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp6541393 : 6541393 ∈ P := binary 6541393 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 6541393 (by norm_num))
    have hp3270697 : 3270697 ∈ P := child 3270697 (by norm_num) (by decide) (outside (by decide)) 6541393 hp6541393 (by decide)
    exact (by decide : 67 ≠ 3270697) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 3270697 hp3270697 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12419) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12419 = (2 ^ 200) ^ 62 * 2 ^ 19 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 62 * 2 ^ 19 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp683 : 683 ∈ P := binary 683 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 683 (by norm_num))
    have hp8122027 : 8122027 ∈ P := binary 8122027 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 8122027 (by norm_num))
    have hp33287 : 33287 ∈ P := child 33287 (by norm_num) (by decide) (outside (by decide)) 8122027 hp8122027 (by decide)
    exact (by decide : 683 ≠ 33287) (unique 19 (by norm_num) (by decide) (outside (by decide)) 683 hp683 33287 hp33287 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12421) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12421 = (2 ^ 200) ^ 62 * 2 ^ 21 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 62 * 2 ^ 21 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5291347 : 5291347 ∈ P := binary 5291347 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5291347 (by norm_num))
    have hp69623 : 69623 ∈ P := child 69623 (by norm_num) (by decide) (outside (by decide)) 5291347 hp5291347 (by decide)
    have hp967 : 967 ∈ P := child 967 (by norm_num) (by decide) (outside (by decide)) 69623 hp69623 (by decide)
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 967 hp967 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12459) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12459 = (2 ^ 200) ^ 62 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 62 * 2 ^ 59 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2466883 : 2466883 ∈ P := binary 2466883 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2466883 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 2466883) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 2466883 hp2466883 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12477) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12477 = (2 ^ 200) ^ 62 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 62 * 2 ^ 77 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp99817 : 99817 ∈ P := binary 99817 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 99817 (by norm_num))
    have hp1721 : 1721 ∈ P := child 1721 (by norm_num) (by decide) (outside (by decide)) 99817 hp99817 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 1721) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 1721 hp1721 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12487) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12487 = (2 ^ 200) ^ 62 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 62 * 2 ^ 87 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp74923 : 74923 ∈ P := binary 74923 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 74923 (by norm_num))
    have hp18731 : 18731 ∈ P := child 18731 (by norm_num) (by decide) (outside (by decide)) 74923 hp74923 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 18731) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 18731 hp18731 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12539) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12539 = (2 ^ 200) ^ 62 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 62 * 2 ^ 139 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp376171 : 376171 ∈ P := binary 376171 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 376171 (by norm_num))
    have hp599 : 599 ∈ P := child 599 (by norm_num) (by decide) (outside (by decide)) 376171 hp376171 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 599 hp599 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12577) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12577 = (2 ^ 200) ^ 62 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 62 * 2 ^ 177 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp201233 : 201233 ∈ P := binary 201233 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 201233 (by norm_num))
    have hp3049 : 3049 ∈ P := child 3049 (by norm_num) (by decide) (outside (by decide)) 201233 hp201233 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 3049 hp3049 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12583) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12583 = (2 ^ 200) ^ 62 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 62 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp578819 : 578819 ∈ P := binary 578819 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 578819 (by norm_num))
    have hp877 : 877 ∈ P := child 877 (by norm_num) (by decide) (outside (by decide)) 578819 hp578819 (by decide)
    have hp439 : 439 ∈ P := child 439 (by norm_num) (by decide) (outside (by decide)) 877 hp877 (by decide)
    exact (by decide : 439 ≠ 578819) (unique 5 (by norm_num) (by decide) (outside (by decide)) 439 hp439 578819 hp578819 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12601) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12601 = (2 ^ 200) ^ 63 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 1 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp226819 : 226819 ∈ P := binary 226819 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 226819 (by norm_num))
    have hp1031 : 1031 ∈ P := child 1031 (by norm_num) (by decide) (outside (by decide)) 226819 hp226819 (by decide)
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 1031 hp1031 (by decide)
    exact (by decide : 43 ≠ 226819) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 226819 hp226819 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12611) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12611 = (2 ^ 200) ^ 63 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 11 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp781883 : 781883 ∈ P := binary 781883 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 781883 (by norm_num))
    have hp587 : 587 ∈ P := child 587 (by norm_num) (by decide) (outside (by decide)) 781883 hp781883 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 587 hp587 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12637) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12637 = (2 ^ 200) ^ 63 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 37 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp227467 : 227467 ∈ P := binary 227467 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 227467 (by norm_num))
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 227467 hp227467 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12651) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12651 = (2 ^ 200) ^ 63 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 51 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp101209 : 101209 ∈ P := binary 101209 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 101209 (by norm_num))
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 101209 hp101209 (by decide)
    exact (by decide : 29 ≠ 101209) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 101209 hp101209 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12653) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12653 = (2 ^ 200) ^ 63 * 2 ^ 53 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 53 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp25307 : 25307 ∈ P := binary 25307 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 25307 (by norm_num))
    have hp37 : 37 ∈ P := child 37 (by norm_num) (by decide) (outside (by decide)) 25307 hp25307 (by decide)
    exact (by decide : 37 ≠ 25307) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 hp37 25307 hp25307 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12657) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12657 = (2 ^ 200) ^ 63 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 57 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp329083 : 329083 ∈ P := binary 329083 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 329083 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 329083 hp329083 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12677) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12677 = (2 ^ 200) ^ 63 * 2 ^ 77 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 77 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp329603 : 329603 ∈ P := binary 329603 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 329603 (by norm_num))
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 329603 hp329603 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12681) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12681 = (2 ^ 200) ^ 63 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 81 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp19 : 19 ∈ P := binary 19 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19 (by norm_num))
    have hp2819 : 2819 ∈ P := binary 2819 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2819 (by norm_num))
    exact (by decide : 19 ≠ 2819) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 2819 hp2819 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12689) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12689 = (2 ^ 200) ^ 63 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 89 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp101513 : 101513 ∈ P := binary 101513 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 101513 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 101513) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 101513 hp101513 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12693) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12693 = (2 ^ 200) ^ 63 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 93 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp330019 : 330019 ∈ P := binary 330019 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 330019 (by norm_num))
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 330019 hp330019 (by decide)
    exact (by decide : 29 ≠ 330019) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 330019 hp330019 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12713) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12713 = (2 ^ 200) ^ 63 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 113 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp406817 : 406817 ∈ P := binary 406817 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 406817 (by norm_num))
    have hp97 : 97 ∈ P := child 97 (by norm_num) (by decide) (outside (by decide)) 406817 hp406817 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 hp97 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk20 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({12721, 12729, 12755, 12763, 12779, 12791, 12793, 12809, 12823, 12849, 12891, 12897, 12907, 12911, 12917, 12965, 12983, 13001, 13037, 13049} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12721) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12721 = (2 ^ 200) ^ 63 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 121 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2035361 : 2035361 ∈ P := binary 2035361 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2035361 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 2035361 hp2035361 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12729) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12729 = (2 ^ 200) ^ 63 * 2 ^ 129 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 129 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp127291 : 127291 ∈ P := binary 127291 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 127291 (by norm_num))
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 127291 hp127291 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12755) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12755 = (2 ^ 200) ^ 63 * 2 ^ 155 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 155 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp15307 : 15307 ∈ P := binary 15307 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 15307 (by norm_num))
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 15307 hp15307 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 43 hp43 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12763) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12763 = (2 ^ 200) ^ 63 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 163 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp1531561 : 1531561 ∈ P := binary 1531561 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1531561 (by norm_num))
    have hp765781 : 765781 ∈ P := child 765781 (by norm_num) (by decide) (outside (by decide)) 1531561 hp1531561 (by decide)
    exact (by decide : 67 ≠ 765781) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 765781 hp765781 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12779) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12779 = (2 ^ 200) ^ 63 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 179 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp102233 : 102233 ∈ P := binary 102233 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 102233 (by norm_num))
    have hp1549 : 1549 ∈ P := child 1549 (by norm_num) (by decide) (outside (by decide)) 102233 hp102233 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 1549 hp1549 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12791) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12791 = (2 ^ 200) ^ 63 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 191 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp102329 : 102329 ∈ P := binary 102329 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 102329 (by norm_num))
    have hp379 : 379 ∈ P := child 379 (by norm_num) (by decide) (outside (by decide)) 102329 hp102329 (by decide)
    exact (by decide : 379 ≠ 102329) (unique 5 (by norm_num) (by decide) (outside (by decide)) 379 hp379 102329 hp102329 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12793) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12793 = (2 ^ 200) ^ 63 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 63 * 2 ^ 193 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp127931 : 127931 ∈ P := binary 127931 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 127931 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 127931) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 127931 hp127931 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12809) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12809 = (2 ^ 200) ^ 64 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 9 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp230563 : 230563 ∈ P := binary 230563 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 230563 (by norm_num))
    have hp57641 : 57641 ∈ P := child 57641 (by norm_num) (by decide) (outside (by decide)) 230563 hp230563 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 57641 hp57641 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12823) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12823 = (2 ^ 200) ^ 64 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 23 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1615699 : 1615699 ∈ P := binary 1615699 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1615699 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 1615699 hp1615699 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12849) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12849 = (2 ^ 200) ^ 64 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 49 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp102793 : 102793 ∈ P := binary 102793 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 102793 (by norm_num))
    have hp499 : 499 ∈ P := child 499 (by norm_num) (by decide) (outside (by decide)) 102793 hp102793 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 499 hp499 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12891) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12891 = (2 ^ 200) ^ 64 * 2 ^ 91 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 91 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1753177 : 1753177 ∈ P := binary 1753177 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1753177 (by norm_num))
    have hp97 : 97 ∈ P := child 97 (by norm_num) (by decide) (outside (by decide)) 1753177 hp1753177 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 hp97 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12897) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12897 = (2 ^ 200) ^ 64 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 97 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp335323 : 335323 ∈ P := binary 335323 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 335323 (by norm_num))
    have hp7621 : 7621 ∈ P := child 7621 (by norm_num) (by decide) (outside (by decide)) 335323 hp335323 (by decide)
    have hp37 : 37 ∈ P := child 37 (by norm_num) (by decide) (outside (by decide)) 7621 hp7621 (by decide)
    exact sepBinary 19 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19 (by norm_num)) 37 hp37 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12907) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12907 = (2 ^ 200) ^ 64 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 107 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp619537 : 619537 ∈ P := binary 619537 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 619537 (by norm_num))
    have hp309769 : 309769 ∈ P := child 309769 (by norm_num) (by decide) (outside (by decide)) 619537 hp619537 (by decide)
    have hp30977 : 30977 ∈ P := child 30977 (by norm_num) (by decide) (outside (by decide)) 309769 hp309769 (by decide)
    have hp1721 : 1721 ∈ P := child 1721 (by norm_num) (by decide) (outside (by decide)) 30977 hp30977 (by decide)
    exact (by decide : 83 ≠ 1721) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 1721 hp1721 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12911) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12911 = (2 ^ 200) ^ 64 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 111 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp103289 : 103289 ∈ P := binary 103289 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 103289 (by norm_num))
    have hp313 : 313 ∈ P := child 313 (by norm_num) (by decide) (outside (by decide)) 103289 hp103289 (by decide)
    have hp157 : 157 ∈ P := child 157 (by norm_num) (by decide) (outside (by decide)) 313 hp313 (by decide)
    have hp79 : 79 ∈ P := child 79 (by norm_num) (by decide) (outside (by decide)) 157 hp157 (by decide)
    exact (by decide : 79 ≠ 103289) (unique 5 (by norm_num) (by decide) (outside (by decide)) 79 hp79 103289 hp103289 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12917) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12917 = (2 ^ 200) ^ 64 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 117 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp1265867 : 1265867 ∈ P := binary 1265867 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1265867 (by norm_num))
    have hp3907 : 3907 ∈ P := child 3907 (by norm_num) (by decide) (outside (by decide)) 1265867 hp1265867 (by decide)
    have hp977 : 977 ∈ P := child 977 (by norm_num) (by decide) (outside (by decide)) 3907 hp3907 (by decide)
    have hp163 : 163 ∈ P := child 163 (by norm_num) (by decide) (outside (by decide)) 977 hp977 (by decide)
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 163 hp163 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12965) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12965 = (2 ^ 200) ^ 64 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 165 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp8821387 : 8821387 ∈ P := binary 8821387 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 8821387 (by norm_num))
    have hp2063 : 2063 ∈ P := child 2063 (by norm_num) (by decide) (outside (by decide)) 8821387 hp8821387 (by decide)
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 2063 hp2063 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 43 hp43 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 12983) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 12983 = (2 ^ 200) ^ 64 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 64 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp77899 : 77899 ∈ P := binary 77899 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 77899 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 77899 hp77899 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13001) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13001 = (2 ^ 200) ^ 65 * 2 ^ 1 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 1 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp26003 : 26003 ∈ P := binary 26003 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 26003 (by norm_num))
    have hp197 : 197 ∈ P := child 197 (by norm_num) (by decide) (outside (by decide)) 26003 hp26003 (by decide)
    exact (by decide : 197 ≠ 26003) (unique 11 (by norm_num) (by decide) (outside (by decide)) 197 hp197 26003 hp26003 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13037) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13037 = (2 ^ 200) ^ 65 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 37 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp104297 : 104297 ∈ P := binary 104297 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 104297 (by norm_num))
    have hp17383 : 17383 ∈ P := child 17383 (by norm_num) (by decide) (outside (by decide)) 104297 hp104297 (by decide)
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 17383 hp17383 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13049) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13049 = (2 ^ 200) ^ 65 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 49 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp26099 : 26099 ∈ P := binary 26099 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 26099 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 26099 hp26099 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk21 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({13069, 13085, 13089, 13111, 13131, 13163, 13183, 13187, 13211, 13217, 13229, 13241, 13247, 13269, 13285, 13297, 13313, 13331, 13337, 13339} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13069) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13069 = (2 ^ 200) ^ 65 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 69 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1150073 : 1150073 ∈ P := binary 1150073 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1150073 (by norm_num))
    have hp181 : 181 ∈ P := child 181 (by norm_num) (by decide) (outside (by decide)) 1150073 hp1150073 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 181) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 181 hp181 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13085) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13085 = (2 ^ 200) ^ 65 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 85 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp26171 : 26171 ∈ P := binary 26171 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 26171 (by norm_num))
    have hp727 : 727 ∈ P := child 727 (by norm_num) (by decide) (outside (by decide)) 26171 hp26171 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 727) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 727 hp727 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13089) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13089 = (2 ^ 200) ^ 65 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 89 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2513089 : 2513089 ∈ P := binary 2513089 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2513089 (by norm_num))
    have hp314137 : 314137 ∈ P := binary 314137 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 314137 (by norm_num))
    have hp109 : 109 ∈ P := child 109 (by norm_num) (by decide) (outside (by decide)) 314137 hp314137 (by decide)
    exact (by decide : 109 ≠ 2513089) (unique 5 (by norm_num) (by decide) (outside (by decide)) 109 hp109 2513089 hp2513089 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13111) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13111 = (2 ^ 200) ^ 65 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 111 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp917771 : 917771 ∈ P := binary 917771 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 917771 (by norm_num))
    have hp76481 : 76481 ∈ P := child 76481 (by norm_num) (by decide) (outside (by decide)) 917771 hp917771 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 76481) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 76481 hp76481 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13131) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13131 = (2 ^ 200) ^ 65 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 131 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2521153 : 2521153 ∈ P := binary 2521153 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2521153 (by norm_num))
    have hp1260577 : 1260577 ∈ P := child 1260577 (by norm_num) (by decide) (outside (by decide)) 2521153 hp2521153 (by decide)
    exact square 11 (by norm_num) (by decide) (outside (by decide)) 1260577 hp1260577 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13163) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13163 = (2 ^ 200) ^ 65 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 163 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp78979 : 78979 ∈ P := binary 78979 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 78979 (by norm_num))
    have hp359 : 359 ∈ P := child 359 (by norm_num) (by decide) (outside (by decide)) 78979 hp78979 (by decide)
    exact (by decide : 359 ≠ 78979) (unique 5 (by norm_num) (by decide) (outside (by decide)) 359 hp359 78979 hp78979 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13183) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13183 = (2 ^ 200) ^ 65 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp210929 : 210929 ∈ P := binary 210929 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 210929 (by norm_num))
    have hp79 : 79 ∈ P := child 79 (by norm_num) (by decide) (outside (by decide)) 210929 hp210929 (by decide)
    exact (by decide : 79 ≠ 210929) (unique 5 (by norm_num) (by decide) (outside (by decide)) 79 hp79 210929 hp210929 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13187) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13187 = (2 ^ 200) ^ 65 * 2 ^ 187 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 65 * 2 ^ 187 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp1978051 : 1978051 ∈ P := binary 1978051 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1978051 (by norm_num))
    exact (by decide : 67 ≠ 1978051) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 1978051 hp1978051 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13211) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13211 = (2 ^ 200) ^ 66 * 2 ^ 11 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 11 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1136147 : 1136147 ∈ P := binary 1136147 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1136147 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 1136147 hp1136147 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13217) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13217 = (2 ^ 200) ^ 66 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 17 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1586041 : 1586041 ∈ P := binary 1586041 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1586041 (by norm_num))
    have hp21433 : 21433 ∈ P := child 21433 (by norm_num) (by decide) (outside (by decide)) 1586041 hp1586041 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 21433) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 21433 hp21433 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13229) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13229 = (2 ^ 200) ^ 66 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 29 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp26459 : 26459 ∈ P := binary 26459 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 26459 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 26459 hp26459 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13241) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13241 = (2 ^ 200) ^ 66 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 41 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1191691 : 1191691 ∈ P := binary 1191691 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1191691 (by norm_num))
    have hp1973 : 1973 ∈ P := child 1973 (by norm_num) (by decide) (outside (by decide)) 1191691 hp1191691 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 1973) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 1973 hp1973 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13247) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13247 = (2 ^ 200) ^ 66 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 47 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2731 : 2731 ∈ P := binary 2731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2731 (by norm_num))
    have hp683 : 683 ∈ P := child 683 (by norm_num) (by decide) (outside (by decide)) 2731 hp2731 (by decide)
    have hp9219913 : 9219913 ∈ P := binary 9219913 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 9219913 (by norm_num))
    have hp419087 : 419087 ∈ P := child 419087 (by norm_num) (by decide) (outside (by decide)) 9219913 hp9219913 (by decide)
    have hp8731 : 8731 ∈ P := child 8731 (by norm_num) (by decide) (outside (by decide)) 419087 hp419087 (by decide)
    have hp37 : 37 ∈ P := child 37 (by norm_num) (by decide) (outside (by decide)) 8731 hp8731 (by decide)
    exact (by decide : 37 ≠ 683) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 hp37 683 hp683 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13269) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13269 = (2 ^ 200) ^ 66 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 69 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp26539 : 26539 ∈ P := binary 26539 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 26539 (by norm_num))
    have hp1327 : 1327 ∈ P := child 1327 (by norm_num) (by decide) (outside (by decide)) 26539 hp26539 (by decide)
    exact (by decide : 331 ≠ 1327) (unique 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 1327 hp1327 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13285) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13285 = (2 ^ 200) ^ 66 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 85 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2231881 : 2231881 ∈ P := binary 2231881 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2231881 (by norm_num))
    have hp1115941 : 1115941 ∈ P := child 1115941 (by norm_num) (by decide) (outside (by decide)) 2231881 hp2231881 (by decide)
    have hp109 : 109 ∈ P := child 109 (by norm_num) (by decide) (outside (by decide)) 1115941 hp1115941 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 109 hp109 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13297) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13297 = (2 ^ 200) ^ 66 * 2 ^ 97 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 97 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp132971 : 132971 ∈ P := binary 132971 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 132971 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 132971) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 132971 hp132971 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13313) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13313 = (2 ^ 200) ^ 66 * 2 ^ 113 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 113 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp26627 : 26627 ∈ P := binary 26627 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 26627 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 26627) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 26627 hp26627 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13331) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13331 = (2 ^ 200) ^ 66 * 2 ^ 131 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 131 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp106649 : 106649 ∈ P := binary 106649 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 106649 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 106649 hp106649 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13337) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13337 = (2 ^ 200) ^ 66 * 2 ^ 137 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 137 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp10482883 : 10482883 ∈ P := binary 10482883 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 10482883 (by norm_num))
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 10482883 hp10482883 (by decide)
    have hp1033 : 1033 ∈ P := child 1033 (by norm_num) (by decide) (outside (by decide)) 10482883 hp10482883 (by decide)
    exact (by decide : 43 ≠ 1033) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 1033 hp1033 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13339) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13339 = (2 ^ 200) ^ 66 * 2 ^ 139 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 139 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp5335601 : 5335601 ∈ P := binary 5335601 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5335601 (by norm_num))
    have hp6491 : 6491 ∈ P := child 6491 (by norm_num) (by decide) (outside (by decide)) 5335601 hp5335601 (by decide)
    have hp541 : 541 ∈ P := child 541 (by norm_num) (by decide) (outside (by decide)) 6491 hp6491 (by decide)
    have hp271 : 271 ∈ P := child 271 (by norm_num) (by decide) (outside (by decide)) 541 hp541 (by decide)
    exact (by decide : 67 ≠ 271) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 271 hp271 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk22 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({13341, 13349, 13381, 13391, 13417, 13429, 13457, 13479, 13517, 13521, 13551, 13553, 13557, 13577, 13591, 13647, 13649, 13655, 13693, 13711} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13341) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13341 = (2 ^ 200) ^ 66 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 141 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp26683 : 26683 ∈ P := binary 26683 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 26683 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 26683) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 26683 hp26683 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13349) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13349 = (2 ^ 200) ^ 66 * 2 ^ 149 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 149 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp26699 : 26699 ∈ P := binary 26699 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 26699 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 26699 hp26699 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13381) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13381 = (2 ^ 200) ^ 66 * 2 ^ 181 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 181 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp133811 : 133811 ∈ P := binary 133811 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 133811 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 133811) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 133811 hp133811 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13391) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13391 = (2 ^ 200) ^ 66 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 66 * 2 ^ 191 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43 : 43 ∈ P := binary 43 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43 (by norm_num))
    have hp2571073 : 2571073 ∈ P := binary 2571073 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2571073 (by norm_num))
    exact (by decide : 43 ≠ 2571073) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 2571073 hp2571073 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13417) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13417 = (2 ^ 200) ^ 67 * 2 ^ 17 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 17 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp134171 : 134171 ∈ P := binary 134171 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 134171 (by norm_num))
    have hp3727 : 3727 ∈ P := child 3727 (by norm_num) (by decide) (outside (by decide)) 134171 hp134171 (by decide)
    have hp233 : 233 ∈ P := child 233 (by norm_num) (by decide) (outside (by decide)) 3727 hp3727 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 233 hp233 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13429) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13429 = (2 ^ 200) ^ 67 * 2 ^ 29 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 29 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2731 : 2731 ∈ P := binary 2731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2731 (by norm_num))
    have hp683 : 683 ∈ P := child 683 (by norm_num) (by decide) (outside (by decide)) 2731 hp2731 (by decide)
    have hp1101179 : 1101179 ∈ P := binary 1101179 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1101179 (by norm_num))
    have hp18353 : 18353 ∈ P := child 18353 (by norm_num) (by decide) (outside (by decide)) 1101179 hp1101179 (by decide)
    exact (by decide : 683 ≠ 18353) (unique 19 (by norm_num) (by decide) (outside (by decide)) 683 hp683 18353 hp18353 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13457) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13457 = (2 ^ 200) ^ 67 * 2 ^ 57 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 57 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp5194403 : 5194403 ∈ P := binary 5194403 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5194403 (by norm_num))
    have hp144289 : 144289 ∈ P := child 144289 (by norm_num) (by decide) (outside (by decide)) 5194403 hp5194403 (by decide)
    have hp307 : 307 ∈ P := child 307 (by norm_num) (by decide) (outside (by decide)) 144289 hp144289 (by decide)
    exact (by decide : 83 ≠ 307) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 307 hp307 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13479) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13479 = (2 ^ 200) ^ 67 * 2 ^ 79 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 79 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5400587 : 5400587 ∈ P := binary 5400587 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5400587 (by norm_num))
    have hp1069 : 1069 ∈ P := child 1069 (by norm_num) (by decide) (outside (by decide)) 5400587 hp5400587 (by decide)
    have hp646993 : 646993 ∈ P := binary 646993 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 646993 (by norm_num))
    have hp59 : 59 ∈ P := child 59 (by norm_num) (by decide) (outside (by decide)) 646993 hp646993 (by decide)
    exact (by decide : 59 ≠ 1069) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 hp59 1069 hp1069 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13517) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13517 = (2 ^ 200) ^ 67 * 2 ^ 117 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 117 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43 : 43 ∈ P := binary 43 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43 (by norm_num))
    have hp1622041 : 1622041 ∈ P := binary 1622041 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1622041 (by norm_num))
    have hp131 : 131 ∈ P := child 131 (by norm_num) (by decide) (outside (by decide)) 1622041 hp1622041 (by decide)
    exact (by decide : 43 ≠ 131) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 131 hp131 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13521) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13521 = (2 ^ 200) ^ 67 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 121 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp27043 : 27043 ∈ P := binary 27043 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 27043 (by norm_num))
    have hp6761 : 6761 ∈ P := child 6761 (by norm_num) (by decide) (outside (by decide)) 27043 hp27043 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 6761 hp6761 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13551) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13551 = (2 ^ 200) ^ 67 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 151 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp514939 : 514939 ∈ P := binary 514939 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 514939 (by norm_num))
    have hp36137 : 36137 ∈ P := binary 36137 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 36137 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 36137 hp36137 (by decide)
    exact (by decide : 19 ≠ 514939) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 514939 hp514939 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13553) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13553 = (2 ^ 200) ^ 67 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 153 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp27107 : 27107 ∈ P := binary 27107 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 27107 (by norm_num))
    have hp251 : 251 ∈ P := child 251 (by norm_num) (by decide) (outside (by decide)) 27107 hp27107 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 251) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 251 hp251 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13557) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13557 = (2 ^ 200) ^ 67 * 2 ^ 157 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 157 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp135571 : 135571 ∈ P := binary 135571 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 135571 (by norm_num))
    have hp33893 : 33893 ∈ P := child 33893 (by norm_num) (by decide) (outside (by decide)) 135571 hp135571 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 33893) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 33893 hp33893 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13577) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13577 = (2 ^ 200) ^ 67 * 2 ^ 177 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 177 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1547779 : 1547779 ∈ P := binary 1547779 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1547779 (by norm_num))
    have hp5953 : 5953 ∈ P := child 5953 (by norm_num) (by decide) (outside (by decide)) 1547779 hp1547779 (by decide)
    exact (by decide : 5953 ≠ 1547779) (unique 13 (by norm_num) (by decide) (outside (by decide)) 5953 hp5953 1547779 hp1547779 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13591) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13591 = (2 ^ 200) ^ 67 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 67 * 2 ^ 191 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp81547 : 81547 ∈ P := binary 81547 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 81547 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 81547 hp81547 (by decide)
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 81547 hp81547 (by decide)
    exact (by decide : 19 ≠ 29) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 29 hp29 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13647) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13647 = (2 ^ 200) ^ 68 * 2 ^ 47 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 68 * 2 ^ 47 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp81883 : 81883 ∈ P := binary 81883 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 81883 (by norm_num))
    have hp1861 : 1861 ∈ P := child 1861 (by norm_num) (by decide) (outside (by decide)) 81883 hp81883 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 1861 hp1861 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13649) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13649 = (2 ^ 200) ^ 68 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 68 * 2 ^ 49 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp27299 : 27299 ∈ P := binary 27299 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 27299 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 27299 hp27299 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13655) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13655 = (2 ^ 200) ^ 68 * 2 ^ 55 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 68 * 2 ^ 55 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp81931 : 81931 ∈ P := binary 81931 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 81931 (by norm_num))
    have hp20483 : 20483 ∈ P := child 20483 (by norm_num) (by decide) (outside (by decide)) 81931 hp81931 (by decide)
    have hp569 : 569 ∈ P := child 569 (by norm_num) (by decide) (outside (by decide)) 20483 hp20483 (by decide)
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 569 hp569 (by decide)
    exact (by decide : 19 ≠ 569) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 569 hp569 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13693) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13693 = (2 ^ 200) ^ 68 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 68 * 2 ^ 93 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp3505409 : 3505409 ∈ P := binary 3505409 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3505409 (by norm_num))
    have hp12983 : 12983 ∈ P := child 12983 (by norm_num) (by decide) (outside (by decide)) 3505409 hp3505409 (by decide)
    have hp541 : 541 ∈ P := child 541 (by norm_num) (by decide) (outside (by decide)) 12983 hp12983 (by decide)
    have hp271 : 271 ∈ P := child 271 (by norm_num) (by decide) (outside (by decide)) 541 hp541 (by decide)
    exact (by decide : 67 ≠ 271) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 271 hp271 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13711) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13711 = (2 ^ 200) ^ 68 * 2 ^ 111 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 68 * 2 ^ 111 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp7650739 : 7650739 ∈ P := binary 7650739 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 7650739 (by norm_num))
    have hp277 : 277 ∈ P := child 277 (by norm_num) (by decide) (outside (by decide)) 7650739 hp7650739 (by decide)
    have hp139 : 139 ∈ P := child 139 (by norm_num) (by decide) (outside (by decide)) 277 hp277 (by decide)
    exact (by decide : 139 ≠ 7650739) (unique 5 (by norm_num) (by decide) (outside (by decide)) 139 hp139 7650739 hp7650739 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk23 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({13721, 13745, 13789, 13809, 13835, 13841, 13849, 13859, 13863, 13873, 13883, 13887, 13901, 13933, 13945, 13947, 14009, 14015, 14051, 14073} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13721) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13721 = (2 ^ 200) ^ 68 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 68 * 2 ^ 121 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp246979 : 246979 ∈ P := binary 246979 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 246979 (by norm_num))
    have hp233 : 233 ∈ P := child 233 (by norm_num) (by decide) (outside (by decide)) 246979 hp246979 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 233 hp233 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13745) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13745 = (2 ^ 200) ^ 68 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 68 * 2 ^ 145 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4948201 : 4948201 ∈ P := binary 4948201 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4948201 (by norm_num))
    have hp353443 : 353443 ∈ P := child 353443 (by norm_num) (by decide) (outside (by decide)) 4948201 hp4948201 (by decide)
    exact (by decide : 353443 ≠ 4948201) (unique 7 (by norm_num) (by decide) (outside (by decide)) 353443 hp353443 4948201 hp4948201 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13789) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13789 = (2 ^ 200) ^ 68 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 68 * 2 ^ 189 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp2316553 : 2316553 ∈ P := binary 2316553 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2316553 (by norm_num))
    have hp97 : 97 ∈ P := child 97 (by norm_num) (by decide) (outside (by decide)) 2316553 hp2316553 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 hp97 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13809) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13809 = (2 ^ 200) ^ 69 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 9 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5109331 : 5109331 ∈ P := binary 5109331 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5109331 (by norm_num))
    have hp859 : 859 ∈ P := child 859 (by norm_num) (by decide) (outside (by decide)) 5109331 hp5109331 (by decide)
    have hp662833 : 662833 ∈ P := binary 662833 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 662833 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 662833 hp662833 (by decide)
    exact (by decide : 19 ≠ 859) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 859 hp859 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13835) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13835 = (2 ^ 200) ^ 69 * 2 ^ 35 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 35 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp110681 : 110681 ∈ P := binary 110681 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 110681 (by norm_num))
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 110681 hp110681 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13841) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13841 = (2 ^ 200) ^ 69 * 2 ^ 41 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 41 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp110729 : 110729 ∈ P := binary 110729 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 110729 (by norm_num))
    have hp3691 : 3691 ∈ P := child 3691 (by norm_num) (by decide) (outside (by decide)) 110729 hp110729 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 3691 hp3691 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13849) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13849 = (2 ^ 200) ^ 69 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 49 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp886337 : 886337 ∈ P := binary 886337 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 886337 (by norm_num))
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 886337 hp886337 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13859) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13859 = (2 ^ 200) ^ 69 * 2 ^ 59 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 59 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp332617 : 332617 ∈ P := binary 332617 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 332617 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 332617 hp332617 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13863) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13863 = (2 ^ 200) ^ 69 * 2 ^ 63 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 63 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp637699 : 637699 ∈ P := binary 637699 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 637699 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 637699 hp637699 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13873) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13873 = (2 ^ 200) ^ 69 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 73 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp138731 : 138731 ∈ P := binary 138731 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 138731 (by norm_num))
    have hp1051 : 1051 ∈ P := child 1051 (by norm_num) (by decide) (outside (by decide)) 138731 hp138731 (by decide)
    have hp263 : 263 ∈ P := child 263 (by norm_num) (by decide) (outside (by decide)) 1051 hp1051 (by decide)
    exact (by decide : 263 ≠ 138731) (unique 11 (by norm_num) (by decide) (outside (by decide)) 263 hp263 138731 hp138731 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13883) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13883 = (2 ^ 200) ^ 69 * 2 ^ 83 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 83 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5858627 : 5858627 ∈ P := binary 5858627 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5858627 (by norm_num))
    have hp15749 : 15749 ∈ P := child 15749 (by norm_num) (by decide) (outside (by decide)) 5858627 hp5858627 (by decide)
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 15749 hp15749 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13887) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13887 = (2 ^ 200) ^ 69 * 2 ^ 87 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 87 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp19 : 19 ∈ P := binary 19 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 19 (by norm_num))
    have hp222193 : 222193 ∈ P := binary 222193 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 222193 (by norm_num))
    have hp59 : 59 ∈ P := child 59 (by norm_num) (by decide) (outside (by decide)) 222193 hp222193 (by decide)
    exact (by decide : 19 ≠ 59) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 59 hp59 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13901) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13901 = (2 ^ 200) ^ 69 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 101 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp27803 : 27803 ∈ P := binary 27803 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 27803 (by norm_num))
    exact (by decide : 661 ≠ 27803) (unique 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 27803 hp27803 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13933) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13933 = (2 ^ 200) ^ 69 * 2 ^ 133 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 133 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp557321 : 557321 ∈ P := binary 557321 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 557321 (by norm_num))
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 557321 hp557321 (by decide)
    have hp3203 : 3203 ∈ P := child 3203 (by norm_num) (by decide) (outside (by decide)) 557321 hp557321 (by decide)
    have hp89 : 89 ∈ P := child 89 (by norm_num) (by decide) (outside (by decide)) 3203 hp3203 (by decide)
    exact (by decide : 29 ≠ 89) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 89 hp89 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13945) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13945 = (2 ^ 200) ^ 69 * 2 ^ 145 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 145 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp4824971 : 4824971 ∈ P := binary 4824971 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4824971 (by norm_num))
    have hp101 : 101 ∈ P := child 101 (by norm_num) (by decide) (outside (by decide)) 4824971 hp4824971 (by decide)
    exact (by decide : 67 ≠ 101) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 101 hp101 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 13947) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 13947 = (2 ^ 200) ^ 69 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 69 * 2 ^ 147 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3570433 : 3570433 ∈ P := binary 3570433 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3570433 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 3570433 hp3570433 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14009) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14009 = (2 ^ 200) ^ 70 * 2 ^ 9 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 70 * 2 ^ 9 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp28019 : 28019 ∈ P := binary 28019 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 28019 (by norm_num))
    have hp467 : 467 ∈ P := child 467 (by norm_num) (by decide) (outside (by decide)) 28019 hp28019 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 467 hp467 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14015) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14015 = (2 ^ 200) ^ 70 * 2 ^ 15 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 70 * 2 ^ 15 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3111331 : 3111331 ∈ P := binary 3111331 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3111331 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 3111331) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 3111331 hp3111331 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14051) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14051 = (2 ^ 200) ^ 70 * 2 ^ 51 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 70 * 2 ^ 51 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp84307 : 84307 ∈ P := binary 84307 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 84307 (by norm_num))
    have hp1433203 : 1433203 ∈ P := binary 1433203 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1433203 (by norm_num))
    have hp358301 : 358301 ∈ P := child 358301 (by norm_num) (by decide) (outside (by decide)) 1433203 hp1433203 (by decide)
    exact (by decide : 84307 ≠ 358301) (unique 7 (by norm_num) (by decide) (outside (by decide)) 84307 hp84307 358301 hp358301 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14073) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14073 = (2 ^ 200) ^ 70 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 70 * 2 ^ 73 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp928819 : 928819 ∈ P := binary 928819 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 928819 (by norm_num))
    have hp478483 : 478483 ∈ P := binary 478483 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 478483 (by norm_num))
    have hp37 : 37 ∈ P := child 37 (by norm_num) (by decide) (outside (by decide)) 478483 hp478483 (by decide)
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 37 hp37 (by decide)
    exact (by decide : 19 ≠ 928819) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 928819 hp928819 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk24 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({14081, 14107, 14153, 14163, 14165, 14207, 14249, 14273, 14285, 14293, 14305, 14321, 14327, 14347, 14361, 14367, 14369, 14371, 14389, 14397} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14081) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14081 = (2 ^ 200) ^ 70 * 2 ^ 81 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 70 * 2 ^ 81 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp28163 : 28163 ∈ P := binary 28163 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 28163 (by norm_num))
    have hp2347 : 2347 ∈ P := child 2347 (by norm_num) (by decide) (outside (by decide)) 28163 hp28163 (by decide)
    have hp587 : 587 ∈ P := child 587 (by norm_num) (by decide) (outside (by decide)) 2347 hp2347 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 587 hp587 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14107) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14107 = (2 ^ 200) ^ 70 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 70 * 2 ^ 107 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3949961 : 3949961 ∈ P := binary 3949961 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3949961 (by norm_num))
    have hp658327 : 658327 ∈ P := child 658327 (by norm_num) (by decide) (outside (by decide)) 3949961 hp3949961 (by decide)
    have hp7481 : 7481 ∈ P := child 7481 (by norm_num) (by decide) (outside (by decide)) 658327 hp658327 (by decide)
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 7481 hp7481 (by decide)
    exact (by decide : 43 ≠ 658327) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 658327 hp658327 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14153) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14153 = (2 ^ 200) ^ 70 * 2 ^ 153 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 70 * 2 ^ 153 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp28307 : 28307 ∈ P := binary 28307 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 28307 (by norm_num))
    have hp337 : 337 ∈ P := child 337 (by norm_num) (by decide) (outside (by decide)) 28307 hp28307 (by decide)
    exact square 13 (by norm_num) (by decide) (outside (by decide)) 337 hp337 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14163) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14163 = (2 ^ 200) ^ 70 * 2 ^ 163 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 70 * 2 ^ 163 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp2832601 : 2832601 ∈ P := binary 2832601 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2832601 (by norm_num))
    have hp277 : 277 ∈ P := child 277 (by norm_num) (by decide) (outside (by decide)) 2832601 hp2832601 (by decide)
    have hp139 : 139 ∈ P := child 139 (by norm_num) (by decide) (outside (by decide)) 277 hp277 (by decide)
    exact (by decide : 83 ≠ 139) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 139 hp139 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14165) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14165 = (2 ^ 200) ^ 70 * 2 ^ 165 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 70 * 2 ^ 165 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1813121 : 1813121 ∈ P := binary 1813121 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1813121 (by norm_num))
    have hp263 : 263 ∈ P := child 263 (by norm_num) (by decide) (outside (by decide)) 1813121 hp1813121 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 263 hp263 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14207) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14207 = (2 ^ 200) ^ 71 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 7 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp198899 : 198899 ∈ P := binary 198899 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 198899 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 198899 hp198899 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14249) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14249 = (2 ^ 200) ^ 71 * 2 ^ 49 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 49 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp28499 : 28499 ∈ P := binary 28499 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 28499 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 28499 hp28499 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14273) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14273 = (2 ^ 200) ^ 71 * 2 ^ 73 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 73 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp28547 : 28547 ∈ P := binary 28547 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 28547 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 28547 hp28547 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14285) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14285 = (2 ^ 200) ^ 71 * 2 ^ 85 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 85 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp114281 : 114281 ∈ P := binary 114281 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 114281 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 114281) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 114281 hp114281 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14293) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14293 = (2 ^ 200) ^ 71 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 93 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp571721 : 571721 ∈ P := binary 571721 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 571721 (by norm_num))
    have hp95287 : 95287 ∈ P := child 95287 (by norm_num) (by decide) (outside (by decide)) 571721 hp571721 (by decide)
    have hp277 : 277 ∈ P := child 277 (by norm_num) (by decide) (outside (by decide)) 95287 hp95287 (by decide)
    have hp139 : 139 ∈ P := child 139 (by norm_num) (by decide) (outside (by decide)) 277 hp277 (by decide)
    exact (by decide : 83 ≠ 139) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 139 hp139 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14305) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14305 = (2 ^ 200) ^ 71 * 2 ^ 105 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 105 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1630771 : 1630771 ∈ P := binary 1630771 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1630771 (by norm_num))
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 1630771 hp1630771 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14321) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14321 = (2 ^ 200) ^ 71 * 2 ^ 121 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 121 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp8850379 : 8850379 ∈ P := binary 8850379 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 8850379 (by norm_num))
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 8850379 hp8850379 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14327) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14327 = (2 ^ 200) ^ 71 * 2 ^ 127 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 127 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp114617 : 114617 ∈ P := binary 114617 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 114617 (by norm_num))
    have hp2729 : 2729 ∈ P := child 2729 (by norm_num) (by decide) (outside (by decide)) 114617 hp114617 (by decide)
    exact (by decide : 2729 ≠ 114617) (unique 7 (by norm_num) (by decide) (outside (by decide)) 2729 hp2729 114617 hp114617 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14347) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14347 = (2 ^ 200) ^ 71 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 147 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp688657 : 688657 ∈ P := binary 688657 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 688657 (by norm_num))
    have hp103 : 103 ∈ P := child 103 (by norm_num) (by decide) (outside (by decide)) 688657 hp688657 (by decide)
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 103 hp103 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14361) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14361 = (2 ^ 200) ^ 71 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 161 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp28723 : 28723 ∈ P := binary 28723 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 28723 (by norm_num))
    have hp167 : 167 ∈ P := child 167 (by norm_num) (by decide) (outside (by decide)) 28723 hp28723 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 167) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 167 hp167 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14367) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14367 = (2 ^ 200) ^ 71 * 2 ^ 167 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 167 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp4108963 : 4108963 ∈ P := binary 4108963 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4108963 (by norm_num))
    have hp1027241 : 1027241 ∈ P := child 1027241 (by norm_num) (by decide) (outside (by decide)) 4108963 hp4108963 (by decide)
    exact (by decide : 67 ≠ 1027241) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 1027241 hp1027241 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14369) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14369 = (2 ^ 200) ^ 71 * 2 ^ 169 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 169 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp3132443 : 3132443 ∈ P := binary 3132443 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 3132443 (by norm_num))
    have hp89 : 89 ∈ P := child 89 (by norm_num) (by decide) (outside (by decide)) 3132443 hp3132443 (by decide)
    have hp419 : 419 ∈ P := child 419 (by norm_num) (by decide) (outside (by decide)) 3132443 hp3132443 (by decide)
    exact (by decide : 89 ≠ 419) (unique 5 (by norm_num) (by decide) (outside (by decide)) 89 hp89 419 hp419 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14371) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14371 = (2 ^ 200) ^ 71 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 171 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp229937 : 229937 ∈ P := binary 229937 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 229937 (by norm_num))
    have hp19 : 19 ∈ P := child 19 (by norm_num) (by decide) (outside (by decide)) 229937 hp229937 (by decide)
    have hp2017 : 2017 ∈ P := child 2017 (by norm_num) (by decide) (outside (by decide)) 229937 hp229937 (by decide)
    have hp1009 : 1009 ∈ P := child 1009 (by norm_num) (by decide) (outside (by decide)) 2017 hp2017 (by decide)
    exact (by decide : 19 ≠ 1009) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 hp19 1009 hp1009 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14389) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14389 = (2 ^ 200) ^ 71 * 2 ^ 189 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 189 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp604339 : 604339 ∈ P := binary 604339 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 604339 (by norm_num))
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 604339 hp604339 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14397) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14397 = (2 ^ 200) ^ 71 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 71 * 2 ^ 197 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp143971 : 143971 ∈ P := binary 143971 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 143971 (by norm_num))
    have hp35993 : 35993 ∈ P := child 35993 (by norm_num) (by decide) (outside (by decide)) 143971 hp143971 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 35993) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 35993 hp35993 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk25 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({14407, 14423, 14431, 14437, 14461, 14489, 14493, 14551, 14583, 14623, 14639, 14669, 14699, 14723, 14741, 14747, 14759, 14771, 14783, 14791} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14407) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14407 = (2 ^ 200) ^ 72 * 2 ^ 7 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 72 * 2 ^ 7 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5186521 : 5186521 ∈ P := binary 5186521 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5186521 (by norm_num))
    have hp235751 : 235751 ∈ P := child 235751 (by norm_num) (by decide) (outside (by decide)) 5186521 hp5186521 (by decide)
    exact (by decide : 235751 ≠ 5186521) (unique 11 (by norm_num) (by decide) (outside (by decide)) 235751 hp235751 5186521 hp5186521 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14423) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14423 = (2 ^ 200) ^ 72 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 72 * 2 ^ 23 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp86539 : 86539 ∈ P := binary 86539 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 86539 (by norm_num))
    have hp4327 : 4327 ∈ P := child 4327 (by norm_num) (by decide) (outside (by decide)) 86539 hp86539 (by decide)
    have hp541 : 541 ∈ P := child 541 (by norm_num) (by decide) (outside (by decide)) 4327 hp4327 (by decide)
    have hp271 : 271 ∈ P := child 271 (by norm_num) (by decide) (outside (by decide)) 541 hp541 (by decide)
    exact (by decide : 67 ≠ 271) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 271 hp271 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14431) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14431 = (2 ^ 200) ^ 72 * 2 ^ 31 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 72 * 2 ^ 31 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp86587 : 86587 ∈ P := binary 86587 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 86587 (by norm_num))
    have hp21647 : 21647 ∈ P := child 21647 (by norm_num) (by decide) (outside (by decide)) 86587 hp86587 (by decide)
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 21647 hp21647 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14437) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14437 = (2 ^ 200) ^ 72 * 2 ^ 37 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 72 * 2 ^ 37 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp2078929 : 2078929 ∈ P := binary 2078929 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2078929 (by norm_num))
    exact (by decide : 67 ≠ 2078929) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 2078929 hp2078929 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14461) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14461 = (2 ^ 200) ^ 72 * 2 ^ 61 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 72 * 2 ^ 61 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp144611 : 144611 ∈ P := binary 144611 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 144611 (by norm_num))
    have hp103 : 103 ∈ P := child 103 (by norm_num) (by decide) (outside (by decide)) 144611 hp144611 (by decide)
    exact (by decide : 103 ≠ 144611) (unique 13 (by norm_num) (by decide) (outside (by decide)) 103 hp103 144611 hp144611 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14489) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14489 = (2 ^ 200) ^ 72 * 2 ^ 89 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 72 * 2 ^ 89 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp28979 : 28979 ∈ P := binary 28979 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 28979 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 28979) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 28979 hp28979 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14493) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14493 = (2 ^ 200) ^ 72 * 2 ^ 93 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 72 * 2 ^ 93 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp376819 : 376819 ∈ P := binary 376819 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 376819 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    exact (by decide : 331 ≠ 376819) (unique 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 376819 hp376819 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14551) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14551 = (2 ^ 200) ^ 72 * 2 ^ 151 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 72 * 2 ^ 151 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp5471177 : 5471177 ∈ P := binary 5471177 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5471177 (by norm_num))
    exact (by decide : 67 ≠ 5471177) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 5471177 hp5471177 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14583) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14583 = (2 ^ 200) ^ 72 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 72 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp9099793 : 9099793 ∈ P := binary 9099793 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 9099793 (by norm_num))
    exact (by decide : 67 ≠ 9099793) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 9099793 hp9099793 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14623) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14623 = (2 ^ 200) ^ 73 * 2 ^ 23 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 23 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp87739 : 87739 ∈ P := binary 87739 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 87739 (by norm_num))
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 87739 hp87739 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14639) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14639 = (2 ^ 200) ^ 73 * 2 ^ 39 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 39 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp439171 : 439171 ∈ P := binary 439171 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 439171 (by norm_num))
    have hp109793 : 109793 ∈ P := child 109793 (by norm_num) (by decide) (outside (by decide)) 439171 hp439171 (by decide)
    have hp29 : 29 ∈ P := child 29 (by norm_num) (by decide) (outside (by decide)) 109793 hp109793 (by decide)
    have hp631 : 631 ∈ P := child 631 (by norm_num) (by decide) (outside (by decide)) 109793 hp109793 (by decide)
    have hp79 : 79 ∈ P := child 79 (by norm_num) (by decide) (outside (by decide)) 631 hp631 (by decide)
    exact (by decide : 29 ≠ 79) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 hp29 79 hp79 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14669) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14669 = (2 ^ 200) ^ 73 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 69 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    have hp29339 : 29339 ∈ P := binary 29339 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 29339 (by norm_num))
    have hp163 : 163 ∈ P := child 163 (by norm_num) (by decide) (outside (by decide)) 29339 hp29339 (by decide)
    have hp41 : 41 ∈ P := child 41 (by norm_num) (by decide) (outside (by decide)) 163 hp163 (by decide)
    exact (by decide : 41 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 41 hp41 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14699) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14699 = (2 ^ 200) ^ 73 * 2 ^ 99 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 99 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp1616891 : 1616891 ∈ P := binary 1616891 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1616891 (by norm_num))
    have hp134741 : 134741 ∈ P := child 134741 (by norm_num) (by decide) (outside (by decide)) 1616891 hp1616891 (by decide)
    exact (by decide : 67 ≠ 134741) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 134741 hp134741 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14723) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14723 = (2 ^ 200) ^ 73 * 2 ^ 123 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 123 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp88339 : 88339 ∈ P := binary 88339 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 88339 (by norm_num))
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 88339) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 88339 hp88339 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14741) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14741 = (2 ^ 200) ^ 73 * 2 ^ 141 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 141 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp29483 : 29483 ∈ P := binary 29483 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 29483 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 29483 hp29483 (by decide)
    exact (by decide : 13 ≠ 29483) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 29483 hp29483 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14747) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14747 = (2 ^ 200) ^ 73 * 2 ^ 147 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 147 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp117977 : 117977 ∈ P := binary 117977 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 117977 (by norm_num))
    exact square 53 (by norm_num) (by decide) (outside (by decide)) 117977 hp117977 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14759) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14759 = (2 ^ 200) ^ 73 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 159 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp4014449 : 4014449 ∈ P := binary 4014449 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4014449 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 4014449 hp4014449 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14771) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14771 = (2 ^ 200) ^ 73 * 2 ^ 171 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 171 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp118169 : 118169 ∈ P := binary 118169 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 118169 (by norm_num))
    have hp101 : 101 ∈ P := child 101 (by norm_num) (by decide) (outside (by decide)) 118169 hp118169 (by decide)
    exact (by decide : 67 ≠ 101) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 101 hp101 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14783) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14783 = (2 ^ 200) ^ 73 * 2 ^ 183 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 183 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp9342857 : 9342857 ∈ P := binary 9342857 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 9342857 (by norm_num))
    have hp2572243 : 2572243 ∈ P := binary 2572243 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 2572243 (by norm_num))
    have hp643061 : 643061 ∈ P := child 643061 (by norm_num) (by decide) (outside (by decide)) 2572243 hp2572243 (by decide)
    exact (by decide : 643061 ≠ 9342857) (unique 7 (by norm_num) (by decide) (outside (by decide)) 643061 hp643061 9342857 hp9342857 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14791) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14791 = (2 ^ 200) ^ 73 * 2 ^ 191 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 191 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp43 : 43 ∈ P := binary 43 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 43 (by norm_num))
    have hp88747 : 88747 ∈ P := binary 88747 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 88747 (by norm_num))
    exact (by decide : 43 ≠ 88747) (unique 11 (by norm_num) (by decide) (outside (by decide)) 43 hp43 88747 hp88747 (by decide) (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem chunk26 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({14793, 14797, 14827, 14845, 14869, 14901, 14907, 14959, 14961, 14979, 14995} : Finset ℕ), a % (2 * d) ≠ d := by
  have outside : ∀ {p : ℕ}, p ≠ 3 → p ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨child, binary, unique, sepBinary, _, square, ternary, sepTernary⟩ :=
    facts hP (prime_dvd_prime_pow Nat.prime_three) E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14793) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14793 = (2 ^ 200) ^ 73 * 2 ^ 193 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 193 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp29587 : 29587 ∈ P := binary 29587 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 29587 (by norm_num))
    have hp13 : 13 ∈ P := child 13 (by norm_num) (by decide) (outside (by decide)) 29587 hp29587 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 13 ≠ 83) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 hp13 83 hp83 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14797) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14797 = (2 ^ 200) ^ 73 * 2 ^ 197 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 73 * 2 ^ 197 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1302137 : 1302137 ∈ P := binary 1302137 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1302137 (by norm_num))
    have hp72341 : 72341 ∈ P := child 72341 (by norm_num) (by decide) (outside (by decide)) 1302137 hp1302137 (by decide)
    have hp4019 : 4019 ∈ P := child 4019 (by norm_num) (by decide) (outside (by decide)) 72341 hp72341 (by decide)
    exact sepTernary 67 (by norm_num) (by decide) (outside (by decide)) (by decide) 4019 hp4019 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14827) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14827 = (2 ^ 200) ^ 74 * 2 ^ 27 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 74 * 2 ^ 27 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp948929 : 948929 ∈ P := binary 948929 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 948929 (by norm_num))
    have hp673 : 673 ∈ P := child 673 (by norm_num) (by decide) (outside (by decide)) 948929 hp948929 (by decide)
    have hp337 : 337 ∈ P := child 337 (by norm_num) (by decide) (outside (by decide)) 673 hp673 (by decide)
    exact square 13 (by norm_num) (by decide) (outside (by decide)) 337 hp337 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14845) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14845 = (2 ^ 200) ^ 74 * 2 ^ 45 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 74 * 2 ^ 45 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp5939 : 5939 ∈ P := binary 5939 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 5939 (by norm_num))
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 5939 hp5939 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14869) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14869 = (2 ^ 200) ^ 74 * 2 ^ 69 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 74 * 2 ^ 69 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1070569 : 1070569 ∈ P := binary 1070569 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1070569 (by norm_num))
    have hp107057 : 107057 ∈ P := child 107057 (by norm_num) (by decide) (outside (by decide)) 1070569 hp1070569 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 107057) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 107057 hp107057 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14901) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14901 = (2 ^ 200) ^ 74 * 2 ^ 101 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 74 * 2 ^ 101 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp149011 : 149011 ∈ P := binary 149011 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 149011 (by norm_num))
    have hp37253 : 37253 ∈ P := child 37253 (by norm_num) (by decide) (outside (by decide)) 149011 hp149011 (by decide)
    have hp661 : 661 ∈ P := ternary 661 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp331 : 331 ∈ P := child 331 (by norm_num) (by decide) (outside (by decide)) 661 hp661 (by decide)
    have hp83 : 83 ∈ P := child 83 (by norm_num) (by decide) (outside (by decide)) 331 hp331 (by decide)
    exact (by decide : 83 ≠ 37253) (unique 7 (by norm_num) (by decide) (outside (by decide)) 83 hp83 37253 hp37253 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14907) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14907 = (2 ^ 200) ^ 74 * 2 ^ 107 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 74 * 2 ^ 107 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp208699 : 208699 ∈ P := binary 208699 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 208699 (by norm_num))
    exact square 5 (by norm_num) (by decide) (outside (by decide)) 208699 hp208699 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14959) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14959 = (2 ^ 200) ^ 74 * 2 ^ 159 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 74 * 2 ^ 159 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp67 : 67 ∈ P := ternary 67 (by norm_num) (by decide) (outside (by decide)) (by decide)
    have hp4667209 : 4667209 ∈ P := binary 4667209 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 4667209 (by norm_num))
    have hp101 : 101 ∈ P := child 101 (by norm_num) (by decide) (outside (by decide)) 4667209 hp4667209 (by decide)
    exact (by decide : 67 ≠ 101) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 hp67 101 hp101 (by decide) (by decide))
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14961) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14961 = (2 ^ 200) ^ 74 * 2 ^ 161 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 74 * 2 ^ 161 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp628363 : 628363 ∈ P := binary 628363 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 628363 (by norm_num))
    have hp14281 : 14281 ∈ P := child 14281 (by norm_num) (by decide) (outside (by decide)) 628363 hp628363 (by decide)
    have hp193 : 193 ∈ P := child 193 (by norm_num) (by decide) (outside (by decide)) 14281 hp14281 (by decide)
    have hp97 : 97 ∈ P := child 97 (by norm_num) (by decide) (outside (by decide)) 193 hp193 (by decide)
    exact square 7 (by norm_num) (by decide) (outside (by decide)) 97 hp97 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14979) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14979 = (2 ^ 200) ^ 74 * 2 ^ 179 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 74 * 2 ^ 179 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp1767523 : 1767523 ∈ P := binary 1767523 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 1767523 (by norm_num))
    exact square 17 (by norm_num) (by decide) (outside (by decide)) 1767523 hp1767523 (by decide)
  · have hseed := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 14995) h
    simp only [add_comm 1] at hseed
    rw [show (2 : ℕ) ^ 14995 = (2 ^ 200) ^ 74 * 2 ^ 195 by rw [← pow_mul, ← pow_add]] at hseed
    have dividesSeed (p : ℕ) (hp : p ∣ (2 ^ 200) ^ 74 * 2 ^ 195 + 1) : p ∣ 2 ^ a + 1 := hp.trans hseed
    have hp23993 : 23993 ∈ P := binary 23993 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 23993 (by norm_num))
    have hp43 : 43 ∈ P := child 43 (by norm_num) (by decide) (outside (by decide)) 23993 hp23993 (by decide)
    exact sepBinary 11 (by norm_num) (by decide) (outside (by decide)) (dividesSeed 11 (by norm_num)) 43 hp43 (by decide)

end ElevenSieveExtension
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

private theorem odd_multiple_mod {a d : ℕ} (ha : Odd a) (hd : 0 < d)
    (hdiv : d ∣ a) : a % (2*d) = d := by
  obtain ⟨k,hk⟩ := hdiv
  have hodd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  obtain ⟨j,hj⟩ := hodd
  have he : a = j * (2*d) + d := by rw [hk, hj]; ring
  rw [he, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem balance_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ 11 * ∏ p ∈ P, p := by
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hs p).1 ⟨hpr, hp2, (hpr.pow_dvd_iff_le_factorization hn.2.ne').2 h⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3 (by decide) hsimple
  rw [he, Nat.factorization_def _ Nat.prime_two] at E
  exact ⟨_, hP, E⟩

private theorem small_power {a : ℕ} (ha : Odd a)
    (hbase : ∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d)
    (hnew : ∀ d ∈ ({269,271,311,313,347,353,383} : Finset ℕ), a % (2*d) ≠ d)
    (p : ℕ) (hp : p ∈ a.primeFactors) (hp400 : p ≤ 400) :
    p ^ a.factorization p ≤ 13 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hres := odd_multiple_mod ha hpr.pos (Nat.dvd_of_mem_primeFactors hp)
  have hlist : p ∈ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) := by
    by_contra hd
    exact hbase p hpr.pos hp400 hd hres
  have cap (k : ℕ) (hk : 0 < p^k) (hk400 : p^k ≤ 400)
      (hkn : p^k ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ)) :
      a.factorization p < k := by
    by_contra! he
    exact hbase _ hk hk400 hkn (odd_multiple_mod ha hk ((hpr.pow_dvd_iff_le_factorization ha.pos.ne').mpr he))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
  rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hpr
  · exact False.elim (ha.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  · exact (Nat.pow_le_pow_right (by decide) (show a.factorization 3 ≤ 2 from
      Nat.le_of_lt_succ (cap 3 (by decide) (by decide) (by decide)))).trans (by decide)
  · exact (Nat.pow_le_pow_right (by decide) (show a.factorization 5 ≤ 1 from
      Nat.le_of_lt_succ (cap 2 (by decide) (by decide) (by decide)))).trans (by decide)
  · exact (Nat.pow_le_pow_right (by decide) (show a.factorization 7 ≤ 1 from
      Nat.le_of_lt_succ (cap 2 (by decide) (by decide) (by decide)))).trans (by decide)
  · norm_num at hpr
  · norm_num at hpr
  · exact (Nat.pow_le_pow_right (by decide) (show a.factorization 11 ≤ 1 from
      Nat.le_of_lt_succ (cap 2 (by decide) (by decide) (by decide)))).trans (by decide)
  · exact (Nat.pow_le_pow_right (by decide) (show a.factorization 13 ≤ 1 from
      Nat.le_of_lt_succ (cap 2 (by decide) (by decide) (by decide)))).trans (by decide)
  all_goals exact False.elim (hnew _ (by decide) hres)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem new_residues {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p) :
    ∀ d ∈ ({6005, 6033, 6053, 6067, 6079, 6085, 6113, 6151, 6155, 6163, 6173, 6189, 6197, 6199, 6269, 6287, 6295, 6317, 6331, 6337} ∪
      {6343, 6361, 6379, 6381, 6397, 6449, 6451, 6455, 6485, 6521, 6537, 6569, 6589, 6621, 6653, 6661, 6691, 6709, 6737, 6753} ∪
      {6761, 6773, 6793, 6801, 6803, 6809, 6823, 6843, 6849, 6863, 6865, 6871, 6905, 6911, 6947, 6949, 6961, 7001, 7045, 7053} ∪
      {7079, 7111, 7113, 7131, 7145, 7151, 7159, 7165, 7167, 7183, 7193, 7207, 7211, 7217, 7219, 7229, 7253, 7283, 7297, 7299} ∪
      {7309, 7311, 7319, 7333, 7349, 7377, 7403, 7427, 7433, 7443, 7445, 7461, 7507, 7517, 7541, 7559, 7561, 7563, 7573, 7589} ∪
      {7593, 7603, 7607, 7609, 7617, 7621, 7649, 7653, 7655, 7681, 7691, 7699, 7703, 7715, 7717, 7753, 7817, 7819, 7829, 7861} ∪
      {7873, 7899, 7901, 7903, 7909, 7933, 7949, 7963, 7969, 7971, 7985, 8005, 8011, 8013, 8061, 8069, 8087, 8093, 8095, 8117} ∪
      {8123, 8129, 8147, 8167, 8179, 8185, 8187, 8221, 8233, 8237, 8243, 8263, 8273, 8297, 8301, 8309, 8363, 8371, 8377, 8407} ∪
      {8409, 8431, 8447, 8465, 8467, 8489, 8513, 8571, 8583, 8609, 8637, 8677, 8691, 8693, 8719, 8727, 8731, 8737, 8753, 8765} ∪
      {8779, 8783, 8813, 8923, 8933, 8935, 8969, 8983, 8999, 9011, 9029, 9033, 9037, 9043, 9057, 9091, 9113, 9123, 9147, 9181} ∪
      {9203, 9227, 9247, 9293, 9305, 9347, 9365, 9419, 9433, 9461, 9463, 9473, 9489, 9493, 9497, 9521, 9543, 9549, 9587, 9611} ∪
      {9623, 9631, 9643, 9649, 9667, 9677, 9687, 9689, 9753, 9755, 9769, 9781, 9783, 9787, 9841, 9857, 9923, 9965, 9977, 9981} ∪
      {9995, 10003, 10015, 10029, 10053, 10061, 10079, 10133, 10161, 10169, 10195, 10221, 10247, 10253, 10259, 10265, 10271, 10299, 10301, 10357} ∪
      {10391, 10401, 10407, 10427, 10483, 10497, 10529, 10555, 10567, 10581, 10589, 10607, 10651, 10663, 10683, 10685, 10709, 10733, 10781, 10805} ∪
      {10809, 10813, 10821, 10831, 10839, 10843, 10851, 10853, 10861, 10869, 10871, 10889, 10903, 10911, 10937, 10949, 10957, 10979, 10987, 11003} ∪
      {11027, 11057, 11065, 11087, 11093, 11141, 11159, 11161, 11199, 11207, 11219, 11255, 11257, 11273, 11287, 11301, 11311, 11317, 11321, 11335} ∪
      {11369, 11399, 11405, 11435, 11459, 11485, 11519, 11527, 11541, 11545, 11549, 11555, 11579, 11587, 11619, 11621, 11633, 11681, 11717, 11743} ∪
      {11755, 11791, 11801, 11813, 11827, 11855, 11867, 11879, 11887, 11909, 11945, 11953, 11957, 11963, 12007, 12009, 12041, 12063, 12085, 12101} ∪
      {12143, 12149, 12171, 12185, 12197, 12211, 12227, 12241, 12251, 12253, 12273, 12289, 12301, 12343, 12357, 12373, 12377, 12379, 12381, 12387} ∪
      {12389, 12419, 12421, 12459, 12477, 12487, 12539, 12577, 12583, 12601, 12611, 12637, 12651, 12653, 12657, 12677, 12681, 12689, 12693, 12713} ∪
      {12721, 12729, 12755, 12763, 12779, 12791, 12793, 12809, 12823, 12849, 12891, 12897, 12907, 12911, 12917, 12965, 12983, 13001, 13037, 13049} ∪
      {13069, 13085, 13089, 13111, 13131, 13163, 13183, 13187, 13211, 13217, 13229, 13241, 13247, 13269, 13285, 13297, 13313, 13331, 13337, 13339} ∪
      {13341, 13349, 13381, 13391, 13417, 13429, 13457, 13479, 13517, 13521, 13551, 13553, 13557, 13577, 13591, 13647, 13649, 13655, 13693, 13711} ∪
      {13721, 13745, 13789, 13809, 13835, 13841, 13849, 13859, 13863, 13873, 13883, 13887, 13901, 13933, 13945, 13947, 14009, 14015, 14051, 14073} ∪
      {14081, 14107, 14153, 14163, 14165, 14207, 14249, 14273, 14285, 14293, 14305, 14321, 14327, 14347, 14361, 14367, 14369, 14371, 14389, 14397} ∪
      {14407, 14423, 14431, 14437, 14461, 14489, 14493, 14551, 14583, 14623, 14639, 14669, 14699, 14723, 14741, 14747, 14759, 14771, 14783, 14791} ∪
      {14793, 14797, 14827, 14845, 14869, 14901, 14907, 14959, 14961, 14979, 14995} : Finset ℕ), a % (2*d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union, or_assoc] at hd
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exact ElevenSieveExtension.chunk0 hP E d hd
  · exact ElevenSieveExtension.chunk1 hP E d hd
  · exact ElevenSieveExtension.chunk2 hP E d hd
  · exact ElevenSieveExtension.chunk3 hP E d hd
  · exact ElevenSieveExtension.chunk4 hP E d hd
  · exact ElevenSieveExtension.chunk5 hP E d hd
  · exact ElevenSieveExtension.chunk6 hP E d hd
  · exact ElevenSieveExtension.chunk7 hP E d hd
  · exact ElevenSieveExtension.chunk8 hP E d hd
  · exact ElevenSieveExtension.chunk9 hP E d hd
  · exact ElevenSieveExtension.chunk10 hP E d hd
  · exact ElevenSieveExtension.chunk11 hP E d hd
  · exact ElevenSieveExtension.chunk12 hP E d hd
  · exact ElevenSieveExtension.chunk13 hP E d hd
  · exact ElevenSieveExtension.chunk14 hP E d hd
  · exact ElevenSieveExtension.chunk15 hP E d hd
  · exact ElevenSieveExtension.chunk16 hP E d hd
  · exact ElevenSieveExtension.chunk17 hP E d hd
  · exact ElevenSieveExtension.chunk18 hP E d hd
  · exact ElevenSieveExtension.chunk19 hP E d hd
  · exact ElevenSieveExtension.chunk20 hP E d hd
  · exact ElevenSieveExtension.chunk21 hP E d hd
  · exact ElevenSieveExtension.chunk22 hP E d hd
  · exact ElevenSieveExtension.chunk23 hP E d hd
  · exact ElevenSieveExtension.chunk24 hP E d hd
  · exact ElevenSieveExtension.chunk25 hP E d hd
  · exact ElevenSieveExtension.chunk26 hP E d hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hs h3 ho hn262 hbase h409 _hprior h401 hmod3 hcard hmod8
  obtain ⟨P, hP, E⟩ := balance_eleven hn hs h3
  have hsmall := small_power (Nat.odd_iff.mpr ho) hbase (ElevenSmallClasses.excluded hP E)
  let a := padicValNat 2 n
  let L := a.primeFactors.filter (fun p => 400 < p)
  have ha : 0 < a := by dsimp [a]; omega
  have hLle : L.card ≤ 2 := (Finset.card_filter_le _ _).trans hcard
  have hLpos : 0 < L.card := by
    by_contra! hzero
    have hlow : ∀ p ∈ a.primeFactors, p ≤ 400 := by
      intro p hp
      by_contra! ht
      have hmem : p ∈ L := Finset.mem_filter.mpr ⟨hp, ht⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have hprod := Finset.prod_le_pow_card a.primeFactors (fun p => p ^ a.factorization p)
      13 (fun p hp => hsmall p hp (hlow p hp))
    have haEq : ∏ p ∈ a.primeFactors, p ^ a.factorization p = a := by
      rw [← Nat.support_factorization]
      change a.factorization.prod (fun p k => p ^ k) = a
      exact Nat.prod_factorization_pow_eq_self ha.ne'
    rw [haEq] at hprod
    have hcap : 13 ^ a.primeFactors.card ≤ 13 ^ 2 := Nat.pow_le_pow_right (by decide) hcard
    have h := hprod.trans hcap
    change padicValNat 2 n ≤ 169 at h
    omega
  by_cases hL : L.card = 1
  · exact (h₁ n hn hs h3 ho hn262 hbase h409 h401 hmod3 hcard hmod8 hL hsmall).trans
      (le_max_left _ _)
  · have hL2 : L.card = 2 := by omega
    have hle : a.primeFactors.card ≤ L.card := hcard.trans_eq hL2.symm
    have heq : L = a.primeFactors := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hle
    have hcard2 : a.primeFactors.card = 2 := heq ▸ hL2
    have all_large : ∀ p ∈ a.primeFactors, 400 < p := by
      intro p hp
      have hpm : p ∈ L := heq.symm ▸ hp
      exact (Finset.mem_filter.mp hpm).2
    exact (h₂ n hn hs h3 ho hn262 hbase h409 h401 hmod3 hcard hmod8 hcard2 all_large).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R1_H2_R1_H2_R1
