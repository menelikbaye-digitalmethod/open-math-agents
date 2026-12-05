import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R3
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
For exactly four simple odd primes and a binary exponent a of at least six, reconstruct
the unitary perfect number. Four numerical product estimates force S={3,5,7,13}.
Writing D for the unitary divisor sum of c, this gives two exact identities:
a=6+v₂(D), and (2^a+1) times the odd part of D equals 65c. Consequently, any
fixed core admits at most one such exponent. If a=6 then c=1, and the whole progression
a=10 modulo 20 is excluded. For a at least 14 the proof also gives v₁₁(c)=2 and
v₆₁(c)≥2, with two additional square factors if a is 2 modulo 4.

For four simple primes and even a between 5 and 13, the only completion is
87360. At a=8 a two-component factorization gives a contradiction. At a=12
three rational product bounds and divisor propagation force seven distinct
primes into an odd core with at most six prime factors. The explicit
unitary divisor sum of 87360 verifies that the remaining case occurs.

For a fixed odd powerful core c, remove all families with a bounded number of simple
primes by an explicit product estimate. For the remaining configurations start at the
largest simple prime q. It divides the binary seed exactly once. If a large prime
p is 1 modulo 4, the odd integer (p+1)/2 has a large prime divisor in the simple
support. Each such child has a unique source and cannot divide the binary seed.

Write D for the product of 1+p^e over the prime powers of c and B for max(c,D).
Both residual families have at least five simple primes and binary exponent at least 14.
The two residual cardinality bounds concern a chain from q ending at a prime
3 modulo 4 above B, or a chain with two successive large prime divisors.
The seed residue for even a and the factorization of the divisor sum are from
R2.H2.R3.H1.R1.H1.R3 and R2.H2.R3.H1.R1. The unique-source observation is
also used in the project’s earlier Erdos1052H28 work.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R3_H2_R1

/-! If the simple odd prime factors are exactly 3, 5, 7, 13 and the exponent a of
2 is at least 14, then 11 occurs exactly twice and 61 occurs at least twice.
The class a = 6 modulo 12 is impossible. When a = 2 modulo 4, 19 also occurs
exactly twice and 181 occurs at least twice. The normalized divisor product and
the uniqueness of a supplier for a simple prime give four exponent profiles.
A finite integer certificate and a telescoping tail rule each of them out.
The tail estimate and unique-supplier argument build on Erdos1052H28. -/

namespace FourPrimeNumerics
open scoped BigOperators

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem finite_certificate (k : Fin 4) :
    let E := fun (i : Fin 4) (q : ℕ) =>
    if i = 0 then (if (q^2+1)%5 = 0 ∨ (q^2+1)%13 = 0 then 3 else 2)
    else if i = 1 then (if q=11 ∨ q=17 then 3 else 2)
    else if i = 2 then (if q=11 ∨ q=23 ∨ q=37 then 3 else 2)
    else (if q=19 ∨ (q^2+1)%5 = 0 then 3 else 2)
    (∑ q ∈ (Finset.Icc 11 1200).filter (fun q => q.Prime ∧ q ≠ 13),
      (100000000 / q^(E k q) + 1)) ≤ 1485046 := by
  let E := fun (i : Fin 4) (q : ℕ) =>
    if i = 0 then (if (q^2+1)%5 = 0 ∨ (q^2+1)%13 = 0 then 3 else 2)
    else if i = 1 then (if q=11 ∨ q=17 then 3 else 2)
    else if i = 2 then (if q=11 ∨ q=23 ∨ q=37 then 3 else 2)
    else (if q=19 ∨ (q^2+1)%5 = 0 then 3 else 2)
  let f (q : ℕ) (i : Fin 4) :=
    if q.Prime ∧ q ≠ 13 then 100000000 / q^(E i q) + 1 else 0
  have b11 : (∑ q ∈ Finset.Ico 11 61, f q) = ![1347380, 1080716, 1154493, 1185653] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b61 : (∑ q ∈ Finset.Ico 61 111, f q) = ![86293, 177931, 177931, 94632] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b111 : (∑ q ∈ Finset.Ico 111 161, f q) = ![15723, 43313, 43313, 20079] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b161 : (∑ q ∈ Finset.Ico 161 211, f q) = ![11537, 27397, 27397, 11537] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b211 : (∑ q ∈ Finset.Ico 211 261, f q) = ![5607, 16524, 16524, 9248] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b261 : (∑ q ∈ Finset.Ico 261 311, f q) = ![2773, 10237, 10237, 4035] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b311 : (∑ q ∈ Finset.Ico 311 361, f q) = ![2789, 8077, 8077, 3562] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b361 : (∑ q ∈ Finset.Ico 361 411, f q) = ![2587, 5357, 5357, 2587] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b411 : (∑ q ∈ Finset.Ico 411 461, f q) = ![2133, 4213, 4213, 2696] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b461 : (∑ q ∈ Finset.Ico 461 511, f q) = ![1714, 3854, 3854, 2115] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b511 : (∑ q ∈ Finset.Ico 511 561, f q) = ![373, 1735, 1735, 714] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b561 : (∑ q ∈ Finset.Ico 561 611, f q) = ![1177, 2637, 2637, 1177] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b611 : (∑ q ∈ Finset.Ico 611 661, f q) = ![733, 2234, 2234, 993] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b661 : (∑ q ∈ Finset.Ico 661 711, f q) = ![845, 1497, 1497, 845] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b711 : (∑ q ∈ Finset.Ico 711 761, f q) = ![560, 1290, 1290, 560] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b761 : (∑ q ∈ Finset.Ico 761 811, f q) = ![499, 984, 984, 499] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b811 : (∑ q ∈ Finset.Ico 811 861, f q) = ![579, 1297, 1297, 731] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b861 : (∑ q ∈ Finset.Ico 861 911, f q) = ![134, 774, 774, 134] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b911 : (∑ q ∈ Finset.Ico 911 961, f q) = ![360, 806, 806, 472] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b961 : (∑ q ∈ Finset.Ico 961 1011, f q) = ![214, 725, 725, 312] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b1011 : (∑ q ∈ Finset.Ico 1011 1061, f q) = ![469, 755, 755, 565] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b1061 : (∑ q ∈ Finset.Ico 1061 1111, f q) = ![261, 769, 769, 349] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b1111 : (∑ q ∈ Finset.Ico 1111 1161, f q) = ![158, 392, 392, 158] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have b1161 : (∑ q ∈ Finset.Ico 1161 1201, f q) = ![148, 361, 361, 148] := by
    funext i
    fin_cases i <;> dsimp only [Finset.sum_apply, f, E] <;> decide +kernel
  have total : (∑ q ∈ Finset.Ico 11 1201, f q) = ![1485046, 1393875, 1467652, 1343801] := by
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 1161 by decide) (show 1161 ≤ 1201 by decide), b1161]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 1111 by decide) (show 1111 ≤ 1161 by decide), b1111]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 1061 by decide) (show 1061 ≤ 1111 by decide), b1061]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 1011 by decide) (show 1011 ≤ 1061 by decide), b1011]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 961 by decide) (show 961 ≤ 1011 by decide), b961]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 911 by decide) (show 911 ≤ 961 by decide), b911]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 861 by decide) (show 861 ≤ 911 by decide), b861]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 811 by decide) (show 811 ≤ 861 by decide), b811]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 761 by decide) (show 761 ≤ 811 by decide), b761]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 711 by decide) (show 711 ≤ 761 by decide), b711]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 661 by decide) (show 661 ≤ 711 by decide), b661]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 611 by decide) (show 611 ≤ 661 by decide), b611]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 561 by decide) (show 561 ≤ 611 by decide), b561]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 511 by decide) (show 511 ≤ 561 by decide), b511]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 461 by decide) (show 461 ≤ 511 by decide), b461]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 411 by decide) (show 411 ≤ 461 by decide), b411]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 361 by decide) (show 361 ≤ 411 by decide), b361]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 311 by decide) (show 311 ≤ 361 by decide), b311]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 261 by decide) (show 261 ≤ 311 by decide), b261]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 211 by decide) (show 211 ≤ 261 by decide), b211]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 161 by decide) (show 161 ≤ 211 by decide), b161]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 111 by decide) (show 111 ≤ 161 by decide), b111]
    rw [← Finset.sum_Ico_consecutive f (show 11 ≤ 61 by decide) (show 61 ≤ 111 by decide), b61]
    rw [b11]
    funext i
    fin_cases i <;> decide
  have he : Finset.Icc 11 1200 = Finset.Ico 11 1201 := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  change (∑ q ∈ (Finset.Icc 11 1200).filter (fun q => q.Prime ∧ q ≠ 13),
    (100000000 / q^(E k q) + 1)) ≤ 1485046
  rw [he, Finset.sum_filter]
  have hk := congrFun total k
  simp only [Finset.sum_apply] at hk
  change (∑ q ∈ Finset.Ico 11 1201, f q k) ≤ 1485046
  rw [hk]
  fin_cases k <;> decide

end FourPrimeNumerics

namespace FourPrimeBound
open scoped BigOperators

private theorem prod_add_one_mul_sub_sum_le_one {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, (1 + f i)) * (1 - ∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum := Finset.sum_nonneg hfs
    have hpositive : 0 ≤ ∏ j ∈ s, (1 + f j) :=
      Finset.prod_nonneg (fun j hj => by linarith [hfs j hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hstep : (1 + f i) * (1 - (f i + ∑ j ∈ s, f j)) ≤ 1 - ∑ j ∈ s, f j := by
      nlinarith [sq_nonneg (f i), mul_nonneg hfi hsum]
    calc
      _ = (∏ j ∈ s, (1 + f j)) * ((1 + f i) * (1 - (f i + ∑ j ∈ s, f j))) := by ring
      _ ≤ (∏ j ∈ s, (1 + f j)) * (1 - ∑ j ∈ s, f j) :=
        mul_le_mul_of_nonneg_left hstep hpositive
      _ ≤ 1 := ih hfs

private theorem odd_upper_single (i : ℕ) :
    (1 : ℚ) / (1201 + 2 * i) ^ 2 ≤
      1 / (2400 + 4 * i) - 1 / (2400 + 4 * (i + 1)) := by
  have h : (0 : ℚ) ≤ i := by positivity
  have h₁ : (0 : ℚ) < 1201 + 2 * (i : ℚ) := by positivity
  have h₂ : (0 : ℚ) < 2400 + 4 * (i : ℚ) := by positivity
  have h₃ : (0 : ℚ) < 2400 + 4 * ((i : ℚ) + 1) := by positivity
  field_simp
  nlinarith

private theorem odd_upper_partial (j : ℕ) :
    (∑ i ∈ Finset.range j, (1 : ℚ) / (1201 + 2 * i) ^ 2) ≤
      (1 : ℚ) / 2400 - 1 / (2400 + 4 * (j : ℚ)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h := odd_upper_single j
    rw [Nat.cast_succ]
    linarith

private theorem odd_tail_sum (S : Finset ℕ)
    (hS : ∀ p ∈ S, 1201 ≤ p ∧ Odd p) :
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2) ≤ 1 / 2400 := by
  let f (p : ℕ) := (p - 1201) / 2
  let T := S.image f
  have hp (p : ℕ) (hm : p ∈ S) : p = 1201 + 2 * f p := by
    obtain ⟨hl, k, hk⟩ := hS p hm
    dsimp only [f]
    omega
  have hinj : Set.InjOn f ↑S := by
    intro a ha b hb hab
    rw [hp a ha, hp b hb, hab]
  have hcomp :
      (∑ i ∈ T, (1 : ℚ) / (1201 + 2 * i) ^ 2) =
        ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hm
    exact congrArg (fun q : ℚ => 1 / q ^ 2) (by exact_mod_cast (hp p hm).symm)
  obtain ⟨j, hT⟩ := Finset.exists_nat_subset_range T
  rw [← hcomp]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT (fun i _ _ => by positivity)).trans ?_
  have hsum := odd_upper_partial j
  have hnonneg : (0 : ℚ) ≤ 1 / (2400 + 4 * j) := by positivity
  linarith

theorem weight_bound (E : ℕ → ℕ) {q : ℕ} (hq : 0 < q) :
    (1 : ℚ) / (q : ℚ)^(E q) ≤ ((100000000 / q^(E q) + 1 : ℕ) : ℚ) / 100000000 := by
  have hd : 0 < q^(E q) := pow_pos hq _
  have h := Nat.mod_lt 100000000 hd
  have hh := Nat.mod_add_div 100000000 (q^(E q))
  have hu : 100000000 ≤ (100000000 / q^(E q) + 1) * q^(E q) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul]
  exact_mod_cast hu

theorem repeated_sum (S : Finset ℕ) (e E : ℕ → ℕ) (hE : ∀ q, 2 ≤ E q)
    (certificate : ∑ q ∈ ((Finset.Icc 11 1200).filter (fun q : ℕ => q.Prime ∧ q ≠ 13)), (100000000 / q^(E q) + 1) ≤ 1485046)
    (h : ∀ q ∈ S, q.Prime ∧ 11 ≤ q ∧ q ≠ 13 ∧ E q ≤ e q) :
    (∑ q ∈ S, (1 : ℚ) / (q : ℚ)^e q) ≤ 153 / 10000 := by
  classical
  let small := ((Finset.Icc 11 1200).filter (fun q : ℕ => q.Prime ∧ q ≠ 13))
  let L := S.filter (fun q => q ≤ 1200)
  let H := S.filter (fun q => ¬q ≤ 1200)
  have sub : L ⊆ small := by
    intro q hq
    obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp,hl,hn,_⟩ := h q hqS
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hqL⟩,hp,hn⟩
  have low : (∑ q ∈ L, (1 : ℚ)/(q:ℚ)^e q) ≤ 1485046 / 100000000 := calc
    _ ≤ ∑ q ∈ L, ((100000000 / q^(E q) + 1 : ℕ) : ℚ)/100000000 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hp,_,_,he⟩ := h q (Finset.mem_filter.mp hq).1
      have hpos : 0 < (q : ℚ) := by exact_mod_cast hp.pos
      exact (one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_right₀
        (show (1 : ℚ) ≤ q by exact_mod_cast hp.one_lt.le) he)).trans (weight_bound E hp.pos)
    _ ≤ ∑ q ∈ small, ((100000000 / q^(E q) + 1 : ℕ) : ℚ)/100000000 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (by exact_mod_cast certificate) (by norm_num)
  have tail : (∑ q ∈ H, (1:ℚ)/(q:ℚ)^e q) ≤ 1/2400 := calc
    _ ≤ ∑ q ∈ H, (1:ℚ)/(q:ℚ)^2 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hp,hl,_,he⟩ := h q (Finset.mem_filter.mp hq).1
      have hex := hE q
      have hpos : 0 < (q:ℚ) := by exact_mod_cast hp.pos
      exact one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_right₀
        (show (1:ℚ) ≤ q by exact_mod_cast hp.one_lt.le) (hex.trans he))
    _ ≤ _ := odd_tail_sum H (by
      intro q hq
      obtain ⟨hqS,hql⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp,hl,_,_⟩ := h q hqS
      exact ⟨by omega,hp.odd_of_ne_two (by omega)⟩)
  have hs := Finset.sum_filter_add_sum_filter_not S (fun q => q ≤ 1200)
    (fun q => (1:ℚ)/(q:ℚ)^e q)
  change (∑ q ∈ L, _) + (∑ q ∈ H, _) = _ at hs
  linarith

theorem repeated_product (S : Finset ℕ) (e E : ℕ → ℕ) (hE : ∀ q, 2 ≤ E q)
    (certificate : ∑ q ∈ ((Finset.Icc 11 1200).filter (fun q : ℕ => q.Prime ∧ q ≠ 13)), (100000000 / q^(E q) + 1) ≤ 1485046)
    (h : ∀ q ∈ S, q.Prime ∧ 11 ≤ q ∧ q ≠ 13 ∧ E q ≤ e q) :
    (∏ q ∈ S, (1 + (1 : ℚ)/(q : ℚ)^e q)) ≤ 10000 / 9847 := by
  have hs := repeated_sum S e E hE certificate h
  have ht := prod_add_one_mul_sub_sum_le_one S (fun q => (1:ℚ)/(q:ℚ)^e q)
    (by intros; positivity)
  have hp : 0 ≤ ∏ q ∈ S, (1 + (1:ℚ)/(q:ℚ)^e q) :=
    Finset.prod_nonneg (by intros; positivity)
  have hb := mul_le_mul_of_nonneg_left
    (show (9847:ℚ)/10000 ≤ 1 - ∑ q ∈ S, (1:ℚ)/(q:ℚ)^e q by linarith) hp
  linarith

end FourPrimeBound

namespace FourPrimeSupport
open scoped BigOperators

private theorem shift_sum {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n) (r : ℕ) :
    (∑ p ∈ n.primeFactors, ((1 + p ^ n.factorization p)).factorization r) =
      (2 : ℕ).factorization r + n.factorization r := by
  have h := congrArg (fun m : ℕ => m.factorization r) hbal
  rw [Nat.factorization_prod (fun p _ => by positivity),
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide) hn, Finsupp.add_apply] at h
  exact h

private theorem two_suppliers_forbidden {n q p r : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : p ≠ r)
    (hpq : q ∣ (1 + p ^ n.factorization p)) (hrq : q ∣ (1 + r ^ n.factorization r)) : False := by
  have hs := shift_sum hn hbal q
  have hqnd : ¬q ∣ 2 := fun hd => hq2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
  rw [Nat.factorization_eq_zero_of_not_dvd hqnd, hq1, zero_add] at hs
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => ((1 + x ^ n.factorization x)).factorization q)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hs] at hle
  have h₁ := (hq.dvd_iff_one_le_factorization (n := (1 + p ^ n.factorization p))
    (by positivity)).mp hpq
  have h₂ := (hq.dvd_iff_one_le_factorization (n := (1 + r ^ n.factorization r))
    (by positivity)).mp hrq
  omega

private theorem ratio_prod {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n) :
    (∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ (n.factorization p))) = 2 := by
  let P := n.primeFactors
  let e := n.factorization
  have hp0 (p : ℕ) (hp : p ∈ P) : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod_nat : (∏ p ∈ P, p ^ e p) = n := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hn
  have hprod : (∏ p ∈ P, (p : ℚ) ^ e p) = n := by exact_mod_cast hprod_nat
  have hb : (∏ p ∈ P, (1 + (p : ℚ) ^ e p)) = 2 * n := by
    change (∏ p ∈ P, (1 + p ^ e p)) = 2 * n at hbal
    exact_mod_cast hbal
  have hrat : (∏ p ∈ P, (1 + (1 : ℚ) / (p : ℚ) ^ (e p))) = 2 := by
    calc
      _ = ∏ p ∈ P, (1 + (p : ℚ) ^ e p) / (p : ℚ) ^ e p := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [add_div, div_self (pow_ne_zero _ (hp0 p hp)), add_comm]
      _ = (2 * (n : ℚ)) / n := by rw [Finset.prod_div_distrib, hb, hprod]
      _ = 2 := by field_simp
  exact hrat

theorem exact_product {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (h2 : 2 ∈ n.primeFactors) (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ)) :
    (1 + (1 : ℚ) / (2 : ℚ) ^ (n.factorization 2)) * (128 / 65) *
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ), (1 + (1 : ℚ) / (p : ℚ) ^ (n.factorization p))) = 2 := by
  let T := n.primeFactors.erase 2
  have hs (q : ℕ) (hq : q ∈ ({3, 5, 7, 13} : Finset ℕ)) : q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1 :=
    Finset.mem_filter.mp (hc.symm ▸ hq : q ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)))
  have hsub : ({3, 5, 7, 13} : Finset ℕ) ⊆ T := by
    intro q hq
    exact Finset.mem_erase.mpr ⟨(hs q hq).2.1,(hs q hq).1⟩
  have hcore : (∏ q ∈ ({3, 5, 7, 13} : Finset ℕ), (1 + (1 : ℚ) / (q : ℚ) ^ (n.factorization q))) = 128/65 := calc
    _ = ∏ q ∈ ({3, 5, 7, 13} : Finset ℕ), (1 + (1 : ℚ) / (q : ℚ) ^ 1) :=
      Finset.prod_congr rfl (fun q hq => congrArg (fun z : ℕ => 1 + (1 : ℚ) / (q : ℚ)^z) (hs q hq).2.2)
    _ = _ := by norm_num [Finset.prod_insert]
  have ht := Finset.prod_sdiff hsub (f := fun q : ℕ => (1 + (1 : ℚ) / (q : ℚ) ^ (n.factorization q)))
  rw [hcore, mul_comm] at ht
  have all := ratio_prod hn hbal
  rw [← Finset.mul_prod_erase n.primeFactors _ h2] at all
  rw [mul_assoc, ht]
  exact all

theorem seed_divisors {a : ℕ} (ha : a % 12 = 6) :
    5 ∣ 1+2^a ∧ 13 ∣ 1+2^a := by
  have hh : a = 12*(a/12)+6 := by omega
  have hmod : (2^a)%65 = 64 := by
    conv_lhs => rw [hh, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  constructor <;> omega

theorem base_constraints {n q : ℕ} (hn : n ≠ 0) (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ))
    (hq : q ∈ (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ)) :
    q.Prime ∧ 11 ≤ q ∧ q ≠ 13 ∧ 2 ≤ n.factorization q := by
  obtain ⟨hqT,hqC⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hq2,hqP⟩ := Finset.mem_erase.mp hqT
  have hp := Nat.prime_of_mem_primeFactors hqP
  have hp0 := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqP)
  have hq1 : n.factorization q ≠ 1 := by
    intro he
    apply hqC
    rw [← hc]
    exact Finset.mem_filter.mpr ⟨hqP,hq2,he⟩
  have hlo : 11 ≤ q := by
    by_contra! h
    have test : ∀ k ∈ Finset.range 11, Nat.Prime k → k ≠ 2 → k ∈ ({3, 5, 7, 13} : Finset ℕ) := by decide
    exact hqC (test q (Finset.mem_range.mpr h) hp hq2)
  exact ⟨hp,hlo,fun he => hqC (by rw [he]; decide),by omega⟩

theorem repeated_constraints {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (h2 : 2 ∈ n.primeFactors) (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ)) (ha : n.factorization 2 % 12 = 6)
    {q : ℕ} (hq : q ∈ (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ)) :
    q.Prime ∧ 11 ≤ q ∧ q ≠ 13 ∧
      (if (q^2+1)%5 = 0 ∨ (q^2+1)%13 = 0 then 3 else 2) ≤ n.factorization q := by
  obtain ⟨hp,hlo,not13,hqrep⟩ := base_constraints hn hc hq
  obtain ⟨hq2,hqP⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1
  refine ⟨hp,hlo,not13,?_⟩
  split_ifs with bad
  · by_contra! h
    have he : n.factorization q = 2 := by omega
    have hf {p : ℕ} (hm : p ∈ ({3, 5, 7, 13} : Finset ℕ)) : n.factorization p = 1 :=
      (Finset.mem_filter.mp (hc.symm ▸ hm : p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)))).2.2
    obtain ⟨h5,h13⟩ := seed_divisors ha
    rcases bad with b | b
    · have hd : 5 ∣ (1 + q ^ n.factorization q) := by rw [he,add_comm]; exact Nat.dvd_of_mod_eq_zero b
      exact two_suppliers_forbidden hn hbal (by decide : Nat.Prime 5) (by decide)
        (hf (by decide)) h2 hqP hq2.symm h5 hd
    · have hd : 13 ∣ (1 + q ^ n.factorization q) := by rw [he,add_comm]; exact Nat.dvd_of_mod_eq_zero b
      exact two_suppliers_forbidden hn hbal (by decide : Nat.Prime 13) (by decide)
        (hf (by decide)) h2 hqP hq2.symm h13 hd
  · omega


theorem binary_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1+2^a := by
  have hh : a = 4*(a/4)+2 := by omega
  have hmod : (2^a)%5 = 4 := by
    conv_lhs => rw [hh, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega

theorem square_constraints {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (h2 : 2 ∈ n.primeFactors) (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ))
    {q : ℕ} (hq : q ∈ (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ)) :
    (n.factorization 11 ≠ 2 → n.factorization 17 ≠ 2 →
      (if q=11 ∨ q=17 then 3 else 2) ≤ n.factorization q) ∧
    (n.factorization 11 ≠ 2 → n.factorization 17 = 2 →
      (if q=11 ∨ q=23 ∨ q=37 then 3 else 2) ≤ n.factorization q) ∧
    (n.factorization 2 % 4 = 2 → n.factorization 19 ≠ 2 →
      (if q=19 ∨ (q^2+1)%5=0 then 3 else 2) ≤ n.factorization q) := by
  obtain ⟨hp,hl,_,hrep⟩ := base_constraints hn hc hq
  obtain ⟨hq2,hqP⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1
  have hf : n.factorization 5 = 1 :=
    (Finset.mem_filter.mp (hc.symm ▸ (show 5 ∈ ({3, 5, 7, 13} : Finset ℕ) by decide) : 5 ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)))).2.2
  have unique5 {r : ℕ} (hr : r ∈ n.primeFactors) (hne : r ≠ q) (h5 : 5 ∣ (1 + r ^ n.factorization r))
      (hw : (q^2+1)%5=0) : n.factorization q ≠ 2 := by
    intro he
    have hd : 5 ∣ (1 + q ^ n.factorization q) := by
      rw [he,add_comm]; exact Nat.dvd_of_mod_eq_zero hw
    exact two_suppliers_forbidden hn hbal (by decide : Nat.Prime 5) (by decide)
      hf hr hqP hne h5 hd
  refine ⟨?_,?_,?_⟩
  · intro h11 h17
    split_ifs with h
    · rcases h with rfl | rfl <;> omega
    · exact hrep
  · intro h11 h17
    have h17P : 17 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff,h17]; decide
    have h17d : 5 ∣ (1 + 17 ^ n.factorization 17) := by rw [h17]; decide
    split_ifs with h
    · rcases h with rfl | rfl | rfl
      · omega
      · have hh := unique5 h17P (by decide) h17d (by decide)
        omega
      · have hh := unique5 h17P (by decide) h17d (by decide)
        omega
    · exact hrep
  · intro ha h19
    split_ifs with h
    · rcases h with rfl | hw
      · omega
      · have hh := unique5 h2 hq2.symm (binary_five ha) hw
        omega
    · exact hrep

theorem covered_exponents {n p r : ℕ} (hn : n ≠ 0)
    (hbal : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2*n)
    (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ)) (he : n.factorization p = 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrC : r ∉ ({3, 5, 7, 13} : Finset ℕ)) (hd : r ∣ 1+p^2) :
    2 ≤ n.factorization r := by
  have hp : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff,he]; decide
  have hrs : r ∣ (1 + p ^ n.factorization p) := by simpa [he] using hd
  have hn2 : r ∣ 2*n := hbal ▸ (hrs.trans
    (Finset.dvd_prod_of_mem (fun q => (1 + q ^ n.factorization q)) hp))
  have hnr := hr.dvd_mul.mp hn2 |>.resolve_left (fun h =>
    hr2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hr.ne_one))
  have hpos := hr.factorization_pos_of_dvd hn hnr
  have h1 : n.factorization r ≠ 1 := by
    intro h
    apply hrC
    rw [← hc]
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hnr,hn⟩,hr2,h⟩
  omega

end FourPrimeSupport

namespace FourPrimeSupport
open scoped BigOperators

/-- The six smallest odd primes contribute separately. Every other odd prime is governed
by the same numerical profile used when 11 and 17 do not occur squared. -/
theorem odd_square_bound (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) :
    (∏ q ∈ T, (1 + (1:ℚ)/(q:ℚ)^2)) ≤ 1219/1000 := by
  let F : Finset ℕ := {3,5,7,11,13,17}
  let R := T \ F
  let E (q : ℕ) := if q=11 ∨ q=17 then 3 else 2
  have he (q : ℕ) : 2 ≤ E q := by unfold E; split <;> decide
  have hr := FourPrimeBound.repeated_product R (fun _ => 2) E he
    (FourPrimeNumerics.finite_certificate 1) (by
      intro q hq
      obtain ⟨hqT,hqF⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hp,h2⟩ := hT q hqT
      have hl : 11 ≤ q := by
        by_contra! h
        have test : ∀ k ∈ Finset.range 11, Nat.Prime k → k ≠ 2 → k ∈ F := by decide
        exact hqF (test q (Finset.mem_range.mpr h) hp h2)
      have hne : q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 17 := by
        unfold F at hqF
        simp only [Finset.mem_insert,Finset.mem_singleton] at hqF
        tauto
      exact ⟨hp,hl,hne.2.1,by simp [E,hne.1,hne.2.2]⟩)
  have hsub : T ⊆ F ∪ R := by
    intro q hq
    by_cases h : q ∈ F
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hq,h⟩)
  have dis : Disjoint F R := Finset.disjoint_left.mpr (fun q hq hR => (Finset.mem_sdiff.mp hR).2 hq)
  have hp := Finset.prod_le_prod_of_subset_of_one_le (f := fun q : ℕ => (1 + (1:ℚ)/(q:ℚ)^2))
    hsub (by intros; positivity) (by intros; exact le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_union dis] at hp
  refine hp.trans ?_
  calc
    _ ≤ (∏ q ∈ F, (1 + (1:ℚ)/(q:ℚ)^2)) * (10000/9847) :=
      mul_le_mul_of_nonneg_left hr (Finset.prod_nonneg (by intros; positivity))
    _ ≤ _ := by norm_num [F,Finset.prod_insert]

private theorem sorted_four (S : Finset ℕ) (hS : S.card = 4) :
    ∃ p₁ p₂ p₃ p₄ : ℕ, p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧ S = {p₁,p₂,p₃,p₄} := by
  obtain ⟨a, b, c, d, h⟩ := List.length_eq_four.mp (by simpa using hS : S.sort.length = 4)
  have hpair : List.Pairwise (· < ·) [a,b,c,d] := h ▸ S.sortedLT_sort.pairwise
  have hab := (List.pairwise_cons.mp hpair).1 b (by simp)
  have htail := (List.pairwise_cons.mp hpair).2
  have hbc := (List.pairwise_cons.mp htail).1 c (by simp)
  have hcd := (List.pairwise_cons.mp ((List.pairwise_cons.mp htail).2)).1 d (by simp)
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
  simpa [h] using (S.sort_toFinset (· ≤ ·)).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- A binary exponent of at least six and four simple odd prime factors determine all four primes. -/
theorem canonical_of_four {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (h2 : 2 ∈ n.primeFactors) (ha : 6 ≤ n.factorization 2) (h4 : ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))).card = 4) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ) := by
  let singles (m : ℕ) := m.primeFactors.filter (fun q => q ≠ 2 ∧ m.factorization q = 1)
  let ratio (p e : ℕ) : ℚ := 1 + 1/(p:ℚ)^e
  let shift (m p : ℕ) := 1 + p ^ m.factorization p
  let squareRatio (q : ℕ) : ℚ := 1 + 1/(q:ℚ)^2
  let simpleGain (q : ℕ) : ℚ := (1+1/(q:ℚ)) / squareRatio q
  have simpleGain_nonneg (p : ℕ) : 0 ≤ simpleGain p := by
    unfold simpleGain squareRatio
    positivity

  have simpleGain_antitone {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) :
      simpleGain q ≤ simpleGain p := by
    have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
    have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
    have hA : (0 : ℚ) < (p : ℚ)^2 + 1 := by positivity
    have hB : (0 : ℚ) < (q : ℚ)^2 + 1 := by positivity
    have gain (r : ℕ) (hr : 3 ≤ r) : simpleGain r = (r : ℚ) * (r + 1) / ((r : ℚ)^2 + 1) := by
      have hr' : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
      unfold simpleGain squareRatio
      field_simp
    rw [gain p hp, gain q (hp.trans hpq), div_le_div_iff₀ hB hA]
    have hfactor : (0 : ℚ) ≤ (q : ℚ) - p := by linarith
    have hpos : (0 : ℚ) ≤ (p : ℚ) * q - p - q - 1 := by
      nlinarith [mul_nonneg (show (0 : ℚ) ≤ (p : ℚ) - 3 by linarith)
        (show (0 : ℚ) ≤ (q : ℚ) - 3 by linarith)]
    nlinarith [mul_nonneg hfactor hpos]


  let P := n.primeFactors
  let S := singles n
  let T := P.erase 2
  let e := n.factorization
  have hrat := ratio_prod hn hbal
  have hsplit : ratio 2 (e 2) * (∏ p ∈ T, ratio p (e p)) = 2 := by
    rw [mul_comm, Finset.prod_erase_mul _ _ h2, hrat]
  have ht (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hne⟩
  have hs : (T.filter (fun p => e p = 1)) = S := by
    ext p
    simp only [T, S, P, e, singles, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hl (p : ℕ) (hp : p ∈ T) :
      ratio p (e p) ≤ squareRatio p * (if e p = 1 then simpleGain p else 1) := by
    split_ifs with he
    · change 1 + (1:ℚ)/(p:ℚ)^(e p) ≤ squareRatio p * ((1+1/(p:ℚ))/squareRatio p)
      rw [he,pow_one,mul_div_cancel₀ _ (by dsimp only [squareRatio]; positivity)]
    · have hpos : 0 < e p := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸
        (Finset.mem_erase.mp hp).2) |> Nat.pos_of_ne_zero
      have h₂ : 2 ≤ e p := by omega
      have hpq : (1 : ℚ) ≤ p := by exact_mod_cast (ht p hp).1.one_lt.le
      unfold ratio squareRatio
      rw [mul_one]
      exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hpq h₂))
  have hupper := Finset.prod_le_prod (s := T)
    (f := fun p => ratio p (e p)) (g := fun p => squareRatio p *
      (if e p = 1 then simpleGain p else 1)) (fun p _ => by unfold ratio; positivity) hl
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, hs] at hupper
  have hS0 : 0 ≤ ∏ p ∈ S, simpleGain p := Finset.prod_nonneg fun p _ => simpleGain_nonneg p
  have hT := odd_square_bound T ht
  have hsum : (∏ p ∈ T, ratio p (e p)) ≤ (1219/1000)*(∏ p ∈ S, simpleGain p) := by
    exact hupper.trans (mul_le_mul_of_nonneg_right hT hS0)
  have hbin : ratio 2 (e 2) ≤ 1 + (1:ℚ)/2^6 := by
    unfold ratio
    exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) ha))
  have hb := mul_le_mul hbin hsum
    (Finset.prod_nonneg (by intro q _; unfold ratio; positivity)) (by norm_num)
  rw [hsplit] at hb
  obtain ⟨p₁,p₂,p₃,p₄,h12,h23,h34,hsort⟩ := sorted_four S h4
  have hP {p : ℕ} (hp : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩
  have h₁ : p₁ ∈ S := by simp [hsort]
  have h₂ : p₂ ∈ S := by simp [hsort]
  have h₃ : p₃ ∈ S := by simp [hsort]
  have h₄ : p₄ ∈ S := by simp [hsort]
  have d₁ : p₁ ∉ ({p₂,p₃,p₄}:Finset ℕ) := by simp; omega
  have d₂ : p₂ ∉ ({p₃,p₄}:Finset ℕ) := by simp; omega
  have d₃ : p₃ ∉ ({p₄}:Finset ℕ) := by simp; omega
  rw [hsort,Finset.prod_insert d₁,Finset.prod_insert d₂,Finset.prod_insert d₃,
    Finset.prod_singleton] at hb
  have spread {x : ℕ} (hx : x ∈ S) :
      x=3 ∨ x=5 ∨ x=7 ∨ x=11 ∨ x=13 ∨ x=17 ∨ x=19 ∨ 23 ≤ x := by
    by_cases high : 23 ≤ x
    · tauto
    have test : ∀ y ∈ Finset.range 23, Nat.Prime y → y ≠ 2 →
      y=3 ∨ y=5 ∨ y=7 ∨ y=11 ∨ y=13 ∨ y=17 ∨ y=19 := by decide
    have small := test x (Finset.mem_range.mpr (by omega)) (hP hx).1 (hP hx).2
    tauto
  have a1 := spread h₁
  have a2 := spread h₂
  have a3 := spread h₃
  have a4 := spread h₄
  have last : p₄ < 23 := by
    by_contra! hh
    have g1 := simpleGain_antitone (p := 3) (by decide) (show 3 ≤ p₁ by omega)
    have g2 := simpleGain_antitone (p := 5) (by decide) (show 5 ≤ p₂ by omega)
    have g3 := simpleGain_antitone (p := 7) (by decide) (show 7 ≤ p₃ by omega)
    have g4 := simpleGain_antitone (p := 23) (by decide) hh
    have gu := mul_le_mul g1 (mul_le_mul g2 (mul_le_mul g3 g4
      (simpleGain_nonneg p₄) (simpleGain_nonneg 7))
      (mul_nonneg (simpleGain_nonneg p₃) (simpleGain_nonneg p₄)) (simpleGain_nonneg 5))
      (mul_nonneg (simpleGain_nonneg p₂) (mul_nonneg (simpleGain_nonneg p₃) (simpleGain_nonneg p₄)))
      (simpleGain_nonneg 3)
    have hfinal := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left gu (by norm_num : (0:ℚ) ≤ 1219/1000))
      (by norm_num : (0:ℚ) ≤ 1 + 1/2^6)
    have hf := hb.trans hfinal
    norm_num [simpleGain,squareRatio] at hf
  let C : Finset ℕ := {3,5,7,11,13,17,19}
  have inC {x : ℕ} (h : x=3 ∨ x=5 ∨ x=7 ∨ x=11 ∨ x=13 ∨ x=17 ∨ x=19 ∨ 23 ≤ x) (hx : x<23) : x ∈ C := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]
    omega
  have verify : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C, a < b → b < c → c < d →
      (2:ℚ) ≤ (1 + 1/2^6)*((1219/1000)*(simpleGain a*(simpleGain b*(simpleGain c*simpleGain d)))) →
      a=3 ∧ b=5 ∧ c=7 ∧ (d=11 ∨ d=13 ∨ d=17 ∨ d=19) := by
    dsimp only [C,simpleGain,squareRatio]
    decide +kernel
  obtain ⟨rfl,rfl,rfl,hp4⟩ := verify p₁ (inC a1 (by omega)) p₂ (inC a2 (by omega))
    p₃ (inC a3 (by omega)) p₄ (inC a4 last) h12 h23 h34 hb
  have shares_three (t : ℕ) (ht : t∈S) (hne : 5 ≠ t) (hd : 3 ∣ 1+t) : False := by
    have hs₃ := (Finset.mem_filter.mp h₁).2.2
    have hs₅ := (Finset.mem_filter.mp h₂).2.2
    have hst := (Finset.mem_filter.mp ht).2.2
    apply two_suppliers_forbidden hn hbal Nat.prime_three (by decide) hs₃
      (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp ht).1 hne
    · rw [hs₅]; decide
    · simpa only [hst,pow_one] using hd
  rcases hp4 with rfl | rfl | rfl | rfl
  · exact (shares_three 11 h₄ (by decide) (by decide)).elim
  · exact hsort
  · exact (shares_three 17 h₄ (by decide) (by decide)).elim
  · exfalso
    by_cases small : e 2 = 6
    · have hs₅ := (Finset.mem_filter.mp h₂).2.2
      have hs₁₉ := (Finset.mem_filter.mp h₄).2.2
      apply two_suppliers_forbidden hn hbal (by decide : Nat.Prime 5) (by decide) hs₅
        h2 (Finset.mem_filter.mp h₄).1 (by decide)
      · change 5 ∣ 1+2^(e 2)
        rw [small]; decide
      · rw [hs₁₉]; decide
    · have lo : 7 ≤ n.factorization 2 := by change n.factorization 2 ≠ 6 at small; omega
      have bin7 : ratio 2 (e 2) ≤ 1+(1:ℚ)/2^7 := by
        unfold ratio
        exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (by norm_num)
          (pow_le_pow_right₀ (by norm_num) lo))
      have contradiction := mul_le_mul bin7 hsum
        (Finset.prod_nonneg (by intro q _; unfold ratio; positivity)) (by norm_num)
      rw [hsplit,hsort] at contradiction
      norm_num [Finset.prod_insert,simpleGain,squareRatio] at contradiction

end FourPrimeSupport

namespace FourPrimeResult
open scoped BigOperators
open FourPrimeSupport

set_option maxRecDepth 4096 in
/-- Three necessary restrictions for the four specified simple odd primes once v₂ reaches 14. -/
theorem restrictions {n : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (hc : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = ({3, 5, 7, 13} : Finset ℕ)) (ha : 14 ≤ n.factorization 2) :
    n.factorization 2 % 12 ≠ 6 ∧ n.factorization 11 = 2 ∧
      2 ≤ n.factorization 61 ∧
      (n.factorization 2 % 4 = 2 → n.factorization 19 = 2 ∧ 2 ≤ n.factorization 181) := by
  let e := n.factorization
  let R := (n.primeFactors.erase 2) \ ({3, 5, 7, 13} : Finset ℕ)
  let E := fun (i : Fin 4) (q : ℕ) =>
    if i = 0 then (if (q^2+1)%5 = 0 ∨ (q^2+1)%13 = 0 then 3 else 2)
    else if i = 1 then (if q=11 ∨ q=17 then 3 else 2)
    else if i = 2 then (if q=11 ∨ q=23 ∨ q=37 then 3 else 2)
    else (if q=19 ∨ (q^2+1)%5 = 0 then 3 else 2)
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hn := hyp.2.ne'
  have hbal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hyp).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn] at hbal
  have identity := exact_product hn hbal h2 hc
  have impossible (k : Fin 4) (hk : ∀ q ∈ R, E k q ≤ e q) : False := by
    have cert := FourPrimeNumerics.finite_certificate k
    have hE (q : ℕ) : 2 ≤ E k q := by
      dsimp only [E]
      split_ifs <;> decide
    have hb := FourPrimeBound.repeated_product R (fun q => e q) (E k) hE cert (by
      intro q hq
      obtain ⟨hp,hl,h13,_⟩ := base_constraints hn hc hq
      exact ⟨hp,hl,h13,hk q hq⟩)
    change (∏ q ∈ R, (1 + (1 : ℚ) / (q : ℚ) ^ (e q))) ≤ 10000 / 9847 at hb
    have low : (2:ℚ)^14 ≤ 2^e 2 := pow_le_pow_right₀ (by norm_num) ha
    have hu : (1 + (1 : ℚ) / (2 : ℚ) ^ (e 2)) ≤ 1 + (1:ℚ)/2^14 := by
      exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (by norm_num) low)
    have hpos : 0 ≤ (∏ q ∈ R, (1 + (1 : ℚ) / (q : ℚ) ^ (e q))) :=
      Finset.prod_nonneg (by intro q _; positivity)
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℚ) ≤ 128/65)) hb
      hpos (by norm_num)
    change (1 + (1 : ℚ) / (2 : ℚ) ^ (e 2)) * (128/65) * (∏ q ∈ R, (1 + (1 : ℚ) / (q : ℚ) ^ (e q))) = 2 at identity
    rw [identity] at hh
    norm_num at hh
  have hmod : n.factorization 2 % 12 ≠ 6 := by
    intro h
    apply impossible 0
    intro q hq
    exact (repeated_constraints hn hbal h2 hc h hq).2.2.2
  have h11 : n.factorization 11 = 2 := by
    by_contra h
    by_cases h17 : n.factorization 17 = 2
    · apply impossible 2
      intro q hq
      exact (square_constraints hn hbal h2 hc hq).2.1 h h17
    · apply impossible 1
      intro q hq
      exact (square_constraints hn hbal h2 hc hq).1 h h17
  have h61 : 2 ≤ n.factorization 61 :=
    covered_exponents (p := 11) (r := 61) hn hbal hc h11 (by norm_num) (by decide) (by decide) (by norm_num)
  refine ⟨hmod,h11,h61,?_⟩
  intro h4
  have h19 : n.factorization 19 = 2 := by
    by_contra h
    apply impossible 3
    intro q hq
    exact (square_constraints hn hbal h2 hc hq).2.2 h4 h
  exact ⟨h19,covered_exponents (p := 19) (r := 181) hn hbal hc h19 (by norm_num) (by decide) (by decide) (by norm_num)⟩

end FourPrimeResult

/-! Reconstruct the integer and its exact prime exponents from the fixed-core balance. -/
namespace FixedCoreRebuild
open scoped BigOperators

theorem valuation_prime_product {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hp => (hS p hp).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem build {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hcf : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    let n := (2^a*c)*(∏ p ∈ S,p)
    Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 = a ∧
      (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1) = S := by
  let b := 2^a*c
  let L := ∏ p ∈ S,p
  let n := b*L
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hc.pos.ne'
  have hL : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hn : n ≠ 0 := mul_ne_zero hb hL
  have hp (p : ℕ) (h : p ∈ S) := (hS p h).1
  have v (q : ℕ) : n.factorization q = b.factorization q + (if q ∈ S then 1 else 0) := by
    rw [show n = b*L by rfl, Nat.factorization_mul hb hL, Finsupp.add_apply,valuation_prime_product hp]
  have vb (q : ℕ) : b.factorization q = (if 2 = q then a else 0) + c.factorization q := by
    rw [show b=2^a*c by rfl,Nat.factorization_mul (by positivity) hc.pos.ne',
      Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply,Finsupp.single_apply,eq_comm]
  have b2 : 2 ∣ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
  have off2 : 2 ∉ S := fun h => (hS 2 h).2 b2
  have c2 : ¬2 ∣ c := hc.not_two_dvd_nat
  have v2 : n.factorization 2 = a := by
    rw [v,vb,if_neg off2,if_pos rfl,Nat.factorization_eq_zero_of_not_dvd c2,add_zero,add_zero]
  have fL : L.primeFactors=S := by
    ext q
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,valuation_prime_product hp]
    by_cases h : q∈S <;> simp [h]
  have support : n.primeFactors=b.primeFactors ∪ S := by
    rw [show n=b*L by rfl,Nat.primeFactors_mul hb hL,fL]
  have dis : Disjoint b.primeFactors S := Finset.disjoint_left.mpr fun p hpb hps =>
    (hS p hps).2 (Nat.dvd_of_mem_primeFactors hpb)
  have one (q : ℕ) (hq : q∈S) : n.factorization q=1 := by
    rw [v,if_pos hq,Nat.factorization_eq_zero_of_not_dvd (hS q hq).2,zero_add]
  have simple : (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1) = S := by
    ext q
    constructor
    · intro h
      obtain ⟨_,h2,h1⟩ := Finset.mem_filter.mp h
      by_contra hq
      rw [v,if_neg hq,vb,if_neg h2.symm,zero_add,add_zero] at h1
      have hm : q ∈ c.primeFactors := by
        rw [← Nat.support_factorization,Finsupp.mem_support_iff,h1]; decide
      have hh := hcf q hm
      omega
    · intro h
      exact Finset.mem_filter.mpr ⟨support ▸ Finset.mem_union_right _ h,
        fun eq => off2 (eq ▸ h),one q h⟩
  have bal : (∏ p ∈ n.primeFactors,(1+p^n.factorization p)) = 2*n := by
    rw [support,Finset.prod_union dis]
    have left : (∏ p ∈ b.primeFactors, (1+p^n.factorization p)) =
        ∏ p ∈ b.primeFactors, (1+p^b.factorization p) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [v,if_neg (fun h => Finset.disjoint_left.mp dis hq h),add_zero]
    have right : (∏ p ∈ S,(1+p^n.factorization p)) = ∏ p ∈ S,(1+p) := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [one q hq,pow_one]
    rw [left,right]
    exact hbal.trans (Nat.mul_assoc ..)
  have total := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn,bal] at total
  have hpfull : Erdos1052.IsUnitaryPerfect n := ⟨by omega,Nat.pos_of_ne_zero hn⟩
  exact ⟨hpfull,v2,simple⟩
end FixedCoreRebuild

/-! A simple factor of 5 excludes one binary-exponent progression. -/
namespace FourPrimeSupport

theorem excludes_ten_mod_twenty {n : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (h5 : n.factorization 5 = 1) : n.factorization 2 % 20 ≠ 10 := by
  intro hm
  let a := n.factorization 2
  have ht : a = 20*(a/20)+10 := by dsimp only [a]; omega
  have hr : (2^a)%25 = 24 := by
    conv_lhs => rw [ht, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hd : 25 ∣ 1+2^a := by omega
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have hn := hyp.2.ne'
  have bal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hyp).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn] at bal
  have prod : 25 ∣ 2*n := bal ▸ hd.trans (Finset.dvd_prod_of_mem
    (fun p => 1 + p^n.factorization p) h2)
  have dn : 5^2 ∣ n := (show Nat.Coprime 25 2 by decide).dvd_of_dvd_mul_left prod
  have exp := (show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization (n:=n) hn |>.mp dn
  omega
end FourPrimeSupport

/-! Exact fixed-core identities when precisely four odd primes occur once. -/
namespace FixedCoreFour
open scoped BigOperators
open Nat

theorem identities {a c : ℕ} {S : Finset ℕ} (ha : 6 ≤ a) (hc : Odd c)
    (hcf : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) (h4 : S.card = 4)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p)) :
    let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
    S = ({3,5,7,13} : Finset ℕ) ∧
      (2^a+1)*ordCompl[2] D = 65*c ∧ a = 6+D.factorization 2 ∧
      (a=6 → c=1) ∧ a%20 ≠ 10 ∧
      (14 ≤ a → a%12 ≠ 6 ∧ c.factorization 11 = 2 ∧ 2 ≤ c.factorization 61 ∧
      (a%4=2 → c.factorization 19=2 ∧ 2 ≤ c.factorization 181)) := by
  let n := (2^a*c)*(∏ p ∈ S,p)
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hpos : 0 < a := by omega
  have hD : D ≠ 0 := (Finset.prod_pos (by intros; positivity) : 0 < D).ne'
  obtain ⟨perfect,v2,simple⟩ := FixedCoreRebuild.build hpos hc hcf hS hbal
  change Erdos1052.IsUnitaryPerfect n at perfect
  change n.factorization 2 = a at v2
  change (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1) = S at simple
  have eqn := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect perfect).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod perfect.2.ne'] at eqn
  have two : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,v2]
    omega
  have canon := FourPrimeSupport.canonical_of_four perfect.2.ne' eqn two
    (v2 ▸ ha) (by rwa [simple])
  have sc : S=({3,5,7,13} : Finset ℕ) := simple.symm.trans canon
  have twoDvd : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 hpos.ne') _
  have oddPrimes (p : ℕ) (h : p∈S) : p.Prime ∧ p ≠ 2 :=
    ⟨(hS p h).1,fun eq => (hS p h).2 (eq ▸ twoDvd)⟩
  have hshift := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.odd_balance_eq hpos hc oddPrimes hbal
  change (2^a+1)*ordCompl[2] D*(∏ p ∈ S,ordCompl[2] (1+p))=c*(∏ p ∈ S,p) at hshift
  have prodC : (∏ p ∈ S,p)=1365 := by rw [sc]; decide
  have odds : (∏ p ∈ S,ordCompl[2] (1+p))=21 := by rw [sc]; decide +kernel
  rw [prodC,odds] at hshift
  have seed : (2^a+1)*ordCompl[2] D=65*c := by omega
  have shifted : (∏ p ∈ S,(1+p))=2688 := by rw [sc]; decide
  have eqD := hbal
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times hpos hc,
    shifted,prodC] at eqD
  change ((2^a+1)*D)*2688=(2*(2^a*c))*1365 at eqD
  have scaled : (2^a+1)*(64*D)=(65*c)*(2^a) := by nlinarith only [eqD]
  have pow0 : (2:ℕ)^a ≠ 0 := by positivity
  have oddSeed : ¬2 ∣ 2^a+1 := by have h := dvd_pow_self 2 hpos.ne'; omega
  have odd65 : Odd (65*c) := (show Odd 65 from ⟨32,rfl⟩).mul hc
  have v := congrArg (fun x : ℕ => x.factorization 2) scaled
  change ((2^a+1)*(64*D)).factorization 2 = ((65*c)*2^a).factorization 2 at v
  rw [Nat.factorization_mul (by positivity) (mul_ne_zero (by decide) hD),Finsupp.add_apply,
    Nat.factorization_mul (by decide : (64:ℕ) ≠ 0) hD,Finsupp.add_apply,
    Nat.factorization_mul (mul_ne_zero (by decide : (65:ℕ) ≠ 0) hc.pos.ne') pow0,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd oddSeed,
    Nat.factorization_eq_zero_of_not_dvd odd65.not_two_dvd_nat,
    show (64:ℕ).factorization 2=6 by decide +kernel,
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same] at v
  have outside (p : ℕ) (h2 : 2 ≠ p) (hs : p ∉ ({3,5,7,13} : Finset ℕ)) :
      n.factorization p = c.factorization p := by
    have nz : ∏ q ∈ S,q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q h => (hS q h).1.ne_zero
    have free : p ∉ S := sc ▸ hs
    change ((2^a*c)*(∏ q ∈ S,q)).factorization p = _
    rw [Nat.factorization_mul (mul_ne_zero pow0 hc.pos.ne') nz,Finsupp.add_apply,
      Nat.factorization_mul pow0 hc.pos.ne',Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_apply,if_neg h2,zero_add,
      FixedCoreRebuild.valuation_prime_product (fun q h => (hS q h).1),if_neg free,add_zero]
  have exponent : a = 6+D.factorization 2 := by simpa only [zero_add] using v.symm
  have atSix (six : a=6) : c=1 := by
    have equal := scaled
    rw [six] at equal
    norm_num at equal
    have eqD : D=c := by omega
    by_contra ne
    have nz := hc.pos
    have nonempty := Nat.nonempty_primeFactors.mpr (show 1<c by omega)
    have less : (∏ p ∈ c.primeFactors,p^c.factorization p) < D :=
      Finset.prod_lt_prod_of_nonempty (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
        (fun p _ => Nat.lt_add_of_pos_left (by decide : 0<1)) nonempty
    rw [OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hc.pos.ne',eqD] at less
    omega
  have h5 : 5 ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) :=
    canon ▸ (by decide : 5 ∈ ({3,5,7,13}:Finset ℕ))
  have avoid := FourPrimeSupport.excludes_ten_mod_twenty perfect (Finset.mem_filter.mp h5).2.2
  rw [v2] at avoid
  refine ⟨sc,seed,exponent,atSix,avoid,?_⟩
  intro high
  have rest := FourPrimeResult.restrictions perfect canon (v2 ▸ high)
  rw [v2,outside 11 (by decide) (by decide),outside 61 (by decide) (by decide),
    outside 19 (by decide) (by decide),outside 181 (by decide) (by decide)] at rest
  exact rest
end FixedCoreFour

/-! Six available powers of two force seven different odd primes at a=12. -/
namespace FixedCoreTwelve
open scoped BigOperators

theorem card_bound {c D : ℕ} (hc : Odd c)
    (sum : D=∏p∈c.primeFactors, (1+p^c.factorization p)) :
    c.primeFactors.card ≤ D.factorization 2 := by
  have hD : D ≠ 0 := by rw [sum]; exact (Finset.prod_pos (by intros; positivity)).ne'
  have shift (p : ℕ) (hp : p ∈ c.primeFactors) : 2 ∣ 1+p^c.factorization p := by
    have ne : p ≠ 2 := fun e => hc.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k,hk⟩ := (show Odd (p^c.factorization p) from ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two ne).pow)
    omega
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hD).mp
  rw [sum,← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ shift

/-- Bound a product given a fixed set of mandatory primes and a lower bound for every other component. -/
theorem capped_product {P A : Finset ℕ} {e g : ℕ → ℕ} {k m : ℕ}
    (card : P.card ≤ k) (sub : A ⊆ P) (hP : ∀ p ∈ P, 0 < p) (pos : 0 < m)
    (inside : ∀ p ∈ A, g p ≤ e p) (outside : ∀ p ∈ P, p ∉ A → m ≤ p^e p) :
    (∏ p ∈ P, (1+(1:ℚ)/(p:ℚ)^e p)) ≤
      (1+(1:ℚ)/m)^(k-A.card) * ∏ p ∈ A,(1+(1:ℚ)/(p:ℚ)^g p) := by
  let F := fun p : ℕ => 1+(1:ℚ)/(p:ℚ)^e p
  let b : ℚ := 1+1/(m:ℚ)
  have lower (p : ℕ) (h : p∈P) : (1:ℚ) ≤ p := by exact_mod_cast hP p h
  have positive (p : ℕ) (h : p∈P) : 0 ≤ F p := by unfold F; positivity
  have out : (∏ p ∈ P \ A,F p) ≤ b^(k-A.card) := calc
    _ ≤ ∏ _p ∈ P \ A,b := Finset.prod_le_prod (fun p h => positive p (Finset.mem_sdiff.mp h).1)
      (by
        intro p h
        obtain ⟨hp,ha⟩ := Finset.mem_sdiff.mp h
        have v : (m:ℚ) ≤ (p:ℚ)^e p := by exact_mod_cast outside p hp ha
        exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by exact_mod_cast pos) v))
    _ = b^(P \ A).card := Finset.prod_const _
    _ ≤ _ := by
      apply pow_le_pow_right₀ (show 1 ≤ b by unfold b; exact le_add_of_nonneg_right (by positivity))
      rw [Finset.card_sdiff_of_subset sub]
      omega
  have inn : (∏ p ∈ A,F p) ≤ ∏ p ∈ A,(1+(1:ℚ)/(p:ℚ)^g p) := by
    apply Finset.prod_le_prod (fun p h => positive p (sub h))
    intro p h
    have posp : (0:ℚ) < p := by exact_mod_cast hP p (sub h)
    exact add_le_add (le_refl 1) (one_div_le_one_div_of_le (pow_pos posp _)
      (pow_le_pow_right₀ (lower p (sub h)) (inside p h)))
  change (∏ p ∈ P,F p) ≤ _
  rw [← Finset.prod_sdiff (f:=F) sub]
  exact mul_le_mul out inn (Finset.prod_nonneg (fun p h => positive p (sub h)))
    (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exclude {c D : ℕ} (hc : Odd c) (hcf : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (off : ∀ p ∈ c.primeFactors, p ∉ ({3,5,7,13}:Finset ℕ))
    (sum : D=∏p∈c.primeFactors,(1+p^c.factorization p)) (v : D.factorization 2=6)
    (balance : 4097*D=4160*c) : False := by
  let P := c.primeFactors
  let e := c.factorization
  have cap : P.card ≤ 6 := (card_bound hc sum).trans_eq v
  have pr (p : ℕ) (h : p∈P) := Nat.prime_of_mem_primeFactors h
  have pos (p : ℕ) (h : p∈P) := (pr p h).pos
  have low (p : ℕ) (h : p∈P) (hsm : p<23) : p=11 ∨ p=17 ∨ p=19 := by
    have ne : p ≠ 2 := fun eq => hc.not_two_dvd_nat (eq ▸ Nat.dvd_of_mem_primeFactors h)
    have check : ∀ j ∈ Finset.range 23, j.Prime → j ≠ 2 → j ∉ ({3,5,7,13}:Finset ℕ) →
        j=11 ∨ j=17 ∨ j=19 := by decide
    exact check p (Finset.mem_range.mpr hsm) (pr p h) ne (off p h)
  have core_prod : (∏p∈P, (p:ℚ)^e p)=(c:ℚ) := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hc.pos.ne'
  have sum_prod : (∏p∈P, (1+(p:ℚ)^e p))=(D:ℚ) := by exact_mod_cast sum.symm
  have ratio : (∏p∈P, (1+(1:ℚ)/(p:ℚ)^e p))=4160/4097 := calc
    _ = ∏p∈P, ((1+(p:ℚ)^e p)/(p:ℚ)^e p) := Finset.prod_congr rfl (by
      intro p h
      have nz : (p:ℚ)^e p ≠ 0 := pow_ne_zero _ (by exact_mod_cast (pos p h).ne')
      rw [add_div,div_self nz,add_comm])
    _ = (D:ℚ)/c := by rw [Finset.prod_div_distrib,sum_prod,core_prod]
    _ = _ := by
      have h : ((4097:ℚ)*D)=4160*c := by exact_mod_cast balance
      apply (div_eq_div_iff (by exact_mod_cast hc.pos.ne') (by norm_num : (4097:ℚ)≠0)).mpr
      linarith
  have root {p : ℕ} (prime : p.Prime) (hd : p ∣ 4097) (notN : ¬p ∣ 4160) : p∈P :=
    Nat.mem_primeFactors.mpr ⟨prime,(prime.dvd_mul.mp
      (show p ∣ 4160*c by rw [← balance]; exact dvd_mul_of_dvd_left hd _)).resolve_left notN,hc.pos.ne'⟩
  have child {p r : ℕ} (hp : p∈P) (hr : r.Prime) (notN : ¬r ∣ 4160)
      (hd : r ∣ 1+p^e p) : r ∈ P := by
    have hD : r ∣ D := sum ▸ hd.trans (Finset.dvd_prod_of_mem (fun j => 1+j^e j) hp)
    have hdst : r ∣ 4160*c := balance ▸ dvd_mul_of_dvd_right hD _
    exact Nat.mem_primeFactors.mpr ⟨hr,(hr.dvd_mul.mp hdst).resolve_left notN,hc.pos.ne'⟩
  have m17 : 17∈P := root (by decide) (by decide) (by decide)
  have m241 : 241∈P := root (by decide) (by decide) (by decide)
  have sq (p : ℕ) (hp : p∈P) {t : ℕ} (h : t ≤ p) : t^2 ≤ p^(e p) :=
    (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (pos p hp) (hcf p hp))
  have member_of_square {p : ℕ} (h : e p=2) : p∈P := by
    rw [show P = c.primeFactors by rfl,← Nat.support_factorization,Finsupp.mem_support_iff]
    change e p ≠ 0
    omega
  have e11 : e 11=2 := by
    by_contra miss
    let A : Finset ℕ := {17,241}
    have sub : A⊆P := by intro p hp; simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
    have outside (p : ℕ) (hp : p∈P) (free : p∉A) : 361 ≤ p^e p := by
      by_cases h : 19 ≤ p
      · exact sq p hp h
      obtain rfl | rfl | rfl := low p hp (by omega)
      · exact (show 361 ≤ 11^3 by decide).trans (Nat.pow_le_pow_right (by decide : 0<11) (show 3≤e 11 by have hh:=hcf 11 hp; change 2≤e 11 at hh; omega))
      · exact (free (by decide)).elim
      · omega
    have est := capped_product (A:=A) (e:=e) (g:=fun _ => 2) cap sub pos
      (by decide : 0<361) (fun p h => hcf p (sub h)) outside
    rw [ratio] at est
    norm_num [A,Finset.prod_insert] at est
  have m11 := member_of_square e11
  have m61 : 61∈P := child m11 (by decide) (by decide) (by rw [e11]; decide)
  have e17 : e 17=2 := by
    by_contra miss
    let A : Finset ℕ := {11,17,61,241}
    let g := fun p : ℕ => if p=17 then 3 else 2
    have sub : A⊆P := by intro p hp; simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have inside (p : ℕ) (h : p∈A) : g p ≤ e p := by
      have hh := hcf p (sub h)
      change 2≤e p at hh
      by_cases same : p=17
      · subst p; change 3 ≤ e 17; omega
      · simpa [g,same] using hh
    have outside (p : ℕ) (hp : p∈P) (free : p∉A) : 361 ≤ p^e p := by
      apply sq p hp (t:=19)
      by_contra! small
      rcases low p hp (by omega) with rfl | rfl | rfl <;> first | exact free (by decide) | omega
    have est := capped_product (A:=A) (e:=e) cap sub pos (by decide : 0<361) inside outside
    rw [ratio] at est
    norm_num [A,g,Finset.prod_insert] at est
  have m29 : 29∈P := child m17 (by decide) (by decide) (by rw [e17]; decide)
  have e19 : e 19=2 := by
    by_contra miss
    let A : Finset ℕ := {11,17,29,61,241}
    have sub : A⊆P := by intro p hp; simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    have outside (p : ℕ) (hp : p∈P) (free : p∉A) : 529 ≤ p^e p := by
      by_cases h : 23 ≤ p
      · exact sq p hp h
      rcases low p hp (by omega) with rfl | rfl | rfl
      · exact (free (by decide)).elim
      · exact (free (by decide)).elim
      · exact (show 529 ≤ 19^3 by decide).trans (Nat.pow_le_pow_right (by decide : 0<19) (show 3≤e 19 by have hh:=hcf 19 hp; change 2≤e 19 at hh; omega))
    have est := capped_product (A:=A) (e:=e) (g:=fun _ => 2) cap sub pos
      (by decide : 0<529) (fun p h => hcf p (sub h)) outside
    rw [ratio] at est
    norm_num [A,Finset.prod_insert] at est
  have m19 := member_of_square e19
  have m181 : 181∈P := child m19 (by decide) (by decide) (by rw [e19]; decide)
  have members : ({11,17,19,29,61,181,241}:Finset ℕ) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have seven := Finset.card_le_card members
  norm_num at seven
  omega
end FixedCoreTwelve

/-! The divisor-sum equalities at binary exponent eight are incompatible. -/
namespace FixedCoreEight
open scoped BigOperators

/-- The denominator gap 260−257 bounds a component in a two-factor identity. -/
theorem no_pair {x y : ℕ} (large : 66049 ≤ x) (eqn : 257*(1+x)*(1+y)=260*(x*y)) : False := by
  have eqZ : 257*(1+(x:ℤ))*(1+(y:ℤ))=260*((x:ℤ)*(y:ℤ)) := by exact_mod_cast eqn
  have hx : (66049:ℤ) ≤ x := by exact_mod_cast large
  have hy : (0:ℤ) ≤ y := by positivity
  have positive : 1 ≤ 3*(y:ℤ)-257 := by
    by_contra! h
    have le : 3*(y:ℤ) ≤ 257 := by omega
    nlinarith only [eqZ,hy,mul_le_mul_of_nonneg_left le (by positivity : (0:ℤ) ≤ x)]
  have fact : (3*(x:ℤ)-257)*(3*(y:ℤ)-257)=66820 := by nlinarith only [eqZ]
  have lower := mul_le_mul_of_nonneg_left positive (show 0 ≤ 3*(x:ℤ)-257 by omega)
  nlinarith only [hx,lower,fact]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem exclude {c D : ℕ} (hc : Odd c) (hcf : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hD : D = ∏ p ∈ c.primeFactors,(1+p^c.factorization p))
    (v : D.factorization 2 = 2) (balance : 257*D=260*c) : False := by
  let P := c.primeFactors
  let X := 257^c.factorization 257
  have pp : Nat.Prime 257 := by decide
  have dvdC : 257 ∣ c := (pp.dvd_mul.mp (show 257 ∣ 260*c by rw [← balance]; exact dvd_mul_right ..)).resolve_left (by decide)
  have member : 257 ∈ P := Nat.mem_primeFactors.mpr ⟨pp,dvdC,hc.pos.ne'⟩
  have large : 66049 ≤ X := Nat.pow_le_pow_right (by decide : 0<257) (hcf 257 member)
  have card : P.card ≤ 2 := (FixedCoreTwelve.card_bound hc hD).trans_eq v
  let T := P.erase 257
  have tcard : T.card+1=P.card := Finset.card_erase_add_one member
  have core_prod : X*(∏ p ∈ T,p^c.factorization p)=c :=
    (Finset.mul_prod_erase P (fun p => p^c.factorization p) member).trans
      (Nat.prod_factorization_pow_eq_self hc.pos.ne')
  have sum_prod : (1+X)*(∏ p ∈ T,(1+p^c.factorization p))=D :=
    (Finset.mul_prod_erase P (fun p => 1+p^c.factorization p) member).trans hD.symm
  by_cases empty : T=∅
  · rw [empty,Finset.prod_empty,mul_one] at core_prod sum_prod
    rw [← core_prod,← sum_prod] at balance
    omega
  · have ne := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show T.card=1 by omega)
    rw [hp,Finset.prod_singleton] at core_prod sum_prod
    apply no_pair (y:=p^c.factorization p) large
    rw [mul_assoc, sum_prod, core_prod]
    exact balance
end FixedCoreEight

namespace FixedCoreFour
open scoped BigOperators

/-- Up to binary exponent thirteen, the four-simple even case gives exactly the core of 87360. -/
theorem small_range {a c : ℕ} {S : Finset ℕ} (lo : 5 ≤ a) (hi : a ≤ 13) (even : Even a)
    (hc : Odd c) (hcf : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) (h4 : S.card=4)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p)) :
    a=6 ∧ c=1 ∧ S=({3,5,7,13}:Finset ℕ) := by
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have six : 6 ≤ a := by obtain ⟨j,hj⟩:=even; omega
  obtain ⟨support,_,exponent,atSix,avoid,_⟩ := identities six hc hcf hS h4 balance
  change a=6+D.factorization 2 at exponent
  have outside (p : ℕ) (hp : p∈c.primeFactors) : p ∉ ({3,5,7,13}:Finset ℕ) := fun h =>
    (hS p (support ▸ h)).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _)
  have prodC : (∏ p ∈ S,p)=1365 := by rw [support]; decide
  have shifts : (∏ p ∈ S,(1+p))=2688 := by rw [support]; decide
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega : 0<a) hc,
    shifts,prodC] at balance
  change ((2^a+1)*D)*2688=(2*(2^a*c))*1365 at balance
  have cases : a=6 ∨ a=8 ∨ a=10 ∨ a=12 := by obtain ⟨j,hj⟩:=even; omega
  rcases cases with h | h | h | h
  · exact ⟨h,atSix h,support⟩
  · rw [h] at balance exponent
    norm_num at balance
    exact (FixedCoreEight.exclude hc hcf rfl (by omega : D.factorization 2=2) (by omega)).elim
  · omega
  · rw [h] at balance exponent
    norm_num at balance
    exact (FixedCoreTwelve.exclude hc hcf outside rfl (by omega : D.factorization 2=6) (by omega)).elim
end FixedCoreFour

/-! Evaluate the unitary divisor product without enumerating 87360 potential divisors. -/
namespace FourPrimeExample
open scoped BigOperators

set_option maxRecDepth 12000 in
theorem known_value : Erdos1052.IsUnitaryPerfect 87360 ∧
    (87360:ℕ).factorization 2 = 6 ∧
    ((87360:ℕ).primeFactors.filter (fun p => p ≠ 2 ∧ (87360:ℕ).factorization p = 1)) =
      ({3,5,7,13} : Finset ℕ) := by
  have hn : (87360:ℕ) ≠ 0 := by decide
  have total := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn] at total
  have computed : (∏ p ∈ (87360:ℕ).primeFactors, (1 + p ^ (87360:ℕ).factorization p)) = 174720 := by
    decide +kernel
  rw [computed] at total
  exact ⟨⟨by omega,by decide⟩,by decide +kernel,by decide +kernel⟩

end FourPrimeExample

/-! An explicit bound for components of a multiplicative unit-fraction identity. -/
namespace FixedCoreGap
open scoped BigOperators

/-- Integer form of the union bound for the products of x/(x+1). -/
theorem product_difference (T : Finset ℕ) (m : ℕ) (hm : ∀ x ∈ T, m ≤ x) :
    (m+1)*(∏ x ∈ T, (x+1)) ≤ (m+1)*(∏ x ∈ T, x) + T.card*(∏ x ∈ T, (x+1)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    have hl := hm x (Finset.mem_insert_self x T)
    have h := ih (fun y hy => hm y (Finset.mem_insert_of_mem hy))
    let P := ∏ y ∈ T, (y+1)
    let R := ∏ y ∈ T, y
    change (m+1)*P ≤ (m+1)*R+T.card*P at h
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    change (m+1)*((x+1)*P) ≤ (m+1)*(x*R)+(T.card+1)*((x+1)*P)
    nlinarith [Nat.mul_le_mul_left x h, Nat.mul_le_mul_right P hl, Nat.zero_le (T.card*P)]

theorem minimum_bound (T : Finset ℕ) (t : T.Nonempty) (N D : ℕ)
    (hD : 0 < D) (good : ∀ q ∈ T, 0 < q)
    (eqn : D * (∏ q ∈ T, (q+1)) = N * (∏ q ∈ T, q)) :
    T.min' t + 1 ≤ T.card*N := by
  let m := T.min' t
  let P := ∏ q ∈ T, (q+1)
  let R := ∏ q ∈ T, q
  have hdif := product_difference T m (fun q hq => Finset.min'_le T q hq)
  change (m+1)*P ≤ (m+1)*R + T.card*P at hdif
  change D*P = N*R at eqn
  have hp : 0 < P := Finset.prod_pos (by intro q _; omega)
  have hR : 0 < R := Finset.prod_pos good
  have hlt : R < P := Finset.prod_lt_prod_of_nonempty good (by intro q _; omega) t
  have hDN : D+1 ≤ N := by
    by_contra! h
    have hle : N ≤ D := by omega
    have lo := Nat.mul_le_mul_right R hle
    have hi := Nat.mul_lt_mul_of_pos_left hlt hD
    omega
  have cancel : ((m+1)*N)*P ≤ ((m+1)*D+T.card*N)*P := calc
    _ = N*((m+1)*P) := by ring
    _ ≤ N*((m+1)*R+T.card*P) := Nat.mul_le_mul_left N hdif
    _ = (m+1)*(N*R)+(T.card*N)*P := by ring
    _ = _ := by rw [← eqn]; ring
  have small := Nat.le_of_mul_le_mul_right cancel hp
  nlinarith [Nat.mul_le_mul_left (m+1) hDN]

/-- With at most j+1 elements and at most K elements, each component is bounded
by the 2^j-th power of KN. The same K can be retained when removing a minimum. -/
theorem component_bound (j K : ℕ) :
    ∀ (T : Finset ℕ) (N D : ℕ), T.card ≤ K → T.card ≤ j+1 →
      0 < D → (∀ q ∈ T, 0 < q) →
      D * (∏ q ∈ T, (q+1)) = N * (∏ q ∈ T, q) →
      ∀ x ∈ T, x ≤ (K*N)^(2^j) := by
  induction j with
  | zero =>
    intro T N D hk hj hD good eqn x hx
    have t : T.Nonempty := ⟨x,hx⟩
    have hcard : T.card = 1 := by have hp := Finset.card_pos.mpr t; omega
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hcard
    have heq : x = T.min' t := by
      have hmin := Finset.min'_mem T t
      have hxz := Finset.mem_singleton.mp ((Finset.ext_iff.mp hz x).mp hx)
      have hmz := Finset.mem_singleton.mp ((Finset.ext_iff.mp hz (T.min' t)).mp hmin)
      exact hxz.trans hmz.symm
    have hm := minimum_bound T t N D hD good eqn
    have hkn := Nat.mul_le_mul_right N hk
    simpa only [pow_zero,pow_one] using (show x ≤ K*N by omega)
  | succ j ih =>
    intro T N D hk hj hD good eqn x hx
    have t : T.Nonempty := ⟨x,hx⟩
    let m := T.min' t
    have hmT : m ∈ T := Finset.min'_mem T t
    have hl := minimum_bound T t N D hD good eqn
    have hm : m ≤ K*N := (show m ≤ T.card*N by dsimp only [m]; omega).trans
      (Nat.mul_le_mul_right N hk)
    by_cases same : x=m
    · rw [same]
      exact hm.trans (Nat.le_pow (by positivity))
    · let U := T.erase m
      have hxU : x ∈ U := Finset.mem_erase.mpr ⟨same,hx⟩
      have hcard : U.card+1=T.card := Finset.card_erase_add_one hmT
      have hnext : (D*(m+1))*(∏ q ∈ U, (q+1)) = (N*m)*(∏ q ∈ U, q) := by
        rw [mul_assoc,mul_assoc,Finset.mul_prod_erase T (fun q => q+1) hmT,
          Finset.mul_prod_erase T (fun q => q) hmT]
        exact eqn
      have bound := ih U (N*m) (D*(m+1)) (by omega) (by omega)
        (by positivity) (fun q h => good q (Finset.mem_erase.mp h).2) hnext x hxU
      have sq : K*(N*m) ≤ (K*N)^2 := by
        rw [← mul_assoc,pow_two]
        exact Nat.mul_le_mul_left _ hm
      calc
        x ≤ (K*(N*m))^(2^j) := bound
        _ ≤ ((K*N)^2)^(2^j) := Nat.pow_le_pow_left sq _
        _ = (K*N)^(2^(j+1)) := by rw [← pow_mul, pow_succ, Nat.mul_comm 2]
end FixedCoreGap

/-! A quantitative bound for the components of a completion of a fixed odd core. -/
namespace FixedCoreGap
open scoped BigOperators
/-- For a fixed core c and k simple primes, the binary component has an explicit upper bound. -/
theorem binary_component_bound {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p)) :
    2^a ≤ ((S.card+1)*(2*c))^(2^S.card) := by
  let Q := insert (2^a) S
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have absent : 2^a ∉ S := fun h => (hS (2^a) h).2 (dvd_mul_right _ _)
  have cardQ : Q.card = S.card+1 := Finset.card_insert_of_notMem absent
  have hD : 0<D := Finset.prod_pos (by intros; positivity)
  have good : ∀ x ∈ Q, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hm
    · positivity
    · exact (hS x hm).1.pos
  have eqn : D*(∏ q ∈ Q,(q+1)) = (2*c)*(∏ q ∈ Q,q) := by
    rw [show Q=insert (2^a) S by rfl,Finset.prod_insert absent,Finset.prod_insert absent]
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at hbal
    change ((2^a+1)*D)*(∏ q ∈ S,(1+q)) = (2*(2^a*c))*(∏ q ∈ S,q) at hbal
    calc
      _ = ((2^a+1)*D)*(∏ q ∈ S,(1+q)) := by simp only [Nat.add_comm 1]; ring
      _ = _ := hbal.trans (by ring)
  exact component_bound S.card (S.card+1) Q (2*c) D cardQ.le cardQ.le hD good
    eqn (2^a) (Finset.mem_insert_self _ _)
end FixedCoreGap

/-! Large simple prime factors in the descendants of the largest seed prime. -/
namespace FixedCoreChain
open scoped BigOperators

theorem divisor_with_large_prime {S : Finset ℕ} {m c B : ℕ} (hc : 0<c)
    (hS : ∀ p ∈ S, p.Prime) (big : c*(B+1)^(B+1) < m)
    (hd : m ∣ c*(∏ p ∈ S,p)) : ∃ r ∈ S, B < r ∧ r ∣ m := by
  classical
  by_contra! no
  let T := S.filter (fun p => p ≤ B)
  let U := S.filter (fun p => ¬p ≤ B)
  have cop : m.Coprime (∏ p ∈ U,p) := Nat.Coprime.prod_right (by
    intro p hp
    obtain ⟨hpS,hpB⟩ := Finset.mem_filter.mp hp
    exact ((hS p hpS).coprime_iff_not_dvd.mpr (no p hpS (by omega))).symm)
  have split := Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ B) (fun p => p)
  change (∏ p ∈ T,p)*(∏ p ∈ U,p) = _ at split
  rw [← split, ← Nat.mul_assoc] at hd
  have small := cop.dvd_of_dvd_mul_right hd
  have posT : 0 < ∏ p ∈ T,p :=
    Finset.prod_pos fun p hp => (hS p (Finset.mem_filter.mp hp).1).pos
  have le := Nat.le_of_dvd (Nat.mul_pos hc posT) small
  have sub : T ⊆ Finset.range (B+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
  have card : T.card ≤ B+1 := (Finset.card_le_card sub).trans_eq (Finset.card_range _)
  have prod_le : (∏ p ∈ T,p) ≤ (B+1)^(B+1) := calc
    _ ≤ ∏ _p ∈ T,(B+1) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p h => (Finset.mem_filter.mp h).2.trans (Nat.le_succ _))
    _ = (B+1)^T.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) card
  exact (not_lt_of_ge (le.trans (Nat.mul_le_mul_left c prod_le))) big

theorem largest_seed {S : Finset ℕ} {a c D q : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hq : q∈S) (top : ∀ p ∈ S,p ≤ q) (hD : 0<D) (large : D<q)
    (bal : ((2^a+1)*D)*(∏ p ∈ S,(1+p)) = 2^(a+1)*(c*(∏ p ∈ S,p))) :
    q ∣ 2^a+1 := by
  have prime := (hS q hq).1
  have hd : q ∣ ((2^a+1)*D)*(∏ p ∈ S,(1+p)) := bal ▸ dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _) _
  have free : ¬ q ∣ ∏ p ∈ S,(1+p) := by
    intro hit
    obtain ⟨p,hp,hdiv⟩ := (prime.prime.dvd_finsetProd_iff (fun p : ℕ => 1+p)).mp hit
    obtain ⟨k,hk⟩ := (hS p hp).1.odd_of_ne_two (hS p hp).2
    have he : 1+p=2*(k+1) := by omega
    rw [he] at hdiv
    have htwo : ¬q ∣ 2 := fun d => (hS q hq).2
      (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left prime.ne_one)
    have hle := Nat.le_of_dvd (Nat.succ_pos k) ((prime.dvd_mul.mp hdiv).resolve_left htwo)
    have qp := prime.two_le
    have pq := top p hp
    omega
  exact (prime.dvd_mul.mp ((prime.dvd_mul.mp hd).resolve_right free)).resolve_right
    (fun d => (not_lt_of_ge (Nat.le_of_dvd hD d)) large)

theorem large_child {S : Finset ℕ} {a c D p B : ℕ} (hc : 0<c)
    (hS : ∀ q ∈ S, q.Prime) (hp : p∈S) (res : p%4=1)
    (large : 2*c*(B+1)^(B+1) < p)
    (bal : ((2^a+1)*D)*(∏ q ∈ S,(1+q)) = 2^(a+1)*(c*(∏ q ∈ S,q))) :
    ∃ r ∈ S, B < r ∧ r < p ∧ r ∣ (p+1)/2 := by
  let m := (p+1)/2
  have twice : 1+p = 2*m := by dsimp only [m]; omega
  have odd : Odd m := by
    rw [Nat.odd_iff]
    dsimp only [m]
    omega
  have hd : m ∣ ∏ q ∈ S,(1+q) := (show m ∣ 1+p by rw [twice]; exact dvd_mul_left ..).trans
    (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q) hp)
  have hdst : m ∣ 2^(a+1)*(c*(∏ q ∈ S,q)) := bal ▸ dvd_mul_of_dvd_right hd _
  have cop : m.Coprime (2^(a+1)) := (Nat.coprime_two_right.mpr odd).pow_right _
  have dm := cop.dvd_of_dvd_mul_left hdst
  have big : c*(B+1)^(B+1) < m := by
    rw [show 2*c*(B+1)^(B+1) = 2*(c*(B+1)^(B+1)) by ring] at large
    omega
  obtain ⟨r,hrs,hB,hr⟩ := divisor_with_large_prime hc hS big dm
  have hp2 := (hS p hp).two_le
  have hm0 : 0 < m := by omega
  have le := Nat.le_of_dvd hm0 hr
  exact ⟨r,hrs,hB,by omega,hr⟩
/-- Starting at the largest simple prime, follow large prime factors of the odd half-shifts.
The first large child either is 3 modulo 4 or in turn has a large child. -/
theorem high_chain {S : Finset ℕ} {a c D B : ℕ} (hc : 0<c) (hD : 0<D)
    (hB : D ≤ B) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (seed : ∀ p ∈ S, p ∣ 2^a+1 → p%4=1)
    (bal : ((2^a+1)*D)*(∏ q ∈ S,(1+q)) = 2^(a+1)*(c*(∏ q ∈ S,q))) :
    let L := B+1+2*c*(B+1)^(B+1)
    let M := L+1+2*c*(L+1)^(L+1)
    M+1<S.card →
      ∃ q∈S, (∀ p∈S,p≤q) ∧ q∣2^a+1 ∧ q%4=1 ∧
        ((∃ r∈S, B<r ∧ r<q ∧ r∣(q+1)/2 ∧ r%4=3 ∧ ¬r∣2^a+1) ∨
         (∃ r∈S, ∃ s∈S, B<s ∧ s<r ∧ r<q ∧ r∣(q+1)/2 ∧ r%4=1 ∧ s∣(r+1)/2)) := by
  let L := B+1+2*c*(B+1)^(B+1)
  let M := L+1+2*c*(L+1)^(L+1)
  change (M+1<S.card) → _
  intro high
  have nonempty := Finset.card_pos.mp (show 0<S.card by omega)
  let q := S.max' nonempty
  have hq : q∈S := Finset.max'_mem S nonempty
  have top (p : ℕ) (h : p∈S) : p≤q := Finset.le_max' S p h
  have large : M<q := by
    by_contra! hqM
    have sub : S ⊆ Finset.range (M+1) := fun p h => Finset.mem_range.mpr (by have hl:=top p h; omega)
    have bound := Finset.card_le_card sub
    rw [Finset.card_range] at bound
    omega
  have bl : B<L := by dsimp only [L]; omega
  have lm : L<M := by dsimp only [M]; omega
  have hseed := largest_seed hp hq top hD (hB.trans_lt (bl.trans (lm.trans large))) bal
  have qr := seed q hq hseed
  have hqcut : 2*c*(L+1)^(L+1)<q := by dsimp only [M] at large; omega
  obtain ⟨r,hrs,hrL,hrq,hrdiv⟩ := large_child hc (fun p h => (hp p h).1) hq qr hqcut bal
  refine ⟨q,hq,top,hseed,qr,?_⟩
  by_cases r3 : r%4=3
  · left
    exact ⟨r,hrs,bl.trans hrL,hrq,hrdiv,r3,fun h => by have r1:=seed r hrs h; omega⟩
  · right
    obtain ⟨k,hk⟩ := (hp r hrs).1.odd_of_ne_two (hp r hrs).2
    have r1 : r%4=1 := by omega
    have hrcut : 2*c*(B+1)^(B+1)<r := by dsimp only [L] at hrL; omega
    obtain ⟨s,hss,hsB,hsr,hsdiv⟩ := large_child hc (fun p h => (hp p h).1) hrs r1 hrcut bal
    exact ⟨r,hrs,s,hss,hsB,hsr,hrq,hrdiv,r1,hsdiv⟩

end FixedCoreChain

namespace FixedCoreChain
open scoped BigOperators

/-- Each simple prime occurs exactly once in the full product on the right. -/
theorem no_second_copy {S : Finset ℕ} {a c r : ℕ} (hc : 0 < c)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hr : r ∈ S) (hcore : ¬ r ∣ c) :
    ¬ r^2 ∣ 2^(a+1)*(c*(∏ q ∈ S,q)) := by
  let P := ∏ q ∈ S,q
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).1.ne_zero
  have vP : P.factorization r = 1 := by
    unfold P
    rw [Nat.factorization_prod (fun p h => (hp p h).1.ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun p h => by rw [(hp p h).1.factorization,Finsupp.single_apply]),
      Finset.sum_ite_eq' S r _, if_pos hr]
  have two : ¬ r ∣ 2 := fun d => (hp r hr).2
    (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left (hp r hr).1.ne_one)
  have powFree : ¬r ∣ 2^(a+1) := fun d => two ((hp r hr).1.dvd_of_dvd_pow d)
  have powPos : (2:ℕ)^(a+1) ≠ 0 := by positivity
  intro d
  have hv := ((hp r hr).1.pow_dvd_iff_le_factorization
    (mul_ne_zero powPos (mul_ne_zero hc.ne' hP))).mp d
  rw [Nat.factorization_mul powPos (mul_ne_zero hc.ne' hP),Finsupp.add_apply,
    Nat.factorization_mul hc.ne' hP,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd powFree,
    Nat.factorization_eq_zero_of_not_dvd hcore,vP] at hv
  omega

/-- A prime that divides a simple prime's shift has only that source. -/
theorem unique_child {S : Finset ℕ} {a c D r p : ℕ} (hc : 0 < c)
    (hp : ∀ t ∈ S, t.Prime ∧ t ≠ 2) (hr : r ∈ S) (hcore : ¬r ∣ c)
    (hpS : p ∈ S) (he : r ∣ (p+1)/2)
    (bal : ((2^a+1)*D)*(∏ q ∈ S,(1+q)) = 2^(a+1)*(c*(∏ q ∈ S,q))) :
    ¬r ∣ 2^a+1 ∧ (∀ t ∈ S, r ∣ 1+t → t=p) := by
  let shift := fun x : ℕ => 1+x
  obtain ⟨k,hk⟩ := (hp p hpS).1.odd_of_ne_two (hp p hpS).2
  have hhalf : (p+1)/2 ∣ shift p := ⟨2,by dsimp only [shift]; omega⟩
  have he' := he.trans hhalf
  have square := no_second_copy (a:=a) hc hp hr hcore
  constructor
  · intro hs
    have e := Nat.mul_dvd_mul (dvd_mul_of_dvd_left hs D)
      (he'.trans (Finset.dvd_prod_of_mem shift hpS))
    exact square (by rw [pow_two,← bal]; exact e)
  · intro t ht hd
    by_contra ne
    have ht' := Finset.mem_erase.mpr ⟨ne,ht⟩
    have hpair := Nat.mul_dvd_mul he' (hd.trans (Finset.dvd_prod_of_mem shift ht'))
    rw [Finset.mul_prod_erase S shift hpS] at hpair
    exact square (by rw [pow_two,← bal]; exact dvd_mul_of_dvd_right hpair _)

end FixedCoreChain

/-- Bound the simple support in the terminal residue-three case. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
      let B := max c D
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      14 ≤ a → Even a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) →
      (∃ q ∈ S, (∀ t ∈ S, t ≤ q) ∧ q ∣ 2^a+1 ∧ ¬q^2 ∣ 2^a+1 ∧ q%4=1 ∧
        ∃ r ∈ S, B < r ∧ r < q ∧ r ∣ (q+1)/2 ∧ r%4=3 ∧
          ¬r ∣ 2^a+1 ∧ (∀ t ∈ S, r ∣ 1+t → t=q)) → S.card ≤ K

/-- Bound the simple support when two successive unique sources are prescribed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
      let B := max c D
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      14 ≤ a → Even a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) →
      (∃ q ∈ S, (∀ t ∈ S, t ≤ q) ∧ q ∣ 2^a+1 ∧ ¬q^2 ∣ 2^a+1 ∧ q%4=1 ∧
        ∃ r ∈ S, ∃ s ∈ S, B < s ∧ s < r ∧ r < q ∧ r ∣ (q+1)/2 ∧ r%4=1 ∧
          s ∣ (r+1)/2 ∧ ¬r ∣ 2^a+1 ∧ (∀ t ∈ S, r ∣ 1+t → t=q) ∧
          ¬s ∣ 2^a+1 ∧ (∀ t ∈ S, s ∣ 1+t → t=r)) → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R3.H2 := by
  intro first second c hc hcf
  obtain ⟨K₁,h₁⟩ := first c hc hcf
  obtain ⟨K₂,h₂⟩ := second c hc hcf
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let B := max c D
  let L := B+1+2*c*(B+1)^(B+1)
  let M := L+1+2*c*(L+1)^(L+1)
  let K := max (M+1) (max K₁ K₂)
  let smallA := max 13 (6+D.factorization 2)
  refine ⟨max smallA (((K+1)*(2*c))^(2^K)),?_⟩
  intro a S
  dsimp only
  intro ha even h4 sub hp balance
  have six : 6 ≤ a := by obtain ⟨j,hj⟩ := even; omega
  by_cases four : S.card = 4
  · by_cases small : a ≤ 13
    · obtain ⟨value,_,_⟩ := FixedCoreFour.small_range ha small even hc hcf hp four balance
      exact (value.le.trans (by decide : 6 ≤ 13)).trans
        ((le_max_left 13 (6+D.factorization 2)).trans (le_max_left ..))
    · obtain ⟨_,_,exponent,_⟩ := FixedCoreFour.identities six hc hcf hp four balance
      exact (show a ≤ 6+D.factorization 2 from exponent.le).trans
        ((le_max_right 13 (6+D.factorization 2)).trans (le_max_left ..))
  by_cases low : a ≤ 13
  · exact low.trans ((le_max_left 13 (6+D.factorization 2)).trans (le_max_left ..))
  have high : 14 ≤ a := by omega
  have many : 5 ≤ S.card := by omega
  have hD : 0 < D := Finset.prod_pos (by intros; positivity)
  have twoDvd : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) _
  have oddPrimes (p : ℕ) (h : p∈S) : p.Prime ∧ p ≠ 2 :=
    ⟨(hp p h).1,fun eq => (hp p h).2 (eq ▸ twoDvd)⟩
  have coreFree (p : ℕ) (h : p∈S) : ¬p ∣ c := fun d =>
    (hp p h).2 (dvd_mul_of_dvd_right d _)
  have bal : ((2^a+1)*D)*(∏ p ∈ S,(1+p)) = 2^(a+1)*(c*(∏ p ∈ S,p)) := by
    have h := balance
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega : 0<a) hc] at h
    exact h.trans (by rw [pow_succ]; ring)
  have seed (p : ℕ) (h : p∈S) (d : p ∣ 2^a+1) : p%4=1 :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3.even_seed_residue
      (oddPrimes p h).1 (oddPrimes p h).2 even d
  have card : S.card ≤ K := by
    by_cases small : S.card ≤ M+1
    · exact small.trans (le_max_left ..)
    obtain ⟨q,hq,top,qd,qr,fork⟩ := FixedCoreChain.high_chain (B:=B) hc.pos hD
      (le_max_right c D) oddPrimes seed bal (Nat.lt_of_not_ge small)
    have exactRoot : ¬q^2 ∣ 2^a+1 := fun d =>
      FixedCoreChain.no_second_copy (a:=a) hc.pos oddPrimes hq (coreFree q hq)
        (bal ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d D) _)
    rcases fork with ⟨r,hr,br,rq,rd,r3,_⟩ | ⟨r,hr,s,hs,bs,sr,rq,rd,r1,sd⟩
    · have child := FixedCoreChain.unique_child hc.pos oddPrimes hr (coreFree r hr) hq rd bal
      exact (h₁ a S high even many sub hp balance ⟨q,hq,top,qd,exactRoot,qr,
        r,hr,br,rq,rd,r3,child⟩).trans ((le_max_left K₁ K₂).trans (le_max_right ..))
    · have rChild := FixedCoreChain.unique_child hc.pos oddPrimes hr (coreFree r hr) hq rd bal
      have sChild := FixedCoreChain.unique_child hc.pos oddPrimes hs (coreFree s hs) hr sd bal
      exact (h₂ a S high even many sub hp balance ⟨q,hq,top,qd,exactRoot,qr,
        r,hr,s,hs,bs,sr,rq,rd,r1,sd,rChild.1,rChild.2,sChild⟩).trans
          ((le_max_right K₁ K₂).trans (le_max_right ..))
  have bound := FixedCoreGap.binary_component_bound (by omega : 0<a) hc hp balance
  have hbase := Nat.mul_le_mul_right (2*c) (Nat.add_le_add_right card 1)
  have hpos : 0 < (K+1)*(2*c) := Nat.mul_pos (by omega) (Nat.mul_pos (by decide) hc.pos)
  have finalBound : a ≤ ((K+1)*(2*c))^(2^K) := (show a < 2^a from Nat.lt_two_pow_self).le.trans (bound.trans ((Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right hpos (Nat.pow_le_pow_right (by decide) card))))

  exact finalBound.trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R3_H2_R1
