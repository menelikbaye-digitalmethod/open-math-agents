import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2
import Mathlib

/-!
For the branch with 5 present and 3 the only repeated odd prime, let P be
the largest ordinary prime. Every ordinary q+1 is even and smaller than
2P, so none supplies P. The two prime-power seeds are the only possible
sources. Since only one copy of P occurs in n, they cannot both supply it.

Writing a and e for the exponents of 2 and 3, the balance equation gives
a <= P+2: the binary seed is odd, the ternary seed has valuation at most
two, and the ordinary successor product divides (P+1)!. This gives an
effective reduction to the first exponent at which each seed base reaches
minus one modulo its largest supported prime. Residue assumptions below
are exactly the ones in the parent step.

Credit: @eilamc14. Uses the earlier kernel_balance_one of @adammcarter.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2

open Finset

-- A bounded first occurrence in the base-2 source.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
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
    ∀ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) →
    p ∣ 2^(padicValNat 2 n)+1 → ¬ p ∣ 3^(n.factorization 3)+1 → ∃ j ≤ K, p ∣ 2^j+1

-- A bounded first occurrence in the base-3 source.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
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
    ∀ p ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ p) →
    p ∣ 3^(n.factorization 3)+1 → ¬ p ∣ 2^(padicValNat 2 n)+1 → ∃ j ≤ K, p ∣ 3^j+1


theorem factor_three_seed (e : ℕ) : (1 + 3^e).factorization 2 ≤ 2 := by
  have residue : 3^e % 8 = 1 ∨ 3^e % 8 = 3 := by
    induction e with
    | zero => decide
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  by_contra! big
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show 1+3^e ≠ 0 by omega)).2 (show 3 ≤ (1+3^e).factorization 2 by omega)
  change 8 ∣ 1 + 3^e at h
  omega

theorem binary_budget {a e P : ℕ} (S : Finset ℕ)
    (bound : ∀ p ∈ S, p ≤ P)
    (bal : (2^a+1)*(1+3^e)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ S, p)) : a ≤ P+2 := by
  by_cases ha : a=0
  · omega
  have prime0 : (2^a+1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h : 2 ∣ 2^a := dvd_pow_self 2 ha
    omega
  have rhs : 2^(a+1) ∣ (2^a+1)*(1+3^e)*(∏ p ∈ S,(p+1)) := by
    rw [bal]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have nz : (∏ p ∈ S,(p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros; omega)
  have cost := (Nat.prime_two.pow_dvd_iff_le_factorization
    (show (2^a+1)*(1+3^e)*(∏ p ∈ S,(p+1)) ≠ 0 by positivity)).1 rhs
  rw [Nat.factorization_mul (by positivity) nz,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Finsupp.add_apply, prime0] at cost
  have sub : S ⊆ range (P+1) := fun q hq => mem_range.mpr (by have := bound q hq; omega)
  have fd := prod_dvd_prod_of_subset S (range (P+1)) (fun q => q+1) sub
  rw [← Nat.factorial_eq_prod_range_add_one] at fd
  have fbound := (Nat.factorization_le_iff_dvd nz (Nat.factorial_ne_zero _)).2 fd
  have linear := Nat.factorization_factorial_le_div_pred Nat.prime_two (P+1)
  have hp := fbound 2
  norm_num at linear
  have seed := factor_three_seed e
  omega

theorem max_source {a e P : ℕ} (S : Finset ℕ)
    (mem : P ∈ S) (prime : P.Prime) (large : 5 ≤ P)
    (odd : ∀ q ∈ S, Odd q) (bound : ∀ q ∈ S, q ≤ P)
    (bal : (2^a+1)*(1+3^e)*(∏ q ∈ S,(q+1)) =
      2^(a+1)*3^e*(∏ q ∈ S,q)) :
    P ∣ 2^a+1 ∨ P ∣ 1+3^e := by
  have hd : P ∣ (2^a+1)*(1+3^e)*(∏ q ∈ S,(q+1)) := by
    rw [bal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) mem) _
  rcases prime.dvd_mul.mp hd with h | h
  · exact prime.dvd_mul.mp h
  · obtain ⟨q, hq, hh⟩ := prime.prime.exists_mem_finset_dvd h
    have le := bound q hq
    have hpOdd := prime.odd_of_ne_two (by omega)
    obtain ⟨u, hu⟩ := hpOdd
    obtain ⟨v, hv⟩ := odd q hq
    obtain ⟨k, hk⟩ := hh
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    have hk2 : k ≠ 1 := by rintro rfl; simp at hk; omega
    have hl : 2*P ≤ P*k := by nlinarith [Nat.mul_le_mul_left P (show 2 ≤ k by omega)]
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨K, hK⟩ ⟨J, hJ⟩
  refine ⟨max (2^K) (3^J) + 3, ?_⟩
  intro n unit rep five exponent res3 res2
  have n0 := unit.2.ne'
  have mem5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, five, n0⟩
  have mem3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have simple : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → n.factorization q = 1 := by
    intro q hq q2 q3
    have pr := Nat.prime_of_mem_primeFactors hq
    have pos := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hq)
    by_contra! bad
    exact q3 ((rep q).mp ⟨pr, q2, (pr.pow_dvd_iff_le_factorization n0).2 (by omega)⟩)
  let S := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  obtain ⟨primes, bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    unit mem3 (by decide) simple
  change _ * _ * (∏ p ∈ S, (p+1)) = _ * _ * (∏ p ∈ S, p) at bal
  let P := n.primeFactors.max' ⟨5,mem5⟩
  have pFactor : P ∈ n.primeFactors := Finset.max'_mem _ _
  have biggest : ∀ q ∈ n.primeFactors, q ≤ P := fun q hq => Finset.le_max' _ q hq
  have large := biggest 5 mem5
  have pm : P ∈ S := by
    simp only [S, mem_filter, mem_erase, mem_singleton]
    exact ⟨⟨by omega, pFactor⟩, by omega⟩
  have bound : ∀ q ∈ S, q ≤ P := fun q hq =>
    biggest q (mem_of_mem_erase (mem_filter.mp hq).1)
  have budget := binary_budget S bound bal
  have src := max_source S pm (Nat.prime_of_mem_primeFactors pFactor) large
    (fun q hq => (primes q hq).1.odd_of_ne_two (primes q hq).2) bound bal
  have va : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [va] at budget src
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect unit, n0⟩
  have sub : ({2,3} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have seeds := prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul unit] at seeds
  simp only [prod_insert (show (2:ℕ) ∉ ({3} : Finset ℕ) by decide), prod_singleton, va] at seeds
  have pr := Nat.prime_of_mem_primeFactors pFactor
  have noSquare : ¬ P^2 ∣ 2*n := by
    rw [pr.pow_dvd_iff_le_factorization (by positivity), Nat.factorization_mul (by decide) n0,
      Finsupp.add_apply, simple P pFactor (by omega) (by omega),
      Nat.factorization_eq_zero_of_not_dvd (by
        intro h
        have := Nat.le_of_dvd (show 0 < 2 by decide) h
        omega)]
    decide
  have exclusive : ¬ (P ∣ 2^(padicValNat 2 n)+1 ∧ P ∣ 3^(n.factorization 3)+1) := by
    rintro ⟨left,right⟩
    rw [Nat.add_comm] at left right
    exact noSquare (by simpa only [pow_two] using (Nat.mul_dvd_mul left right).trans seeds)
  rcases src with h | h
  · obtain ⟨j, jle, hd⟩ := hK n unit rep five exponent res3 res2 P pFactor biggest h (fun z => exclusive ⟨h,z⟩)
    have upper := Nat.le_of_dvd (Nat.succ_pos _) hd
    have mono : 2^j ≤ 2^K := Nat.pow_le_pow_right (by decide) jle
    omega
  · obtain ⟨j, jle, hd⟩ := hJ n unit rep five exponent res3 res2 P pFactor biggest
      (by simpa only [Nat.add_comm] using h)
      (fun z => exclusive ⟨z,by simpa only [Nat.add_comm] using h⟩)
    have upper := Nat.le_of_dvd (Nat.succ_pos _) hd
    have mono : 3^j ≤ 3^J := Nat.pow_le_pow_right (by decide) jle
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2
