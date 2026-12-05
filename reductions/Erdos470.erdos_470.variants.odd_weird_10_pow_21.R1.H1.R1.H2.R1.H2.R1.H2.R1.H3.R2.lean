import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The exact high-valuation class and the remaining low-valuation search

This reduction retains the original subset-sum question for 3 <= v_3(b) < 17.
For v_3(b) >= 17, it asks for the classification of the primitive abundant
structural slice into two explicit integers. The two integers are proved here
to have the required excess subsets. Thus the high branch has a finite,
independently checkable classification target, without the original auxiliary
subset-sum conditions.

The classification was established in the accompanying research package by a
kernel-checked branch-and-bound certificate. Its one-file integration is a
separate submission, which must wait for this reduction to be merged.
No claim of a new odd-weird exclusion record is made: the ambient bound is
Fang's known result (arXiv:2207.12906). The explicit boundary values and their
subset witnesses are from the research package of Maurizio Parton and ChatGPT.
This route differs from the pending split in PR147246 at 3, 4, and 14.

Contributor: @parton69. Research and formalization with ChatGPT.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2

open Finset ArithmeticFunction

/-- The remaining valuations retain the exact original subset-sum target. -/
def H1 : Prop :=
∀ b q j : ℕ, 3 ≤ b.factorization 3 → b.factorization 3 < 17 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- The two values exhaust the high-valuation primitive-abundant slice. -/
def H2 : Prop :=
  ∀ b q j : ℕ, 17 ≤ b.factorization 3 → b.factorization 3 < 20 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    n = 588559703517797997645 ∨ n = 746118080608592159775

theorem sigma_mul_value {m n a b : ℕ} (hm : sigma 1 m = a) (hn : sigma 1 n = b)
    (hc : Nat.Coprime m n) : sigma 1 (m*n) = a*b :=
  (isMultiplicative_sigma.map_mul_of_coprime hc).trans (congrArg₂ (·*·) hm hn)

theorem sigma_one : sigma 1 588559703517797997645 = 1177119409828439960064 := by
  have h0 : sigma 1 (3^17) = 193710244 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  have h1 : sigma 1 (5^1) = 6 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (11^1) = 12 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (67^1) = 68 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (331^1) = 332 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 331)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (1933^2) = 3738423 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1933)]
    norm_num [Finset.sum_range_succ]
  have t4 : sigma 1 ((331^1) * (1933^2)) = (332 * 3738423) :=
    sigma_mul_value h4 h5
      (by decide +kernel : Nat.Coprime (331^1) (1933^2))
  have t3 : sigma 1 ((67^1) * ((331^1) * (1933^2))) = (68 * (332 * 3738423)) :=
    sigma_mul_value h3 t4
      (by decide +kernel : Nat.Coprime (67^1) ((331^1) * (1933^2)))
  have t2 : sigma 1 ((11^1) * ((67^1) * ((331^1) * (1933^2)))) = (12 * (68 * (332 * 3738423))) :=
    sigma_mul_value h2 t3
      (by decide +kernel : Nat.Coprime (11^1) ((67^1) * ((331^1) * (1933^2))))
  have t1 : sigma 1 ((5^1) * ((11^1) * ((67^1) * ((331^1) * (1933^2))))) = (6 * (12 * (68 * (332 * 3738423)))) :=
    sigma_mul_value h1 t2
      (by decide +kernel : Nat.Coprime (5^1) ((11^1) * ((67^1) * ((331^1) * (1933^2)))))
  have t0 : sigma 1 ((3^17) * ((5^1) * ((11^1) * ((67^1) * ((331^1) * (1933^2)))))) = (193710244 * (6 * (12 * (68 * (332 * 3738423))))) :=
    sigma_mul_value h0 t1
      (by decide +kernel : Nat.Coprime (3^17) ((5^1) * ((11^1) * ((67^1) * ((331^1) * (1933^2))))))
  calc
    sigma 1 588559703517797997645 = sigma 1 ((3^17) * ((5^1) * ((11^1) * ((67^1) * ((331^1) * (1933^2)))))) :=
      congrArg (sigma 1) (by norm_num)
    _ = (193710244 * (6 * (12 * (68 * (332 * 3738423))))) := t0
    _ = 1177119409828439960064 := by norm_num

theorem sigma_two : sigma 1 746118080608592159775 = 1492236162463657298688 := by
  have h0 : sigma 1 (3^17) = 193710244 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  have h1 : sigma 1 (5^2) = 31 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  have h2 : sigma 1 (17^1) = 18 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num [Finset.sum_range_succ]
  have h3 : sigma 1 (131^1) = 132 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 131)]
    norm_num [Finset.sum_range_succ]
  have h4 : sigma 1 (151^1) = 152 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151)]
    norm_num [Finset.sum_range_succ]
  have h5 : sigma 1 (829^2) = 688071 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 829)]
    norm_num [Finset.sum_range_succ]
  have t4 : sigma 1 ((151^1) * (829^2)) = (152 * 688071) :=
    sigma_mul_value h4 h5
      (by decide +kernel : Nat.Coprime (151^1) (829^2))
  have t3 : sigma 1 ((131^1) * ((151^1) * (829^2))) = (132 * (152 * 688071)) :=
    sigma_mul_value h3 t4
      (by decide +kernel : Nat.Coprime (131^1) ((151^1) * (829^2)))
  have t2 : sigma 1 ((17^1) * ((131^1) * ((151^1) * (829^2)))) = (18 * (132 * (152 * 688071))) :=
    sigma_mul_value h2 t3
      (by decide +kernel : Nat.Coprime (17^1) ((131^1) * ((151^1) * (829^2))))
  have t1 : sigma 1 ((5^2) * ((17^1) * ((131^1) * ((151^1) * (829^2))))) = (31 * (18 * (132 * (152 * 688071)))) :=
    sigma_mul_value h1 t2
      (by decide +kernel : Nat.Coprime (5^2) ((17^1) * ((131^1) * ((151^1) * (829^2)))))
  have t0 : sigma 1 ((3^17) * ((5^2) * ((17^1) * ((131^1) * ((151^1) * (829^2)))))) = (193710244 * (31 * (18 * (132 * (152 * 688071))))) :=
    sigma_mul_value h0 t1
      (by decide +kernel : Nat.Coprime (3^17) ((5^2) * ((17^1) * ((131^1) * ((151^1) * (829^2))))))
  calc
    sigma 1 746118080608592159775 = sigma 1 ((3^17) * ((5^2) * ((17^1) * ((131^1) * ((151^1) * (829^2)))))) :=
      congrArg (sigma 1) (by norm_num)
    _ = (193710244 * (31 * (18 * (132 * (152 * 688071))))) := t0
    _ = 1492236162463657298688 := by norm_num

theorem excess_one :
    ∃ s ⊆ (588559703517797997645 : ℕ).properDivisors.filter
      (fun d : ℕ => (d : ℤ) ≤ (sigma 1 588559703517797997645 : ℤ) - 2*588559703517797997645),
      (∑ d ∈ s, (d : ℤ)) = (sigma 1 588559703517797997645 : ℤ) - 2*588559703517797997645 := by
  rw [sigma_one]
  refine ⟨{2737519983405, 52875722295, 2367569655, 77503635, 2993895, 191367, 495, 27}, ?_, ?_⟩
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Nat.mem_properDivisors]
  · norm_num

theorem excess_two :
    ∃ s ⊆ (746118080608592159775 : ℕ).properDivisors.filter
      (fun d : ℕ => (d : ℤ) ≤ (sigma 1 746118080608592159775 : ℤ) - 2*746118080608592159775),
      (∑ d ∈ s, (d : ℤ)) = (sigma 1 746118080608592159775 : ℤ) - 2*746118080608592159775 := by
  rw [sigma_two]
  refine ⟨{1190799661725, 55157834925, 500998689, 14420349, 62175, 1275}, ?_, ?_⟩
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Nat.mem_properDivisors]
  · norm_num

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro lower classify b q j h3 h20 hb hq hq3 hcop hmax
  dsimp only
  intro hn ho ha hp hthree hmany
  by_cases high : 17 ≤ b.factorization 3
  · obtain h | h := classify b q j high h20 hb hq hq3 hcop hmax hn ho ha hp hthree hmany
    · intro _ _ _ _ _ _ _ _ _
      simpa only [h, Nat.cast_ofNat] using excess_one
    · intro _ _ _ _ _ _ _ _ _
      simpa only [h, Nat.cast_ofNat] using excess_two
  · exact lower b q j h3 (by omega) hb hq hq3 hcop hmax hn ho ha hp hthree hmany

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2
