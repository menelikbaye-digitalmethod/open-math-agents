import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4

/-! Bound the largest simple odd prime using the unitary divisor product. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

/-- Bound the simple odd prime divisors supplied by the power of two. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      p ∣ 1 + 2 ^ n.factorization 2 → p ≤ B

/-- Bound the simple odd prime divisors supplied by a repeated odd prime power. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
        p ∣ 1 + q ^ n.factorization q → p ≤ B

/-- A largest simple odd prime cannot be supplied by another simple odd prime:
if it divides the latter prime plus one, it divides half that even number. -/
lemma largest_source {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : P ∈ n.primeFactors) (hodd : P ≠ 2)
    (hmax : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q ≤ P) :
    P ∣ 1 + 2 ^ n.factorization 2 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        P ∣ 1 + q ^ n.factorization q := by
  have hdiv : P ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) _
  have hprime := Nat.prime_of_mem_primeFactors hP
  obtain ⟨q, hq, hsource⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hdiv
  by_cases htwo : q = 2
  · subst q
    exact Or.inl hsource
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hpos := hqprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  by_cases hs : n.factorization q = 1
  · have hle := hmax q hq htwo hs
    rw [hs, pow_one] at hsource
    obtain ⟨k, hk⟩ := hqprime.odd_of_ne_two htwo
    rw [show 1 + q = 2 * (k + 1) by omega] at hsource
    have hnot : ¬ P ∣ 2 := fun h => hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hprime.ne_one)
    have hkdiv := (hprime.dvd_mul.mp hsource).resolve_left hnot
    have := Nat.le_of_dvd (by omega : 0 < k + 1) hkdiv
    have := hqprime.two_le
    omega
  · exact Or.inr ⟨q, hq, htwo, by omega, hsource⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨∑ p ∈ Finset.range (max A B + 1), (1 + p).factorization 2, fun n hn hns => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  apply Finset.sum_le_sum_of_subset
  intro p (hp : p ∈ S)
  let P := S.max' ⟨p, hp⟩
  have hP : P ∈ S := Finset.max'_mem _ _
  obtain ⟨hpf, hodd, hs⟩ := Finset.mem_filter.mp hP
  have hmax : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q ≤ P := by
    intro q hq htwo hsimple
    exact S.le_max' q (Finset.mem_filter.mpr ⟨hq, htwo, hsimple⟩)
  have hle : p ≤ P := S.le_max' p hp
  apply Finset.mem_range.mpr
  rcases largest_source hn hpf hodd hmax with h | ⟨q, hq, htwo, hrep, h⟩
  · have := hA n hn hns P hpf hodd hs h
    omega
  · have := hB n hn hns P hpf hodd hs q hq htwo hrep h
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3
