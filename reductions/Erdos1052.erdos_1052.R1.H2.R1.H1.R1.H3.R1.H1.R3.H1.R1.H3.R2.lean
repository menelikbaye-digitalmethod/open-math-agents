import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1
import Mathlib

/-!
# Splitting the successor r + 1 by its factor shape

For a simple dominant child q of r + 1, the 2-adic part is at most four by
`two_component`. Either r + 1 is a dyadic times q alone, or another odd prime
s < q also divides r + 1. The cubic factor always divides 2^(3m) + 1, so the
hypothesis ¬ q ∣ 2^(3m) + 1 already keeps q off the cubic shell; this split is
on the geometry of r + 1 instead.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1_H3_R2

private theorem cubic_dvd_seed (m : ℕ) :
    (2 ^ m * (2 ^ m - 1) + 1) ∣ 2 ^ (3 * m) + 1 := by
  have id : (2 ^ m + 1) * (2 ^ m * (2 ^ m - 1) + 1) = 2 ^ (3 * m) + 1 := by
    rw [mul_comm 3 m, pow_mul]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero m (by decide : (2 : ℕ) ≠ 0))
    rw [hk]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  exact id ▸ dvd_mul_left (2 ^ m * (2 ^ m - 1) + 1) (2 ^ m + 1)

private theorem r1_binary_or_small {q r : ℕ} (_hq : q ∈ (r + 1).primeFactors)
    (greatest :
      ∀ p ∈ (r + 1).primeFactors, p ^ (r + 1).factorization p ≤ q) :
    (∀ p ∈ (r + 1).primeFactors, p = 2 ∨ p = q) ∨
      ∃ s ∈ (r + 1).primeFactors, s ≠ 2 ∧ s ≠ q ∧ s < q := by
  classical
  by_cases hbin : ∀ p ∈ (r + 1).primeFactors, p = 2 ∨ p = q
  · exact Or.inl hbin
  · push Not at hbin
    obtain ⟨s, hs, hs2, hsq⟩ := hbin
    have sp := Nat.prime_of_mem_primeFactors hs
    have hpow : s ^ (r + 1).factorization s ≤ q := greatest s hs
    have jpos := sp.factorization_pos_of_dvd (Nat.succ_ne_zero r) (Nat.dvd_of_mem_primeFactors hs)
    have hfac : 1 ≤ (r + 1).factorization s := jpos
    have sle : s ≤ q := by
      calc
        s = s ^ 1 := by simp
        _ ≤ s ^ (r + 1).factorization s := Nat.pow_le_pow_right sp.pos hfac
        _ ≤ q := hpow
    exact Or.inr ⟨s, hs, hs2, hsq, sle.lt_of_ne hsq⟩

/-- Bound q when r + 1 is only 2^a q with a ≤ 2. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n = 3 * m →
    (∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ^ 2 ∣ n) →
    let C := 2 ^ m * (2 ^ m - 1) + 1
    (∃ w ∈ C.primeFactors, w % 24 = 19 ∧ Odd ((2 ^ (3 * m) + 1).factorization w)) →
    ∀ r ∈ C.primeFactors, (∀ p ∈ C.primeFactors, p ≤ r) →
      (r % 24 = 1 ∨ r % 24 = 19) → n.factorization r = 1 →
      ∀ q ∈ (r + 1).primeFactors, 5 ≤ q → n.factorization q = 1 →
        (r + 1).factorization q = 1 →
        (∀ p ∈ (r + 1).primeFactors, p ^ (r + 1).factorization p ≤ q) →
        ¬ q ∣ 2 ^ (3 * m) + 1 →
        (2 ^ (3 * m) + 1) * (r + 1) * (q + 1) ∣ 2 * n →
        (∀ p ∈ (r + 1).primeFactors, p = 2 ∨ p = q) → q ≤ K

/-- Bound q when another odd prime s < q divides r + 1. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n → Odd m → padicValNat 2 n = 3 * m →
    (∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ^ 2 ∣ n) →
    let C := 2 ^ m * (2 ^ m - 1) + 1
    (∃ w ∈ C.primeFactors, w % 24 = 19 ∧ Odd ((2 ^ (3 * m) + 1).factorization w)) →
    ∀ r ∈ C.primeFactors, (∀ p ∈ C.primeFactors, p ≤ r) →
      (r % 24 = 1 ∨ r % 24 = 19) → n.factorization r = 1 →
      ∀ q ∈ (r + 1).primeFactors, 5 ≤ q → n.factorization q = 1 →
        (r + 1).factorization q = 1 →
        (∀ p ∈ (r + 1).primeFactors, p ^ (r + 1).factorization p ≤ q) →
        ¬ q ∣ 2 ^ (3 * m) + 1 →
        (2 ^ (3 * m) + 1) * (r + 1) * (q + 1) ∣ 2 * n →
        (∃ s ∈ (r + 1).primeFactors, s ≠ 2 ∧ s ≠ q ∧ s < q) → q ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1.H3 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨max K1 K2, fun n m hn hm ha extra witness r hr largest classes rsimple q hq five simpleQ expQ
      greatest absent joint => ?_⟩
  have shape := r1_binary_or_small hq greatest
  rcases shape with hbin | ⟨s, hs, hs2, hsq, slt⟩
  · exact (h1 n m hn hm ha extra witness r hr largest classes rsimple q hq five simpleQ expQ
      greatest absent joint hbin).trans (le_max_left _ _)
  · have hbound := h2 n m hn hm ha extra witness r hr largest classes rsimple q hq five simpleQ expQ
      greatest absent joint
    have hle : q ≤ K2 := hbound ⟨s, hs, hs2, hsq, slt⟩
    exact hle.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1_H3_R2