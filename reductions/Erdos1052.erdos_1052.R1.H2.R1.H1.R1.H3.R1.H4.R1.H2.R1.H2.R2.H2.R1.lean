import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R2.H2
-- Credit: @builtfirst-ops

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

/-- Odd divisors of a prime-power component divide the unitary perfect number. -/
private theorem component_dvd' {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : d.Coprime 2)
    (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n :=
  hc.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd)

private theorem member_or_simple' {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) : p ∈ S ∨ n.factorization p = 1 := by
  by_cases he : n.factorization p = 1
  · exact Or.inr he
  · have hpos := hp.factorization_pos_of_dvd hn hd
    exact Or.inl ((hS p).2 ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn).2 (by omega)⟩)

/-- 18913 is a repeated prime of n. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    18913 ∈ S →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    padicValNat 2 n ≤ A

/-- 18913 is a simple prime of n: then 1 + 18913 = 2 * 7^2 * 193 forces
7 to be repeated and 193 to divide n. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    n.factorization 18913 = 1 → 7 ∈ S → 193 ∈ n.primeFactors →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier h8 fx fy _hx hy
  have hn0 : n ≠ 0 := hn.2.ne'
  have px : Nat.Prime 18913 := by norm_num
  have py : Nat.Prime 184417 := by norm_num
  have hydis : 184417 ∈ S ∨
      (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors) := by
    rcases member_or_simple' hn0 hS py (by decide) (Nat.dvd_of_mem_primeFactors fy) with h | h
    · exact Or.inl h
    · rcases hy with h' | ⟨h41, h173⟩
      · exact Or.inl h'
      · have h13 : 13 ∣ n := component_dvd' hn fy (by decide)
          (by rw [h, pow_one]; decide)
        exact Or.inr ⟨h, h41, h173,
          Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 13), h13, hn0⟩⟩
  rcases member_or_simple' hn0 hS px (by decide) (Nat.dvd_of_mem_primeFactors fx) with h | h
  · exact (hA n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h8 fx fy h hydis).trans
        (le_max_left _ _)
  · have h49 : 7 ^ 2 ∣ n := component_dvd' hn fx (by decide)
      (by rw [h, pow_one]; decide)
    have h7 : 7 ∈ S := (hS 7).2 ⟨by decide, by decide, h49⟩
    have h193 : 193 ∣ n := component_dvd' hn fx (by decide)
      (by rw [h, pow_one]; decide)
    have f193 : 193 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, h193, hn0⟩
    exact (hB n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h8 fx fy h h7 f193 hydis).trans
        (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1
