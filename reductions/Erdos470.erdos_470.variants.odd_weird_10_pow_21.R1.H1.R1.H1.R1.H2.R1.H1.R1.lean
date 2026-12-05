import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Split the simple-final-prime case with five dividing the cofactor. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

/-- The exponent of five is at most one. -/
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → b.factorization 5 ≤ 1 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- The exponent of five is two. -/
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → b.factorization 5 = 2 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- The exponent of five belongs to the interval [3, 16). -/
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → 3 ≤ b.factorization 5 → b.factorization 5 < 16 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- The exponent of five is at least sixteen. -/
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → 16 ≤ b.factorization 5 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 b q hthree hfive
  by_cases high : 16 ≤ b.factorization 5
  · exact h4 b q hthree hfive high
  by_cases middle : 3 ≤ b.factorization 5
  · exact h3 b q hthree hfive middle (by omega)
  by_cases two : b.factorization 5 = 2
  · exact h2 b q hthree hfive two
  · exact h1 b q hthree hfive (by omega)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1
