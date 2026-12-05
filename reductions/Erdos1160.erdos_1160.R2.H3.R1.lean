import OMAReductions.R_Erdos1160_erdos_1160_R2
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.R_Erdos1160_erdos_1160_R2_H3_R1

open scoped BigOperators

-- A reusable, kernel-computed ingredient for the upper range in H3.
set_option maxRecDepth 8192 in
lemma largeExponentComparison (m : Nat) (hm : 62 ≤ m) (ht : m < 300) :
    ∃ d r : Nat, d + r = m ∧ r ≤ d*(d+1)/2 ∧
      10^10*m^3 + (6*158496^2)*(2*m) ≤
        (6*158496^2)*(r*(d*(d+1)/2) - (d^2+r^2)) := by
  let test := fun i : Nat =>
    let k := 62+i
    let d := 2*k/3
    let r := k-d
    decide (d+r=k ∧ r ≤ d*(d+1)/2 ∧
      10^10*k^3+(6*158496^2)*(2*k) ≤ (6*158496^2)*(r*(d*(d+1)/2)-(d^2+r^2)))
  have hall : (List.range 238).all test = true := by decide +kernel
  have hi : m-62 ∈ List.range 238 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hall (m-62) hi
  simp only [test, show 62+(m-62)=m by omega] at h
  exact ⟨_, _, of_decide_eq_true h⟩

-- Counting prime cyclic extensions along a composition series give the product bound. Central quotients
-- and generator rank give two additional bounds for powers of three.
def H1 : Prop :=
  let upper := fun (n m : ℕ) =>
    let primes := n.primeFactors
    let a := n.factorization
    let s := ∑ p ∈ primes, a p
    let orders := s.factorial / ∏ p ∈ primes, (a p).factorial
    let cross := fun (p q : ℕ) =>
      ∑ i ∈ Finset.range (a q), (q ^ (i + 1) - 1).factorization p
    let extensions := orders * ∏ p ∈ primes,
      p ^ (((a p) ^ 3 - a p) / 6 + a p * ∑ q ∈ primes.erase p, cross p q)
    let b := a 3
    let fixedRank := 2 + ∑ d ∈ Finset.Ico 2 b, 3 ^ (b * d * (b - d) / 2)
    let central := 9310 * 3 ^ (∑ j ∈ Finset.Ico 7 b, j * (j + 1) / 2)
    if m ≤ 10 then ([2, 5, 4, 15, 67, 16, 504] : List ℕ)[m - 4]?.getD 0
    else if n = 3 ^ b ∧ 7 ≤ b then min extensions (min fixedRank central)
    else extensions
  ∀ n m : ℕ, 4 ≤ m → m < 300 → Odd n → ¬ n.Prime →
    2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ upper n m

-- Abelian groups of distinct ranks provide m classes. Quadratic maps
-- between elementary abelian 2-groups provide the exponential term.
def H2 : Prop :=
  let lower := fun (m : ℕ) =>
    let exponent := (Finset.range (m + 1)).sup fun d =>
      let r := m - d
      r * (d * (d + 1) / 2 - r) - d ^ 2
    max m (2 ^ exponent)
  ∀ m : ℕ, 4 ≤ m → lower m ≤ Erdos1160.g (2 ^ m)

-- This comparison involves only natural numbers and the prime factorizations
-- of finitely many eligible orders; it contains no group-counting terms.
def H3 : Prop :=
  let upper := fun (n m : ℕ) =>
    let primes := n.primeFactors
    let a := n.factorization
    let s := ∑ p ∈ primes, a p
    let orders := s.factorial / ∏ p ∈ primes, (a p).factorial
    let cross := fun (p q : ℕ) =>
      ∑ i ∈ Finset.range (a q), (q ^ (i + 1) - 1).factorization p
    let extensions := orders * ∏ p ∈ primes,
      p ^ (((a p) ^ 3 - a p) / 6 + a p * ∑ q ∈ primes.erase p, cross p q)
    let b := a 3
    let fixedRank := 2 + ∑ d ∈ Finset.Ico 2 b, 3 ^ (b * d * (b - d) / 2)
    let central := 9310 * 3 ^ (∑ j ∈ Finset.Ico 7 b, j * (j + 1) / 2)
    if m ≤ 10 then ([2, 5, 4, 15, 67, 16, 504] : List ℕ)[m - 4]?.getD 0
    else if n = 3 ^ b ∧ 7 ≤ b then min extensions (min fixedRank central)
    else extensions
  let lower := fun (m : ℕ) =>
    let exponent := (Finset.range (m + 1)).sup fun d =>
      let r := m - d
      r * (d * (d + 1) / 2 - r) - d ^ 2
    max m (2 ^ exponent)
  ∀ n m : ℕ, 4 ≤ m → m < 300 → Odd n → ¬ n.Prime →
    2 ^ (m - 1) < n → n < 2 ^ m →
    upper n m ≤ lower m

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R2.H3 := by
  intro hUpper hLower hArith n m hm4 hm300 hnOdd hnComp hnLo hnHi
  exact (hUpper n m hm4 hm300 hnOdd hnComp hnLo hnHi).trans
    ((hArith n m hm4 hm300 hnOdd hnComp hnLo hnHi).trans (hLower m hm4))

end OMA.R_Erdos1160_erdos_1160_R2_H3_R1
