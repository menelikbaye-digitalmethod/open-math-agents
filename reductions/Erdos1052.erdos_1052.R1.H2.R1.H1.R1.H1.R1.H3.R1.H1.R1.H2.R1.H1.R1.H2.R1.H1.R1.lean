import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! The binary exponent has limited prime support when three is the only
repeated odd prime. Products over subsets of its prime support produce
separate factors congruent to three modulo four. Repeated index primes
congruent to zero or two modulo three contribute further alternating
quotients. Their charges all spend the same ternary exponent.
Related squarefree-index estimates occur in the ElevenSpecial (PR 45127) and
LeafArithmetic (PR 49716) reductions. PR 45886 gave the separate multiplicity budget. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ a : ℕ, Odd a → ∃ L : List ℕ,
    L.length = 2^a.primeFactors.card +
      ((a / a.primeFactors.prod id).primeFactorsList.filter (fun p => p%3≠1)).length ∧
    (∀ x∈L, x%4=3 ∨ x%3≠1) ∧ L.prod ∣ 2^a+1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ s : ℕ, s.Prime → s ≠ 2 → s^2 ∣ n → s=3) → Odd (padicValNat 2 n) →
    ∀ L : List ℕ, (∀ x∈L, x%4=3 ∨ x%3≠1) → L.prod ∣ 2^(padicValNat 2 n)+1 →
    L.length ≤ n.factorization 3

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 2 = 1 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 7 ∣ n → 41 ∣ n → ¬ 13 ∣ n →
    (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 5 ∣ q+1 ∧ ¬ 25 ∣ q+1) →
    let a := padicValNat 2 n
    2^a.primeFactors.card +
      ((a / a.primeFactors.prod id).primeFactorsList.filter (fun p => p%3≠1)).length ≤ 764 →
    ∀ p ∈ (padicValNat 2 n).primeFactors, p % 3 = 1 →
      p ^ (padicValNat 2 n).factorization p ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro packets budget bounded
  obtain ⟨A,cap⟩ := bounded
  refine ⟨A,?_⟩
  intro n up only3 three parity sieve five seven fortyone thirteen source
  let a := padicValNat 2 n
  have odd : Odd a := Nat.odd_iff.mpr parity
  obtain ⟨L,size,res,div⟩ := packets a odd
  have b := budget n up (fun s ps no ds => (only3 s).mp ⟨ps,no,ds⟩) odd L res div
  rw [size,three] at b
  exact cap n up only3 three parity sieve five seven fortyone thirteen source b

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
