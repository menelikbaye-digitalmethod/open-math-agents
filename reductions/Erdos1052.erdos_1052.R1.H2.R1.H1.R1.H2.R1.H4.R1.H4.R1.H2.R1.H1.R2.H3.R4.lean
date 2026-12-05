import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3
-- Credit: @PetrouilFan

/-!
# A seed-structure bridge for the repeated-19 branch

The target is hypothesis H3 of the imported parent reduction: a uniform bound on
a = padicValNat 2 n for a unitary perfect n whose only repeated odd prime is 19,
with 32 dividing e, a = 2 mod 4, and the two residue exclusions on a. It stays open here.

H1 is the target with one substantive extra premise: the simple-prime support P of n
(the odd primes other than 19) contains 3 and 5, no member of P has 5 as a kept parent,
and 5 is the only member of P to which 3 is a kept parent. Deleting this premise
recovers the target word for word, while the hard uniform bound is still demanded, so
H1 is a genuine open weakening: not the bound asked for, not a constant, not a
restatement of the target and not an answer dependency.

H2 is a proved bridge from the imported parent. Its lemmas setup5, kernel_balance_one
and simple_of_unique_repeated show that the seed structure holds outright from
a = 2 mod 4 and the unique-repeated-19 hypothesis, with no hypothesis of the parent
reduction assumed. main feeds that proved seed structure into H1 and returns the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

/-- Proved bridge: a = 2 mod 4 forces the simple primes 3 and 5 and pins the parents of 3. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    padicValNat 2 n % 4 = 2 →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ))
    3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5)

/-- The bridge is proved outright from the imported parent, with no open hypothesis. -/
lemma seed_bridge : H2 := by
  intro n hn hS ha
  classical
  obtain ⟨h19n, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have h19pf : 19 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19), h19n, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h19pf (by decide : (19 : ℕ) ≠ 2) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  exact setup5 hP (by decide : Nat.Prime 19) (by decide : 7 ≤ 19) balance ha

/-- Open core: the target with the proved seed structure supplied as a premise. -/
def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ))
     3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5)) →
    padicValNat 2 n ≤ A

/-- Apply the open core at the seed structure supplied by the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H3 := by
  rintro ⟨A, h⟩ h2
  refine ⟨A, fun n hn hS he h20 h28 h4 => ?_⟩
  exact h n hn hS he h20 h28 h4 (h2 n hn hS h4)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4
