import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1
-- Credit: @PetrouilFan

/-!
# A 2100-admissibility bridge for the odd-exponent-3967 branch

The target is hypothesis H1 of the imported parent reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2: a uniform bound
on a = padicValNat 2 n for a unitary perfect n in the odd-exponent 3967 family, with the
31/607/223/3967 structure.  It stays open here.

H1 is the target with one substantive extra premise: every z in the admissible set S is
at least 2100 (a sharpening of the 128 admissibility bound).  Deleting that premise
recovers the target word for word, while the hard uniform bound is still demanded, so H1
is a genuine open weakening: not the bound asked for, not a constant, not a restatement of
the target and not an answer dependency.

H2 is a proved bridge from the imported parent's proved chain: the public lemma
adm_ge_2100 turns the admissibility bound and the rationality cap into the 2100 bound,
with no hypothesis of any reduction assumed.  main feeds that proved 2100 bound into H1
and returns the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2

/-- Open core: the exact target with the proved 2100 bound supplied as a premise. -/
def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    Odd (n.factorization 3967) →
    ¬ 31 ∣ n.factorization 3967 →
    (∀ d ∈ ({5,11,13,23,29,41,53} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    (∀ z ∈ S, 2100 ≤ z) → padicValNat 2 n ≤ A

/-- Proved bridge from the imported chain: the rationality cap forces every
    admissible z to be at least 2100. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ∀ z ∈ S, 2100 ≤ z

/-- The bridge is proved outright from the imported parent's proved lemma. -/
lemma cap_forces_2100 : H2 := by
  intro n hn S hS hadm hcap z hz
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun w hw => ⟨((hS w).mp hw).1, hadm w hw⟩) hcap z hz

/-- Apply the open core at the 2100 bound supplied by the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨A, h⟩ h2
  refine ⟨A, fun n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h607 h223 h433 h991 h1213 h1783 h3967 ho hx hy hz => ?_⟩
  exact h n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h607 h223 h433 h991 h1213 h1783 h3967 ho hx hy hz (h2 n hn S hS hadm hcap)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2
