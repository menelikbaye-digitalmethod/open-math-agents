import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R4 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2
-- Credit: @PetrouilFan

/-!
# The nondegenerate two-adic case of the 223-and-607 family

The target is H2 of the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1: a uniform bound on a = padicValNat 2 n for n unitary perfect in the 607 family with 223 dividing n and 433, 991, 1213, 1783 and 3967 absent, under the admissibility and shifted-power-of-two supplier hypotheses. The case a = 0 is trivial, since the bound zero works; the hard case is a at least 16.

H1 asks for the same bound with the extra premise 16 <= a. It is a proper weakening: dropping the premise recovers the open target, and the bound on the remaining family stays open.

H2 derives that premise. The merged grandparent proves, with no hypotheses, two_adic_core, which gives 16 dividing a from the four-divisibility hypothesis. The target's supplier hypothesis gives a prime z in S dividing 2^a + 1; admissibility gives 128 <= z, while a = 0 would force z to divide 2. Hence a is nonzero and 16 divides a, so 16 <= a.

The glue composes them; neither hypothesis restates the target, mentions an answer, or splits bookkeeping.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- Open core: the bound on the nondegenerate part of the target family. -/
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
    ¬ 3967 ∣ n →
    16 ≤ padicValNat 2 n →
    padicValNat 2 n ≤ A

/-- Upstream-proved bridge: the supplier hypothesis forces the family to be nondegenerate. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 5 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ≤ padicValNat 2 n

/-- The merged grandparent's two_adic_core plus the supplier witness prove the bridge. -/
lemma bridge : H2 := by
  intro n h S hS hadm1 hadm2 h4 h5 hres
  have h16dvd : 16 ∣ padicValNat 2 n :=
    (two_adic_core h hS hadm1 hadm2 h5 h4).1
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  obtain ⟨z, hzS, hzdiv, hzmod⟩ := (hres S (by intro x hx; exact hx) hNS hadm2).1
  have hz128 : 128 ≤ z := (hadm1 z hzS).1
  have hane : padicValNat 2 n ≠ 0 := by
    intro ha0
    rw [ha0] at hzdiv
    norm_num at hzdiv
    have hzle : z ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) hzdiv
    omega
  obtain ⟨k, hk⟩ := h16dvd
  have hkpos : 0 < k := by
    by_contra hk0
    have hkzero : k = 0 := by omega
    apply hane
    rw [hk, hkzero]
  rw [hk]
  omega

/-- Compose the weakening with the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ hP
  refine ⟨A, fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 h223 n433 n991 n1213 n1783 n3967 => ?_⟩
  exact hA n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 h223 n433 n991 n1213 n1783 n3967
    (hP n h S hS hadm1 hadm2 h4 h5 hres)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R4
