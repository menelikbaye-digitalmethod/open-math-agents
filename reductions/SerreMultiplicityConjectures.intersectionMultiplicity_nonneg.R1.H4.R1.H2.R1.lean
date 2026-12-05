import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1
import Mathlib

/-! Complete-intersection prime quotients in Serre nonnegativity.
Credit: @Stefan2git. The complete-intersection step is proved in the accompanying file. -/
namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1
open IsLocalRing

/-- A complete intersection has nonnegative multiplicity in either order at an isolated intersection. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (P : Ideal R) (rs : List R),
    RingTheory.Sequence.IsRegular R rs → (P ⊔ Ideal.ofList rs).radical = maximalIdeal R →
    0 ≤ Module.intersectionMultiplicity R (R ⧸ P) (R ⧸ Ideal.ofList rs) ∧
    0 ≤ Module.intersectionMultiplicity R (R ⧸ Ideal.ofList rs) (R ⧸ P)

/-- The residual pair consists of two primes neither of which is a complete intersection. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    ¬ P.IsPrincipal → ¬ Q.IsPrincipal → ¬ P ≤ Q → ¬ Q ≤ P →
    (∀ rs : List S, RingTheory.Sequence.IsRegular S rs → P ≠ Ideal.ofList rs) →
    (∀ rs : List S, RingTheory.Sequence.IsRegular S rs → Q ≠ Ideal.ofList rs) →
    (P ⊔ Q).radical = maximalIdeal S →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    0 ≤ Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q)

theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1.H2 := by
  classical
  intro ci other S _ _ _ P Q _ _ hp hq hpq hqp hrad hdim
  by_cases hQ : ∃ rs : List S, RingTheory.Sequence.IsRegular S rs ∧ Q = Ideal.ofList rs
  · obtain ⟨rs,hr,he⟩ := hQ
    rw [he] at hrad ⊢
    exact (ci S P rs hr hrad).1
  by_cases hP : ∃ rs : List S, RingTheory.Sequence.IsRegular S rs ∧ P = Ideal.ofList rs
  · obtain ⟨rs,hr,he⟩ := hP
    rw [he] at hrad ⊢
    exact (ci S Q rs hr (by rwa [sup_comm] at hrad)).2
  exact other S P Q hp hq hpq hqp
    (fun rs reg eq => hP ⟨rs,reg,eq⟩) (fun rs reg eq => hQ ⟨rs,reg,eq⟩) hrad hdim

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1_H2_R1
