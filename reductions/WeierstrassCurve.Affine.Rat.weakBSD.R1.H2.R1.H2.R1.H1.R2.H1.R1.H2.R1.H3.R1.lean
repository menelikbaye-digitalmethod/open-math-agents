import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

open NumberField IsDedekindDomain
open scoped Classical
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1

-- standard: norm of the different and factorization of ideal norms
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (q : ℕ), q.Prime →
    let I : Ideal ℤ := Ideal.span {(q : ℤ)}
    let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
    (NumberField.discr K).natAbs.factorization q = ∑ P ∈ S, multiplicity P (differentIdeal ℤ (𝓞 K)) * I.inertiaDeg' P

-- standard: local different exponent bound for a finite extension of Q_p
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (q : ℕ), q.Prime →
    let I : Ideal ℤ := Ideal.span {(q : ℤ)}
    let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
    ∀ P ∈ S, multiplicity P (differentIdeal ℤ (𝓞 K)) ≤ (1 + Module.finrank ℚ K) * I.ramificationIdx' P

-- Mathlib: Ideal.sum_ramification_inertia
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (q : ℕ), q.Prime →
    let I : Ideal ℤ := Ideal.span {(q : ℤ)}
    let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
    ∑ P ∈ S, I.ramificationIdx' P * I.inertiaDeg' P = Module.finrank ℚ K

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H3 := by
  intro hnorm hloc hdegree d q hq
  refine ⟨(1+d)*d, ?_⟩
  intro K _ _ hd
  let I : Ideal ℤ := Ideal.span {(q : ℤ)}
  let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
  let n := Module.finrank ℚ K
  rw [hnorm K q hq]
  calc
    _ ≤ ∑ P ∈ S, ((1+n)*I.ramificationIdx' P) * I.inertiaDeg' P :=
      Finset.sum_le_sum fun P hP ↦ Nat.mul_le_mul_right _ (hloc K q hq P hP)
    _ = (1+n) * (∑ P ∈ S, I.ramificationIdx' P * I.inertiaDeg' P) := by simp [Finset.mul_sum, Nat.mul_assoc]
    _ = (1+n) * n := by rw [hdegree K q hq]
    _ ≤ (1+d) * d := Nat.mul_le_mul (Nat.add_le_add_left hd 1) hd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1
