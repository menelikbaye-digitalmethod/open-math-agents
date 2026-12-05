import Mathlib

/-!
# A Gaussian law conditional on a squared norm

Source: https://mathoverflow.net/questions/459368
Credit: @romechenko

Vectorizing the matrix turns both Frobenius norms into Euclidean norms.
After whitening and rotating the input, the observation has diagonal
weights on its nonzero modes. Conditional expectations are computed
on the sphere with an angular weight, followed by an independent
Gaussian average over the unobserved modes. Testing functions of the
second squared norm gives its conditional law, which can have atoms.
At rank zero the only observation is zero, with the unconditional law.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_459368

noncomputable def standard (ι : Type*) [Fintype ι] [DecidableEq ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

noncomputable def energy {ι : Type*} [Fintype ι] (z : ι → ℝ) : ℝ :=
  ∑ i, (z i) ^ 2

noncomputable def direction {r : ℕ} (z : Fin r → ℝ) (i : Fin r) : ℝ :=
  z i / Real.sqrt (energy z)

noncomputable def angularWeight {r : ℕ} (weight : Fin r → ℝ) (a : ℝ)
    (z : Fin r → ℝ) : ℝ :=
  Real.exp (-(a / 2) * ∑ i, (direction z i) ^ 2 / weight i)

noncomputable def conditionalAverage {n r s : ℕ}
    (R : Matrix (Fin n) (Fin r ⊕ Fin s) ℝ) (weight : Fin r → ℝ)
    (a : ℝ) (test : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ z, angularWeight weight a z *
    (∫ w, test (R.mulVec (Sum.elim (fun i =>
      Real.sqrt a * direction z i / Real.sqrt (weight i)) w))
      ∂(standard (Fin s))) ∂(standard (Fin r))) /
    (∫ z, angularWeight weight a z ∂(standard (Fin r)))

def observedWeights {r s : ℕ} (weight : Fin r → ℝ) : Fin r ⊕ Fin s → ℝ :=
  Sum.elim weight (fun _ => 0)

def BoundedTest {T : Type*} (f : T → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x, |f x| ≤ M

theorem main :
    (∀ (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ),
      ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ Fin n)
        (Q : Matrix (Fin n) (Fin n) ℝ) (weight : Fin r → ℝ),
        Q.transpose * Q = 1 ∧ (∀ i, 0 < weight i) ∧
        let R := Matrix.of (fun (i : Fin n) (j : Fin r ⊕ Fin s) => (C * Q) i (e j))
        (A * R).transpose * (A * R) = Matrix.diagonal (observedWeights (s := s) weight)) ∧
    (∀ (n m r s : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
      (R : Matrix (Fin n) (Fin r ⊕ Fin s) ℝ) (weight : Fin r → ℝ),
      0 < r → (∀ i, 0 < weight i) →
      (A * R).transpose * (A * R) = Matrix.diagonal (observedWeights (s := s) weight) →
      (∀ a : ℝ, 0 ≤ a → 0 < ∫ z, angularWeight weight a z ∂(standard (Fin r))) ∧
      let power := fun z => energy ((A * R).mulVec z)
      ∀ (g : ℝ → ℝ) (h : (Fin n → ℝ) → ℝ),
        Continuous g → BoundedTest g → Continuous h → BoundedTest h →
        (∫ z, g (power z) * h (R.mulVec z) ∂(standard (Fin r ⊕ Fin s))) =
        (∫ z, g (power z) * conditionalAverage R weight (power z) h
          ∂(standard (Fin r ⊕ Fin s)))) := by
  sorry

end OMA.S_mo_459368
