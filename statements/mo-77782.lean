import Mathlib

namespace OMA.S_mo_77782

def Heredity {R : Type*} [Ring R] (J : Ideal R) : Prop :=
  J.IsTwoSided ∧ J * J = J ∧ Module.Projective R J ∧
    J * Ring.jacobson R * J = ⊥

def Layer {R : Type*} [Ring R] (I J : Ideal R) [J.IsTwoSided] : Prop :=
  Heredity (I.map (Ideal.Quotient.mk J)) ∨ I * I ≤ J

theorem main : ∀ (k A : Type*) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A],
    ∃ (n : ℕ) (I : ℕ → Ideal A) (twoSided : ∀ i, (I i).IsTwoSided),
      I 0 = ⊤ ∧ I n = ⊥ ∧ ∀ i < n, I (i + 1) < I i ∧
        @Layer A _ (I i) (I (i + 1)) (twoSided (i + 1)) := by sorry

end OMA.S_mo_77782
