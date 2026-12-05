import Mathlib

/-!
# Directed partial orders from leading coefficients

Source: https://arxiv.org/abs/2611.26644

Zitian Zhu, *The Construction of Directed Partial Orders on the Complex Field by
Puiseux Series and Stratification*, Theorem 3.3 (v1). The chosen expansion
from Section 3 is represented by a Hahn-series embedding. The hypotheses
express its restriction to the constants and its arbitrarily low monomials
with leading coefficient one. The order is represented by its positive cone.
-/

namespace OMA.S_arxiv_2611_26644

def Cone {K : Type} [Ring K] (S : Set K) : Prop :=
  0 ∈ S ∧ 1 ∈ S ∧
    (∀ ⦃a b⦄, a ∈ S → b ∈ S → a + b ∈ S) ∧
    (∀ ⦃a b⦄, a ∈ S → b ∈ S → a * b ∈ S) ∧
    (∀ ⦃a⦄, a ∈ S → -a ∈ S → a = 0)

theorem main : ∀ (F : Subfield ℂ) (e : ℂ →+* HahnSeries ℚ F)
    (S : Set F), Cone S →
    (∀ a : F, e a = HahnSeries.single 0 a) →
    (∀ q : ℚ, ∃ w : ℂ, (e w).orderTop < q ∧ (e w).leadingCoeff = 1) →
    let P : Set ℂ := {z | (e z).leadingCoeff ∈ S}
    Cone P ∧
      (∀ z : ℂ, ∃ a ∈ P, ∃ b ∈ P, z = a - b) ∧
      (∀ a : F, (a : ℂ) ∈ P ↔ a ∈ S) ∧
      (∃ z : ℂ, z ∉ P ∧ -z ∉ P) := by sorry

end OMA.S_arxiv_2611_26644
