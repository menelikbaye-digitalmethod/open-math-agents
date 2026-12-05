import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Formally real non-Jordan algebras

Source: https://mathoverflow.net/questions/362551

Does there exist an infinite-dimensional real vector space with a commutative
bilinear product that is power-associative and formally real but fails the
Jordan identity? Power associativity means that each element lies in a real
linear subspace closed under the product on which the product is associative.
Formal reality quantifies over every finite family of elements.
-/

namespace OMA.S_mo_362551

theorem main :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
      (mul : V →ₗ[ℝ] V →ₗ[ℝ] V),
      ¬ Module.Finite ℝ V ∧
      (∀ x y, mul x y = mul y x) ∧
      (∀ x, ∃ S : Submodule ℝ V, x ∈ S ∧
        (∀ a ∈ S, ∀ b ∈ S, mul a b ∈ S) ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, mul (mul a b) c = mul a (mul b c))) ∧
      (∀ (n : ℕ) (x : Fin n → V), (∑ i, mul (x i) (x i)) = 0 → ∀ i, x i = 0) ∧
      (∃ x y, mul (mul x x) (mul x y) ≠ mul x (mul (mul x x) y)) := by
  sorry

end OMA.S_mo_362551
