import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Weighted cycle counts in finite wreath products

Source: https://mathoverflow.net/questions/362256

A wreath product element is a permutation with one group label per point.
Summing over these elements weights each conjugacy class by its size, as in
the question. Labels are written on incoming edges and multiplied along the
cycle. A change of starting point conjugates its product.
-/

namespace OMA.S_mo_362256

open scoped BigOperators

/-- Compute the ordered group products of all cycles, including fixed points.
Delete vertex zero. If it is fixed it contributes its own cycle. Otherwise
its outgoing edge ends at `j.succ`; splice the two incident edges, multiplying
their labels in path order. The remaining permutation is on `Fin n`. -/
noncomputable def cycleProducts {G : Type*} [Group G] :
    (n : ℕ) → Equiv.Perm (Fin n) → (Fin n → G) → List G
  | 0, _, _ => []
  | n + 1, σ, g =>
    let πα := Equiv.Perm.decomposeFin σ
    let tail := fun i : Fin n => g i.succ
    Fin.cases (g 0 :: cycleProducts n πα.2 tail)
      (fun j => cycleProducts n πα.2 (Function.update tail j (g 0 * tail j))) πα.1

/-- Product of the class function over all cycles of one labeled permutation. -/
noncomputable def weight {G : Type*} [Group G] (χ : G → ℤ)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Fin n → G) : ℤ :=
  ((cycleProducts n σ g).map χ).prod

theorem main : ∀ (G : Type*) [Group G] [Fintype G] (χ : G → ℤ),
    (∀ a x : G, χ (a * x * a⁻¹) = χ x) → ∀ n : ℕ,
    (∑ σ : Equiv.Perm (Fin n), ∑ g : Fin n → G, weight χ σ g) =
      ∏ j ∈ Finset.range n, ((∑ x : G, χ x) + (j : ℤ) * Fintype.card G) := by
  sorry

end OMA.S_mo_362256
