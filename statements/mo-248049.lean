import Mathlib

/-!
# Maximization of Binary Multilinear Fractional Function

Source: https://mathoverflow.net/questions/248049

The binary quadratic fractional problem reduces to binary linear optimization
at any trial value. Introduce a binary variable for each pairwise product.
The maximum linear objective is positive exactly below the optimal ratio
and has a unique zero at that ratio.
-/

namespace OMA.S_mo_248049

open scoped BigOperators

def binary (z : Bool) : ℝ := if z then 1 else 0

def quadratic {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool) : ℝ :=
  ∑ i, ∑ j, a i j * binary (z i) * binary (z j)

def linear {m : ℕ} (a : Fin m → Fin m → ℝ) (w : Fin m → Fin m → Bool) : ℝ :=
  ∑ i, ∑ j, a i j * binary (w i j)

def feasible {m : ℕ} (z : Fin m → Bool) (w : Fin m → Fin m → Bool) : Prop :=
  ∀ i j, binary (w i j) ≤ binary (z i) ∧ binary (w i j) ≤ binary (z j) ∧
    binary (z i) + binary (z j) - 1 ≤ binary (w i j)

theorem main : ∀ (m : ℕ) (a b : Fin m → Fin m → ℝ)
    (_ha : ∀ i j, a i j = a j i) (_hb : ∀ i j, b i j = b j i)
    (h₀ : ∃ z, 0 < quadratic a z ∧ 0 < quadratic b z),
    (∀ z w, feasible (m := m) z w ↔ ∀ i j, w i j = (z i && z j)) ∧
    ∃ zOpt : Fin m → Bool, (0 < quadratic a zOpt ∧ 0 < quadratic b zOpt) ∧
      let optimum := quadratic a zOpt / quadratic b zOpt
      ∀ t : ℝ,
        (t < optimum ↔ ∃ z w, feasible z w ∧ 0 < linear a w ∧ 0 < linear b w ∧
          0 < linear a w - t * linear b w) ∧
        (t = optimum ↔
          (∃ z w, feasible z w ∧ 0 < linear a w ∧ 0 < linear b w ∧
            linear a w - t * linear b w = 0) ∧
          (∀ z w, feasible z w → 0 < linear a w → 0 < linear b w →
            linear a w - t * linear b w ≤ 0)) := by
  sorry

end OMA.S_mo_248049
