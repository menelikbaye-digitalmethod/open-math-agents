import Mathlib

/-!
# Extremal curves with a pass-through constraint

Source: https://mathoverflow.net/questions/58885
Credit: @harryxo

The question conjectures that the shortest plane curve from P₁ to P₂ through Q follows the
segments P₁Q and QP₂. It asks for a variational formulation and whether it extends to visiting
multiple intermediate points in some order.

Formalization notes:
* The complex plane carries the Euclidean metric. The points to visit are indexed by
  `Fin n`, and a permutation specifies their visiting order. The endpoints are fixed.
* A competitor is continuous on a nonempty closed interval. It joins the endpoints and its
  image contains every intermediate point. The points may repeat and the curve may intersect
  itself. Curve length is total variation, with infinite length allowed.
* The minimizing polygon traverses each straight edge affinely in one unit of time.
  Its length is the sum of the edge lengths. For a single intermediate point, this gives
  the proposed two-segment route. A disproof would exhibit endpoints and waypoints for
  which no such polygon minimizes the length.
-/

namespace OMA.S_mo_58885

open Set

/-- The start, permuted intermediate values, and finish in a sequence of length `n + 2`.
The sequence stays at the finish after that. -/
def orderedValues {α : Type*} {n : ℕ} (start finish : α) (values : Fin n → α)
    (order : Equiv.Perm (Fin n)) (i : ℕ) : α :=
  if i = 0 then start else
    if hi : i - 1 < n then values (order ⟨i - 1, hi⟩) else finish

theorem main :
    ∀ (n : ℕ) (start finish : ℂ) (waypoints : Fin n → ℂ),
      ∃ (order : Equiv.Perm (Fin n)) (polygon : ℝ → ℂ),
        let p := orderedValues start finish waypoints order
        ContinuousOn polygon (Icc 0 ((n + 1 : ℕ) : ℝ)) ∧
        (∀ i < n + 1, EqOn polygon
          (fun t => AffineMap.lineMap (p i) (p (i + 1)) (t - i))
          (Icc (i : ℝ) ((i : ℝ) + 1))) ∧
        eVariationOn polygon (Icc 0 ((n + 1 : ℕ) : ℝ)) =
          ∑ i ∈ Finset.range (n + 1), edist (p (i + 1)) (p i) ∧
        ∀ (curve : ℝ → ℂ) (a b : ℝ), a ≤ b →
          ContinuousOn curve (Icc a b) → curve a = start → curve b = finish →
          (∀ j, waypoints j ∈ curve '' Icc a b) →
          eVariationOn polygon (Icc 0 ((n + 1 : ℕ) : ℝ)) ≤ eVariationOn curve (Icc a b) := by
  sorry

end OMA.S_mo_58885
