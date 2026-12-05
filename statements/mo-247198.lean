import Mathlib

/-!
For a homotopy `H(t,s) = L_t(s)` (continuous on `[0,1] × S¹`) in which every `L_t` is a Jordan
curve in `ℝ²`, there is a continuous function `f : [0,1] → ℝ²` with `f(t) ∈ O(t)` for all `t`,
where `O(t)` is the interior (bounded component of the complement) of `L_t`.
Source: https://mathoverflow.net/questions/247198
-- Credit: @max-otc
-/
namespace OMA.S_mo_247198

/-- The interior of a Jordan curve with image `C`: the points of the complement of `C`
whose connected component in `Cᶜ` is bounded. -/
def jordanInterior (C : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ Cᶜ ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)}

theorem main :
    ∀ (L : unitInterval → Circle → EuclideanSpace ℝ (Fin 2)),
      (∀ t, Function.Injective (L t)) →
      Continuous (fun p : unitInterval × Circle => L p.1 p.2) →
      ∃ f : unitInterval → EuclideanSpace ℝ (Fin 2),
        Continuous f ∧
        ∀ t, f t ∈ jordanInterior (Set.range (L t)) := by
  sorry

end OMA.S_mo_247198
