import Mathlib

/-!
# MathOverflow 439156: average small gaps in ranked Dirichlet samples

Source: https://mathoverflow.net/questions/439156

The question asks for a choice of positive Dirichlet parameters in each dimension for which
the average probability of a gap smaller than `ε / N`, summed over pairs of ranks and divided
by `N²`, tends to zero uniformly in `N`. The proof chooses every parameter to be one and
takes `f ε = ε`.

`N = n + 1` ranges over all positive sizes. `ZeroSum n` is the Euclidean hyperplane parallel
to the simplex, and `coordinate` translates it by the barycentre of the simplex. Its volume
is the induced Lebesgue measure. `ranked` imposes positivity and decreasing rank order,
allowing ties as in the question. `rankedDirichlet` takes the product density on this region
and normalizes it. The bound for each `n` is equivalent to a bound on the supremum over `n`.

Already answered on MathOverflow: no.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_439156

open MeasureTheory Set Filter

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

noncomputable def coordinateSum (n : ℕ) : Vec n →ₗ[ℝ] ℝ :=
  ∑ i : Fin (n + 1), EuclideanSpace.projₗ i

noncomputable abbrev ZeroSum (n : ℕ) := (coordinateSum n).ker

noncomputable def coordinate (n : ℕ) (x : ZeroSum n) (i : Fin (n + 1)) : ℝ :=
  x.val i + ((n : ℝ) + 1)⁻¹

noncomputable def positiveSimplex (n : ℕ) : Set (ZeroSum n) :=
  {x | ∀ i, 0 < coordinate n x i}

noncomputable def ranked (n : ℕ) : Set (ZeroSum n) :=
  positiveSimplex n ∩ {x | Antitone (coordinate n x)}

noncomputable def rankedDirichlet (n : ℕ) (α : Fin (n + 1) → ℝ) : Measure (ZeroSum n) :=
  let base := (volume.restrict (ranked n)).withDensity
    (fun x => ENNReal.ofReal (∏ i, Real.rpow (coordinate n x i) (α i - 1)))
  (base univ)⁻¹ • base

theorem main : ∃ (α : (n : ℕ) → Fin (n + 1) → ℝ) (f : ℝ → ℝ),
    (∀ n i, 0 < α n i) ∧ Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (rankedDirichlet n (α n)).real
          {x | coordinate n x i - coordinate n x j < ε / ((n : ℝ) + 1)}) /
        ((n : ℝ) + 1) ^ 2 ≤ f ε := by
  sorry

end OMA.S_mo_439156
