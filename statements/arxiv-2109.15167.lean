import Mathlib

/-!
# Minkowski nondegeneracy of degenerate spiral trajectories

Source: Huzak, Vlah, Zubrinic, Zupanovic, arXiv:2109.15167v1,
Introduction, conjecture following equation (2).
https://arxiv.org/html/2109.15167
Credit: @matteson

We retain both signs, all positive k, and all positive odd m>=n. The
conjectured dimension is 2-(1+n/m)/(1+2nk). Minkowski nondegeneracy at
this dimension is expressed by positive finite two-sided bounds for the
area of epsilon-neighborhoods divided by epsilon^(2-d). This also asserts
the claimed box dimension, by the definition recalled in Section 2.

A nonconstant trajectory near the focus is represented by a forward tail
converging to zero, with either orientation of physical time. Thus stable
and unstable foci are both covered. Adding a finite smooth initial arc
does not change this nondegeneracy assertion, since the claimed d>1.
The origin itself is excluded. Neighborhood areas are ENNReal-valued,
so infinite measure cannot be hidden by a conversion to real numbers.
-/

namespace OMA.S_arxiv_2109_15167

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def field (m n k : ℕ) (sign : ℝ) (p : Plane) : Plane :=
  let h := ((p 0) ^ (2 * m) + (p 1) ^ (2 * n)) ^ k
  WithLp.toLp 2 ![-(n : ℝ) * (p 1) ^ (2 * n - 1) +
      sign * (n : ℝ) * (p 0) ^ m * (p 1) ^ (n - 1) * h,
    (m : ℝ) * (p 0) ^ (2 * m - 1) +
      sign * (m : ℝ) * (p 0) ^ (m - 1) * (p 1) ^ n * h]

noncomputable def dimension (m n k : ℕ) : ℝ :=
  2 - (1 + (n : ℝ) / (m : ℝ)) / (1 + 2 * (n : ℝ) * (k : ℝ))

def MinkowskiNondegenerateAt (d : ℝ) (S : Set Plane) : Prop :=
  ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ ε : ℝ, 0 < ε → ε < δ →
      ENNReal.ofReal (c * ε ^ (2 - d)) ≤
          MeasureTheory.volume (Metric.thickening ε S) ∧
      MeasureTheory.volume (Metric.thickening ε S) ≤
          ENNReal.ofReal (C * ε ^ (2 - d))

theorem main :
    ∀ m n k : ℕ, 0 < n → n ≤ m → Odd m → Odd n → 0 < k →
    ∀ sign : ℝ, (sign = -1 ∨ sign = 1) →
    ∀ direction : ℝ, (direction = -1 ∨ direction = 1) →
    ∀ u : ℝ → Plane, u 0 ≠ 0 →
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt u (direction • field m n k sign (u t)) (Set.Ici 0) t) →
      Filter.Tendsto u Filter.atTop (nhds 0) →
      MinkowskiNondegenerateAt (dimension m n k) (u '' Set.Ici 0) := by
  sorry

end OMA.S_arxiv_2109_15167
