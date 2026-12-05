import Mathlib.Analysis.Real.Sqrt

namespace OMA.S_arxiv_2106_06668

abbrev HorosphericalPoint := ℝ × ℝ × ℝ × ℝ

def plusSphere (k : ℤ) : Set HorosphericalPoint :=
  {p | let (x, y, t, u) := p
       0 ≤ u ∧ (((x + 2 * (k : ℝ)) ^ 2 + y ^ 2 + u) ^ 2 +
         (t - 8 * (k : ℝ) / Real.sqrt 3 - 4 * (k : ℝ) * y) ^ 2 = 16 / 9)}

def minusSphere (k : ℤ) : Set HorosphericalPoint :=
  {p | let (x, y, t, u) := p
       0 ≤ u ∧ (((x + 2 * (k : ℝ)) ^ 2 + (y + 2 / Real.sqrt 3) ^ 2 + u) ^ 2 +
         (t - 4 * (k : ℝ) * y + 4 * x / Real.sqrt 3) ^ 2 = 16 / 9)}

/-- Ma and Xie, Proposition 4.4. Both families of isometric spheres are pairwise disjoint.
The coordinates are horospherical, with height u ≥ 0, and the defining equations
use the centers of Proposition 4.3 and the fourth power of the Cygan radius. -/
theorem main : Pairwise (fun j k => Disjoint (plusSphere j) (plusSphere k)) ∧
    Pairwise (fun j k => Disjoint (minusSphere j) (minusSphere k)) := by
  sorry

end OMA.S_arxiv_2106_06668
