import Mathlib

/-!
# Simplices of the Vietoris-Rips complex of the planar integer grid

Source: https://arxiv.org/abs/2502.07134, Corollary 4.3 (Henry Adams, Adenike Yeside Adetowubo,
Hector Barriga-Acosta, Ziqin Feng and John Sterling, "Vietoris-Rips complexes of torus grids")

Equip the integer grid ℤ² and the plane ℝ² with the l¹ metric
d((x, y), (x', y')) = |x - x'| + |y - y'|, and let k ≥ 0 be an integer. A finite set S of grid
points is a simplex of the (closed) Vietoris-Rips complex VR(ℤ²; k), that is, has diameter at
most k, if and only if the open l¹ balls of radius (k + 1) / 2 in ℝ² centred at the points of S
have a common point.

Modelling notes. A simplex is a finite vertex set, so S is a `Finset (ℤ × ℤ)`; the diameter
condition is written as the pairwise bound d(v, w) ≤ k, and the l¹ distances are written out
explicitly with absolute values (the default metric on a product type in Mathlib is the sup
metric, so it is not used). Nonemptiness of the intersection of the open balls is the existence
of a point c of ℝ² with d(v, c) < (k + 1) / 2 for every v in S. This is the paper's proved
corollary on the grid ℤ², not its results or questions on torus grids.
-/

namespace OMA.S_arxiv_2502_07134

theorem main : ∀ (k : ℕ) (S : Finset (ℤ × ℤ)),
    (∀ v ∈ S, ∀ w ∈ S, |v.1 - w.1| + |v.2 - w.2| ≤ (k : ℤ)) ↔
      ∃ c : ℝ × ℝ, ∀ v ∈ S, |(v.1 : ℝ) - c.1| + |(v.2 : ℝ) - c.2| < ((k : ℝ) + 1) / 2 := by
  sorry

end OMA.S_arxiv_2502_07134
