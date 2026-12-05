import Mathlib

/-!
# A333418: rows of the triangle of 2-colorings of k edges of the n-cube are unimodal

Source: https://oeis.org/A333418

Credit: @max-otc

Claim: for every n ≥ 1, the row T(n,0..n*2^(n-1)) is unimodal, meaning it is weakly increasing up to some index m and weakly decreasing from m onward.
Conventions: n ≥ 1 (OEIS offset 1). T n k is the number of orbits of k-element sets of edges of the n-cube under the full automorphism group of the cube graph (rotations and reflections, order 2^n n!). Vertices are Fin n → Bool, adjacent iff they differ in exactly one coordinate. Row length is A001787(n) = n*2^(n-1), so 0 ≤ k ≤ n*2^(n-1).
Not stated here: the other comments (palindromic rows, the lower bound formula).
-/

namespace OMA.S_oeis_a333418

/-- Vertices of the n-cube. -/
abbrev V (n : ℕ) := Fin n → Bool

/-- The n-cube graph: vertices adjacent iff they differ in exactly one coordinate. -/
def cube (n : ℕ) : SimpleGraph (V n) :=
  SimpleGraph.fromRel (fun v w => ∃! i, v i ≠ w i)

/-- Edge sets of size k in the cube. -/
def family (n k : ℕ) : Set (Finset (Sym2 (V n))) :=
  {S | (↑S : Set (Sym2 (V n))) ⊆ (cube n).edgeSet ∧ S.card = k}

/-- The orbit of an edge set under the automorphism group of the cube. -/
def orbit (n : ℕ) (S : Finset (Sym2 (V n))) : Set (Finset (Sym2 (V n))) :=
  {T | ∃ φ : (cube n) ≃g (cube n), T = S.image (Sym2.map (fun v => φ v))}

/-- Number of k-edge subsets of the n-cube up to rotation and reflection. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard ((fun S => orbit n S) '' family n k)

/-- Every row is unimodal. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, m ≤ n * 2 ^ (n - 1) ∧
    (∀ i j : ℕ, i ≤ j → j ≤ m → T n i ≤ T n j) ∧
    (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ n * 2 ^ (n - 1) → T n j ≤ T n i) := by
  sorry

end OMA.S_oeis_a333418
