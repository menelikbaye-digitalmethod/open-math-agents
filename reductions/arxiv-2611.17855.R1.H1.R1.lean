import OMAReductions.R_arxiv_2611_17855_R1

-- Credit: @jleguina

/-!
Reduction arxiv-2611.17855.R1.H1.R1 of step arxiv-2611.17855.R1.H1 (Payne's conjecture: no regular
antipodal plane of order `s ≥ 4`).

Write `v = (s^2 + s + 2) / 2`. A regular antipodal plane of order `s` is a weighing matrix `W` of
order `v` with `W Wᵀ = (s + 1) I` whose absolute matrix `B` is the incidence matrix of a biplane,
`B Bᵀ = (s - 1) I + 2 J` (S. Adriaensen, J. Bamberg and J. Williford, On configurations that are
nearly generalised polygons, arXiv:2611.17855, Theorem 2.2). Taking determinants gives
`det(W)^2 = (s + 1)^v` and `det(B)^2 = (s - 1)^(v - 1) (s + 1)^2`. Hence `s + 1` is a square when
`v` is odd, that is `s ≡ 0, 3 (mod 4)` (Corollary 2.3 there), and `s - 1` is a square when `v` is
even, that is `s ≡ 1, 2 (mod 4)` (the determinant condition after Corollary 2.3, the
Bruck-Ryser-Chowla condition for the biplane).

* `H1` is this pair of determinant obstructions.
* `H2` is the rest: no plane exists for the orders `s ≥ 4` that pass them
  (`s = 5, 8, 10, 15, 17, 24, 26, 35, 37, 48, 50, ...`).
-/

namespace OMA.R_arxiv_2611_17855_R1_H1_R1

open OMA.S_arxiv_2611_17855

/-- The determinant obstructions: a regular antipodal plane of order `s ≥ 4` has `s + 1` a square
if `s ≡ 0, 3 (mod 4)` and `s - 1` a square if `s ≡ 1, 2 (mod 4)`. -/
def H1 : Prop :=
  ∀ s : ℕ, 4 ≤ s → HasAntipodalPlane s →
    ((s % 4 = 0 ∨ s % 4 = 3) → IsSquare (s + 1)) ∧ ((s % 4 = 1 ∨ s % 4 = 2) → IsSquare (s - 1))

/-- The remaining orders: no regular antipodal plane of order `s ≥ 4` passes the determinant
obstructions. -/
def H2 : Prop :=
  ∀ s : ℕ, 4 ≤ s → HasAntipodalPlane s →
    ((s % 4 = 0 ∨ s % 4 = 3) → IsSquare (s + 1)) →
    ((s % 4 = 1 ∨ s % 4 = 2) → IsSquare (s - 1)) → False

theorem main : H1 → H2 → OMA.R_arxiv_2611_17855_R1.H1 := by
  intro h1 h2 s hs hP
  by_cases h4 : 4 ≤ s
  · obtain ⟨ha, hb⟩ := h1 s h4 hP
    exact (h2 s h4 hP ha hb).elim
  · omega

end OMA.R_arxiv_2611_17855_R1_H1_R1
