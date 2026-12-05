import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1
import Mathlib

-- Reduction Erdos210.erdos_210.variants.green_tao_odd.R1.H1.R1 of step
-- Erdos210.erdos_210.variants.green_tao_odd.R1.H1
-- Credit: @markgoho

/-!
The line component of the Green-Tao structure theorem, split along the two halves of the paper
(B. Green, T. Tao, On sets defining few ordinary lines, Discrete Comput. Geom. 50 (2013)).

- `H1`: the cubic structure theorem, a weak form of their Theorem 1.5 with `K = 1`: a large
  noncollinear set with at most `n` ordinary lines lies, up to boundedly many points, on a plane
  cubic. (In each of the three cases of Theorem 1.5, a line, a conic with a line, or an
  irreducible cubic, the curve divides a nonzero polynomial of degree at most 3.)
- `H2`: the endgame on a fixed cubic. If all but `K` points lie on a cubic and the number of
  ordinary lines is below `n` by a large constant, some line carries half of the points, with at
  least one point off it. Here Chasles, the group law and the exact counts enter, but no
  structure theorem.

`main` matches the constants.
-/

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1

open Finset Filter EuclideanGeometry
open scoped Classical

/-- Few ordinary lines force almost all points onto a cubic. -/
def H1 : Prop := ∃ K N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card ≤ s.card →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
    (s.filter (fun x => MvPolynomial.eval (fun i => x i) P ≠ 0)).card ≤ K

/-- The endgame for sets with all but `K` points on a cubic. -/
def H2 : Prop := ∀ K : ℕ, ∃ C N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
  (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
    (s.filter (fun x => MvPolynomial.eval (fun i => x i) P ≠ 0)).card ≤ K) →
  ∃ a b : ℝ², ∃ p ∈ s, p ∉ line[ℝ, a, b] ∧
    s.card ≤ 2 * (s.filter (· ∈ line[ℝ, a, b])).card + 1

theorem main : H1 → H2 → OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1.H1 := by
  rintro ⟨K, N, hcubic⟩ hend
  obtain ⟨C, M, hM⟩ := hend K
  refine ⟨C, max N M, fun s hs hcol hord => ?_⟩
  exact hM s ((le_max_right N M).trans hs) hcol hord
    (hcubic s ((le_max_left N M).trans hs) hcol ((Nat.le_add_right _ C).trans hord))

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1
