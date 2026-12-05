import Mathlib

namespace OMA.S_arxiv_2605_09215

/-- The checkerboard colour class `C_ε` of the `n × n` grid `{0, …, n-1}²`:
the grid points `(x, y)` with `x + y ≡ ε (mod 2)`. -/
def C (n : ℕ) (ε : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.range n ×ˢ Finset.range n).image (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))).filter
    (fun p => (p.1 + p.2) % 2 = ε)

/-- A finite set of lattice points is no-three-in-line if no three distinct points of it are
collinear. -/
def NoThreeInLine (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
    (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) ≠ 0

/-- The monochromatic eight-point set of Remark 3 for `n = 5`. -/
def S5 : Finset (ℤ × ℤ) := {(0, 1), (0, 3), (1, 0), (1, 4), (3, 0), (3, 4), (4, 1), (4, 3)}

/-- Prellberg, No-three-in-line sets on the checkerboard grid (arXiv:2605.09215).
Proposition 1 (diagonal capacity): for every `n ≥ 2` and every colour class `C_ε` of the
checkerboard colouring of the `n × n` grid by the parity of `x + y`, every no-three-in-line set
contained in `C_ε` has at most `2n - 2` points, so `D_mono(n) ≤ 2n - 2`.
Remark 3: for `n = 5` the bound is attained, by the monochromatic no-three-in-line set
`{(0,1), (0,3), (1,0), (1,4), (3,0), (3,4), (4,1), (4,3)}` of `8 = 2n - 2` points.
(The sharper bound `D_mono(n) ≤ 2n - 4` for `n ≥ 6` is only conjectured in the paper.) -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ ε : ℤ, ∀ S : Finset (ℤ × ℤ), S ⊆ C n ε → NoThreeInLine S →
      S.card ≤ 2 * n - 2) ∧
    (S5 ⊆ C 5 1 ∧ NoThreeInLine S5 ∧ S5.card = 8) := by
  sorry

end OMA.S_arxiv_2605_09215
