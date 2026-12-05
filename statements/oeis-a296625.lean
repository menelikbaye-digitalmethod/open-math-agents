import Mathlib

/-!
# OEIS A296625: Total multiplicity of squares of Schur functions

Source: https://oeis.org/A296625
See also: https://oeis.org/A304662

For each `n : ℕ`, `a(n)` is the sum over all partitions `λ ⊢ n` and `μ ⊢ 2n` of the
Littlewood-Richardson coefficient `c_{λ,λ}^μ`, i.e., the total multiplicity of all products
of Schur functions `s_λ * s_λ`.

Gus Wiseman conjectured (Feb 25, 2018) that `a(n)` equals the total number of domino tilings
of the Young diagrams of all partitions of `2n` (OEIS A304662). The two sequences agree for
`n ≤ 6` (`1, 2, 6, 16, 42, 106, 268`) and diverge at `n = 7` (`660 ≠ 650`, Alois P. Heinz,
May 22, 2018).
-/

namespace OMA.S_oeis_a296625

/-- A Littlewood-Richardson skew tableau of shape `μ / λ` and content `λ`: a filling of the
skew Young diagram `μ \ λ` by natural numbers that vanishes outside `μ \ λ`, is weakly
increasing along rows, strictly increasing down columns, has `λ.rowLen k` occurrences of `k`
for each `k`, and satisfies the lattice-word condition in reverse-row reading order (right to
left along each row, top to bottom). -/
def IsLRTableau (lam mu : YoungDiagram) (T : ℕ × ℕ → ℕ) : Prop :=
  lam ≤ mu ∧
  (∀ c, c ∉ mu.cells \ lam.cells → T c = 0) ∧
  (∀ i j1 j2 : ℕ, (i, j1) ∈ mu.cells \ lam.cells → (i, j2) ∈ mu.cells \ lam.cells →
    j1 < j2 → T (i, j1) ≤ T (i, j2)) ∧
  (∀ i1 i2 j : ℕ, (i1, j) ∈ mu.cells \ lam.cells → (i2, j) ∈ mu.cells \ lam.cells →
    i1 < i2 → T (i1, j) < T (i2, j)) ∧
  (∀ k : ℕ, ((mu.cells \ lam.cells).filter fun c => T c = k).card = lam.rowLen k) ∧
  (∀ i j k : ℕ,
    let pfx := (mu.cells \ lam.cells).filter fun c => c.1 < i ∨ (c.1 = i ∧ j ≤ c.2)
    (pfx.filter fun c => T c = k + 1).card ≤ (pfx.filter fun c => T c = k).card)

/-- Total multiplicity of all products of Schur functions `s_λ * s_λ` over partitions `λ`
of `n`, counted via Littlewood-Richardson skew tableaux of shape `μ / λ` and content `λ`. -/
noncomputable def totalLRMultiplicity (n : ℕ) : ℕ :=
  {p : YoungDiagram × YoungDiagram × (ℕ × ℕ → ℕ) |
    p.1.card = n ∧ p.2.1.card = 2 * n ∧ IsLRTableau p.1 p.2.1 p.2.2}.ncard

/-- A domino is a horizontal or vertical two-cell tile on `ℕ × ℕ`. -/
def IsDomino (d : Finset (ℕ × ℕ)) : Prop :=
  ∃ i j : ℕ, d = {(i, j), (i + 1, j)} ∨ d = {(i, j), (i, j + 1)}

/-- A domino tiling of a Young diagram `ν` is a partition of `ν.cells` into dominoes. -/
def IsDominoTiling (ν : YoungDiagram) (D : Finset (Finset (ℕ × ℕ))) : Prop :=
  (∀ d ∈ D, IsDomino d) ∧
  (D : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id ∧
  D.biUnion id = ν.cells

/-- Total number of domino tilings of Young diagrams summed over all partitions of `m`. -/
noncomputable def totalDominoTilings (m : ℕ) : ℕ :=
  {p : YoungDiagram × Finset (Finset (ℕ × ℕ)) |
    p.1.card = m ∧ IsDominoTiling p.1 p.2}.ncard

/-- Gus Wiseman's conjecture: the total multiplicity of all products `s_λ * s_λ` over
partitions `λ` of `n` equals the total number of domino tilings of partitions of `2n`. -/
theorem main : ∀ n : ℕ, totalLRMultiplicity n = totalDominoTilings (2 * n) := by
  sorry

end OMA.S_oeis_a296625
