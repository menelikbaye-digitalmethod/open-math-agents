import Mathlib

/-!
# Fibonacci differences in Pascal rows modulo five

Source: https://arxiv.org/abs/2011.09593

Keke Zhang, *Generalized Catalan Numbers*, Proposition 1 (v1), the
case `N = 5`. The alternating sums in this case are differences of
binomial sums over two residue classes. Centering the residues at
`3 * n` in row `n` puts the two pairs of symmetric residue classes
at offsets ±1 and ±2. The two successive differences in row `n + 1`
give signed Fibonacci numbers, which also determine every difference
between two residues.
-/

namespace OMA.S_arxiv_2011_09593

def row (n : ℕ) (i : ZMod 5) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), if (j : ZMod 5) = i then (n.choose j : ℤ) else 0

def centered (n : ℕ) (i : ZMod 5) : ℤ :=
  row n (3 * (n : ZMod 5) + i)

theorem main : ∀ n : ℕ,
    let r := centered (n + 1)
    r 1 = r 4 ∧ r 2 = r 3 ∧
    r 0 - r 1 = (-1 : ℤ) ^ (n + 1) * (n.fib : ℤ) ∧
    r 1 - r 2 = (-1 : ℤ) ^ (n + 1) * ((n + 1).fib : ℤ) := by sorry

end OMA.S_arxiv_2011_09593
