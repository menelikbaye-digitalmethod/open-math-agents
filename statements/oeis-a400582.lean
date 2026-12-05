import Mathlib

/-!
# OEIS A400582: rc-simple reverse-complement invariant 2413-avoiding permutations

Source: https://oeis.org/A400582
Credit: Sudharsan Rajendiran

A400582 is the convolution of the number of dissections of a convex `(n+2)`-gon into triangles
and quadrilaterals by nonintersecting diagonals (A001002): `a(0) = 1` and
`a(n) = 2 A001002(n-1) + Sum_{k=0..n-2} A001002(k) A001002(n-2-k)` for `n ≥ 1`.
Eric S. Egge conjectures that `a(n)` is the number of rc-simple permutations of length `2n` which
are invariant under the reverse-complement map and which avoid 2413, where a permutation of
length `2n` invariant under the reverse-complement map is rc-simple whenever it contains no
nontrivial intervals among its first `n` entries.

Conventions: A001002 is given by its closed form
`A001002(n) = (1/(n+1)) Sum_{m=0..n} binomial(n+m, n) binomial(m, n-m)` (Lagrange inversion of
`A = 1 + x A^2 + x^2 A^3`; the division is exact), which reproduces 1, 1, 3, 10, 38, 154, ...
Permutations of length `2n` are `Equiv.Perm (Fin (2n))` acting on positions `0..2n-1`;
reverse-complement invariance is `σ (rev i) = rev (σ i)`. Avoiding 2413 means there are no
positions `p < q < r < s` with `σ r < σ p < σ s < σ q`. A nontrivial interval among the first `n`
entries is a window of consecutive positions `i..j` with `i < j < n` whose values form a set of
consecutive integers (this reading, allowing windows of length 2 to `n`, reproduces the
listed terms 1, 2, 3, 8, 27, 102, 413 by brute force).
-/

namespace OMA.S_oeis_a400582

/-- A001002(n), the number of dissections of a convex `(n+2)`-gon into triangles and
quadrilaterals, by its closed form. -/
def D (n : ℕ) : ℕ :=
  (∑ m ∈ Finset.range (n + 1), Nat.choose (n + m) n * Nat.choose m (n - m)) / (n + 1)

/-- A400582(n). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else 2 * D (n - 1) + ∑ k ∈ Finset.range (n - 1), D k * D (n - 2 - k)

/-- `σ` is invariant under the reverse-complement map. -/
def RCInvariant {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ i : Fin N, σ (Fin.rev i) = Fin.rev (σ i)

/-- `σ` avoids the pattern 2413. -/
def Avoids2413 {N : ℕ} (σ : Equiv.Perm (Fin N)) : Prop :=
  ¬ ∃ p q r s : Fin N, p < q ∧ q < r ∧ r < s ∧ σ r < σ p ∧ σ p < σ s ∧ σ s < σ q

/-- The values of `σ` at the positions `i..j` form a set of consecutive integers. -/
def IsIntervalWindow {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : ℕ) : Prop :=
  ∃ lo : ℕ, ∀ k : Fin N, i ≤ k.val → k.val ≤ j → lo ≤ (σ k).val ∧ (σ k).val ≤ lo + (j - i)

/-- `σ` has no nontrivial interval among its first `n` entries. -/
def RCSimple (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ i j : ℕ, i < j → j < n → ¬ IsIntervalWindow σ i j

open Classical in
theorem main : ∀ n : ℕ,
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) =>
      RCInvariant σ ∧ RCSimple n σ ∧ Avoids2413 σ)).card = a n := by
  sorry

end OMA.S_oeis_a400582
