import Mathlib

/-!
# OEIS A257562: Permutations avoiding 4123, 4231 and 4312

Source: https://oeis.org/A257562
Credit: Sudharsan Rajendiran

A257562(n) is the number of permutations of length `n` that avoid the patterns 4123, 4231 and
4312. Jay Pantone (Oct 2015, see Albert et al.) conjectured that the generating function is not
D-finite.

A power series is D-finite exactly when its coefficient sequence is P-recursive, i.e. satisfies
`Sum_{i=0..r} p_i(n) a(n+i) = 0` for all `n ≥ 0`, with polynomials `p_i ∈ ℚ[n]` and `p_r ≠ 0`.
We state the conjecture as: no such recurrence exists for this sequence.

Conventions: a permutation of length `n` is `σ : Equiv.Perm (Fin n)`; an occurrence of a pattern
`q : Fin 4 → ℕ` is a strictly increasing choice of 4 positions `idx : Fin 4 → Fin n` with
`σ (idx i) < σ (idx j) ↔ q i < q j` for all `i, j`. Offset 0 (`a(0) = 1`, the empty permutation).
The definition reproduces the listed terms for `n ≤ 8` (checked numerically).
-/

namespace OMA.S_oeis_a257562

/-- The number of occurrences of the pattern `q` (given by its values on `Fin 4`) in `σ`. -/
def occ {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter (fun idx : Fin 4 → Fin n =>
    (∀ i j : Fin 4, i < j → idx i < idx j) ∧
      ∀ i j : Fin 4, (σ (idx i) < σ (idx j) ↔ q i < q j))).card

/-- A257562(n): permutations of length `n` avoiding 4123, 4231 and 4312. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    occ σ ![4, 1, 2, 3] = 0 ∧ occ σ ![4, 2, 3, 1] = 0 ∧ occ σ ![4, 3, 1, 2] = 0)).card

/-- A sequence is P-recursive: it satisfies a linear recurrence with polynomial coefficients
`Sum_{i=0..r} p_i(n) u(n+i) = 0` for all `n`, with nonzero leading coefficient `p_r`. -/
def IsPRecursive (u : ℕ → ℚ) : Prop :=
  ∃ (r : ℕ) (p : ℕ → Polynomial ℚ), p r ≠ 0 ∧
    ∀ n : ℕ, ∑ i ∈ Finset.range (r + 1), (p i).eval (n : ℚ) * u (n + i) = 0

theorem main : ¬ IsPRecursive (fun n => (a n : ℚ)) := by
  sorry

end OMA.S_oeis_a257562
