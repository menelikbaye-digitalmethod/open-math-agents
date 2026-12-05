import Mathlib

/-!
# Continuous map on the simplex (applicable to fair division)

Source: https://mathoverflow.net/questions/343255
-- Credit: @max-otc

Let `D(n)` be the unit simplex with `n` vertices. Let `g : D(n) → D(n)` be continuous,
fix every vertex, and not be onto. The claim (the asker's belief) is that `g` cannot satisfy
the following symmetry property. Let `F_i` be the face of `D(n)` where the `i`-th coordinate
is zero, and let `s^{ij}` be the permutation of `[n]` exchanging `i` and `j`. Then `g` commutes
with `s^{ij}` on `F_i ∪ F_j`: `g (s^{ij} x) = s^{ij} (g x)` for `x ∈ F_i ∪ F_j`.

Conventions: `D(n)` is `stdSimplex ℝ (Fin n)`, the vertices are the points `Pi.single i 1`,
and `s^{ij}` acts on a point by permuting coordinates, `x ↦ x ∘ Equiv.swap i j`. The
commutation condition is stated for every `x` with `x i = 0 ∨ x j = 0`, and every point `y`
of the simplex whose coordinates are those of `x` with `i` and `j` exchanged. Then
`(g y) = (g x) ∘ swap i j` as coordinate functions. The statement says that no such `g`
exists, for every `n`.
-/

namespace OMA.S_mo_343255

theorem main :
    ∀ n : ℕ, ¬ ∃ g : stdSimplex ℝ (Fin n) → stdSimplex ℝ (Fin n),
      Continuous g ∧
      (∀ (i : Fin n) (x : stdSimplex ℝ (Fin n)), x.1 = Pi.single i 1 → g x = x) ∧
      ¬ Function.Surjective g ∧
      (∀ (i j : Fin n) (x y : stdSimplex ℝ (Fin n)),
        (x.1 i = 0 ∨ x.1 j = 0) →
        y.1 = x.1 ∘ Equiv.swap i j →
        (g y).1 = (g x).1 ∘ Equiv.swap i j) := by
  sorry

end OMA.S_mo_343255
