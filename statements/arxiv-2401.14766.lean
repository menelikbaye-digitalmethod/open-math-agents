import Mathlib

/-!
# Line arrangements with only triple points in characteristic two

Source: L. Kuhne, T. Szemberg, H. Tutaj-Gasinska, Line arrangements with many triple points,
https://arxiv.org/abs/2401.14766 (Rend. Circ. Mat. Palermo (2) 73 (2024) 2501-2512).
Credit: @marcusbuffett

The abstract says that an infinite series of line arrangements in characteristic two, each
featuring only triple intersection points, challenges the existing conjecture that only finitely
many such arrangements exist, regardless of the characteristic (Conjecture 1.6 of reference [8]
of the paper). The precise result is Theorem A of the paper: for every `k ≥ 2` there is an
arrangement of `N = 2^k + 2^(k-1) + ... + 2 + 1 = 2^(k+1) - 1` lines which intersect in triple
points only; these arrangements live in projective planes over finite fields of characteristic
two. Combinatorially they are the truncations of the projective spaces `P^k(F_2)`.

Formalization notes:
* A line of the projective plane over a field `F` is given by a nonzero normal vector
  `a : Fin 3 → F`; it consists of the points `[p]`, `p ≠ 0`, with `a ⬝ᵥ p = 0`. Two normal
  vectors define the same line exactly when one is a scalar multiple of the other, so the lines
  `L i` are pairwise distinct when `L i = c • L j` forces `i = j`.
* `Nat.card {i // L i ⬝ᵥ p = 0}` is the number of lines of the arrangement through the point
  `[p]`. An intersection point is a point on at least two lines; the arrangement has only triple
  intersection points when every point lies on at most one line or on exactly three lines.
* The field is required to be finite and of characteristic two, as in the paper.
-/

namespace OMA.S_arxiv_2401_14766

open Matrix

/-- Theorem A of the source: for every `k ≥ 2` there is an arrangement of `2^(k+1) - 1` distinct
lines in the projective plane over a finite field of characteristic two in which every
intersection point is a triple point. -/
theorem main : ∀ k : ℕ, 2 ≤ k →
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2)
      (L : Fin (2 ^ (k + 1) - 1) → Fin 3 → F),
      (∀ i, L i ≠ 0) ∧
      (∀ i j (c : F), L i = c • L j → i = j) ∧
      ∀ p : Fin 3 → F, p ≠ 0 →
        Nat.card {i // L i ⬝ᵥ p = 0} ≤ 1 ∨ Nat.card {i // L i ⬝ᵥ p = 0} = 3 := by
  sorry

end OMA.S_arxiv_2401_14766
