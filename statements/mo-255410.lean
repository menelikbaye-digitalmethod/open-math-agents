import Mathlib

/-!
# Minkowski's lattice theorem in fragments of arithmetic

Source: https://mathoverflow.net/questions/255410
Credit: @yhay81

The question asks which fragments of Peano arithmetic prove Minkowski's lattice theorem (the
convex body theorem), stated "for convex bodies symmetric around the origin and with Riemann
integrable volume greater than `2ⁿ d(L)`": such a body contains a non-zero point of the lattice
`L` of covolume `d(L)`.

Stated here: that theorem in ordinary mathematics (Lean's classical foundations), for a lattice
`L ⊆ ℝⁿ` spanned over `ℤ` by a basis `b` of `ℝⁿ`, whose covolume is `d(L) = |det b|`, and an
arbitrary convex set `s` symmetric about the origin, with Lebesgue measure `vol(s) > 2ⁿ d(L)`.

Not stated here: the question about provability in fragments of arithmetic such as `WKL₀` or
`EFA`.
-/

namespace OMA.S_mo_255410

/-- Minkowski's convex body theorem: a convex set symmetric about the origin with volume greater
than `2ⁿ |det b|` contains a non-zero point of the lattice spanned by the basis `b`. -/
theorem main :
    ∀ (n : ℕ) (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (s : Set (Fin n → ℝ)),
      Convex ℝ s → (∀ x ∈ s, -x ∈ s) →
      ENNReal.ofReal |(Matrix.of b).det| * 2 ^ n < MeasureTheory.volume s →
      ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ x ∈ s := by
  sorry

end OMA.S_mo_255410
