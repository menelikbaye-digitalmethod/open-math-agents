import Mathlib
/-! # Nonuniqueness in every codimension-zero ball dimension
Source: https://mathoverflow.net/questions/340268

For every m ≥ 0 the standard equatorial S^m in S^(m+1) bounds two
(m+1)-balls which are not isotopic rel boundary. This gives a general
negative answer in ambient codimension one for the boundary sphere.
We work in the topological category allowed in the question. The coordinate
models below are the ordinary closed Euclidean unit ball and unit sphere.
Continuous injections of the compact ball are topological embeddings.
Isotopy permits arbitrary final parametrization, and fixes every boundary
point. Real time is equivalent to interval time by constant extension.
-/
namespace OMA.S_mo_340268
def q (m : ℕ) (x : Fin (m+1) → ℝ) : ℝ := ∑ i, x i ^ 2
abbrev B (m : ℕ) := {x : Fin (m+1) → ℝ // q m x ≤ 1}
abbrev C (m : ℕ) := {p : (Fin (m+1) → ℝ) × ℝ // q m p.1 + p.2 ^ 2 = 1}
theorem main : ∀ m : ℕ, ∃ f g : B m → C m,
    Continuous f ∧ Function.Injective f ∧ Continuous g ∧ Function.Injective g ∧
    (∀ x, q m x.val = 1 → f x = g x) ∧
    ¬ ∃ H : ℝ → B m → C m, Continuous (Function.uncurry H) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (H t)) ∧
      (∀ x, H 0 x = f x) ∧ Set.range (H 1) = Set.range g ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, q m x.val = 1 → H t x = f x) := by sorry
end OMA.S_mo_340268
