import Mathlib

/-!
# Repeated odd generators in a graded Lie algebra

Rafal Komendarczyk, Robin Koytcheff, and Ismar Volić,
*Diagrams for primitive cycles in spaces of pure braids and string links*, Lemma A.2(d).
https://arxiv.org/abs/2106.11441

For two homogeneous odd generators in a real graded Lie algebra, bracketing the
square of the first with the second gives minus twice the corresponding
left-normed bracket. The grading is represented by an internal direct sum.
-/

namespace OMA.S_arxiv_2106_11441

theorem main : ∀ {L : Type*} [AddCommGroup L] [Module ℝ L]
    (G : ℤ → Submodule ℝ L) (_grading : DirectSum.IsInternal G)
    (bracket : L →ₗ[ℝ] L →ₗ[ℝ] L)
    (_closed : ∀ i j x y, x ∈ G i → y ∈ G j → bracket x y ∈ G (i + j))
    (skew : ∀ i j x y, x ∈ G i → y ∈ G j →
      bracket x y = -((-1 : ℝ) ^ (i * j)) • bracket y x)
    (jacobi : ∀ i j k x y z, x ∈ G i → y ∈ G j → z ∈ G k →
      (-1 : ℝ) ^ (i * k) • bracket (bracket x y) z +
      (-1 : ℝ) ^ (j * i) • bracket (bracket y z) x +
      (-1 : ℝ) ^ (k * j) • bracket (bracket z x) y = 0)
    {i j : ℤ} {x y : L} (hx : x ∈ G i) (hy : y ∈ G j)
    (hi : Odd i) (hj : Odd j),
    bracket (bracket x x) y = (-2 : ℝ) • bracket (bracket x y) x := by
  sorry

end OMA.S_arxiv_2106_11441
