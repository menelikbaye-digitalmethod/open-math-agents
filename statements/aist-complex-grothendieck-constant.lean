import Mathlib

/-!
# Value of the complex Grothendieck constant

Source: https://arxiv.org/abs/2609.07000 (Guo, Fang and Lu, 2026); question collected by
Marcello Pichini's AI Science Tracker.

The problem, as stated in the catalogue: let `K_G^ℂ` be the least constant `K` such that for
all `m, n`, every complex `m×n` matrix `(a_ij)` and all unit vectors `xᵢ, yⱼ` in a complex
Hilbert space, `|∑ a_ij ⟨xᵢ, yⱼ⟩| ≤ K · max |∑ a_ij sᵢ tⱼ|`, the maximum taken over complex
numbers `sᵢ, tⱼ` of modulus 1. Determine `K_G^ℂ`. Known: `1.4 < K_G^ℂ < 1.404898554746`
(Heilman, Jones and Malavolta, arXiv:2609.25462, Sept 2026, improving Davie's lower bound
1.33807 and Haagerup's 1987 upper bound 1.40491); a construction found by an AI agent had
just given `K_G^ℂ > 1.35584` (Guo, Fang and Lu, arXiv:2609.07000).

Modelling choices:
* The problem asks to determine `K_G^ℂ`, and the source gives no conjectured value.
  Statement files here cannot carry an answer placeholder, so, as in the merged statement
  `aist-difference-bases-constant`, `main` records the bounds the catalogue states:
  `1.4 < K_G^ℂ < 1.404898554746`.
* `Works K` says the constant `K` satisfies the inequality for every `m`, `n`, matrix and
  family of unit vectors. The bounds are stated through it rather than through an infimum,
  so that nothing depends on how `sInf` treats an empty set. The set of working constants is
  upward closed and closed (if every `K > c` works, so does `c`), so the least `K` exists
  once any `K` works. Hence `K_G^ℂ < 1.404898554746` is `∃ K < 1.404898554746, Works K`,
  and the strict `1.4 < K_G^ℂ` is `∀ K ≤ 1.4, ¬ Works K`.
* Unit vectors in a complex Hilbert space are taken in `ℂ^d` for an arbitrary finite `d`
  (`Fin d → ℂ`). This loses nothing: `m + n` vectors of any complex Hilbert space span a
  subspace of dimension at most `m + n`, which is isometric to some `ℂ^d`.
* The inner product is `⟨x, y⟩ = ∑ₖ conj(xₖ) yₖ`. The other convention, `∑ₖ xₖ conj(yₖ)`,
  gives the same `Works`: it turns every inner product into its conjugate, and conjugating
  all the vectors turns it back, so both conventions produce the same set of inner-product
  matrices.
* `|∑ a_ij ⟨xᵢ, yⱼ⟩| ≤ K · max |∑ a_ij sᵢ tⱼ|` is written as the existence of unimodular
  `s`, `t` with `|∑ a_ij ⟨xᵢ, yⱼ⟩| ≤ K · |∑ a_ij sᵢ tⱼ|`. The maximum is attained (a continuous
  function on a compact torus), so for `K ≥ 0` the two forms agree; for `K < 0` both fail
  (take a 1×1 matrix `(1)` and `x₁ = y₁`), so `Works` is unchanged.
* The bounds are written with the exact decimals printed by the catalogue,
  `14/10` and `1404898554746/10^12`.
-/

namespace OMA.S_aist_complex_grothendieck_constant

/-- The constant `K` satisfies the complex Grothendieck inequality: for all `m, n, d`, every
complex `m×n` matrix `a` and all unit vectors `xᵢ, yⱼ ∈ ℂ^d`, the bilinear sum of inner products
is at most `K` times `|∑ a_ij sᵢ tⱼ|` for some complex `s`, `t` of modulus 1. -/
def Works (K : ℝ) : Prop :=
  ∀ m n d : ℕ, ∀ a : Fin m → Fin n → ℂ, ∀ x : Fin m → Fin d → ℂ, ∀ y : Fin n → Fin d → ℂ,
    (∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) →
      ∃ s : Fin m → ℂ, ∃ t : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
        ‖∑ i, ∑ j, a i j * ∑ k, starRingEnd ℂ (x i k) * y j k‖ ≤
          K * ‖∑ i, ∑ j, a i j * s i * t j‖

/-- The bounds recorded by the catalogue: `1.4 < K_G^ℂ < 1.404898554746` (Heilman, Jones and
Malavolta). -/
theorem main :
    (∃ K : ℝ, K < 1404898554746 / 10 ^ 12 ∧ Works K) ∧
      ∀ K : ℝ, K ≤ 14 / 10 → ¬ Works K := by
  sorry

end OMA.S_aist_complex_grothendieck_constant
