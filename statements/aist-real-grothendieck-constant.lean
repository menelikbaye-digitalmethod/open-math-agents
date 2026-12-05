import Mathlib

/-!
# Value of the real Grothendieck constant

Source: https://arxiv.org/abs/2610.10477 (Heilman, Jones and Malavolta, 2026); question
collected by Marcello Pichini's AI Science Tracker.

The problem, as stated in the catalogue: let `K_G` be the real Grothendieck constant, the
least `K` such that for all `m, n`, every real `m×n` matrix `(a_ij)` and all unit vectors
`xᵢ, yⱼ` in a real Hilbert space,
`|∑ a_ij ⟨xᵢ, yⱼ⟩| ≤ K · max_{sᵢ, tⱼ ∈ {−1, 1}} |∑ a_ij sᵢ tⱼ|`. Determine `K_G`. Krivine's
bound `π/(2 ln(1+√2)) ≈ 1.78221` is not sharp (Braverman, Makarychev, Makarychev and Naor,
2011). Current bounds: `1.773 ≤ K_G` (Heilman, Jones and Malavolta, arXiv:2610.10477,
Oct 2026, certified primal/dual search; their numerics suggest `K_G ≈ 1.779`) and
`K_G < 1.77987164` (Peng, arXiv:2610.24417, computer-assisted). The third decimal digit of
`K_G` is not known.

Modelling choices:
* The problem asks to determine `K_G`, and the source gives no conjectured value (the
  numerical `≈ 1.779` is not stated as a conjecture). Statement files here cannot carry an
  answer placeholder, so, as in the merged statement `aist-difference-bases-constant`,
  `main` records the current bounds the catalogue states: `1.773 ≤ K_G < 1.77987164`.
* `Works K` says the constant `K` satisfies the inequality for every `m`, `n`, matrix and
  family of unit vectors. The bounds are stated through it rather than through an infimum,
  so that nothing depends on how `sInf` treats an empty set: `K_G < 1.77987164` is
  `∃ K < 1.77987164, Works K`, and `1.773 ≤ K_G` is `∀ K < 1.773, ¬ Works K`. Both agree
  with the catalogue's least `K`, since the set of working constants is upward closed.
* Unit vectors in a real Hilbert space are taken in `ℝ^d` for an arbitrary finite `d`
  (`Fin d → ℝ` with the standard inner product). This loses nothing: `m + n` vectors of any
  real Hilbert space span a subspace of dimension at most `m + n`, which is isometric to
  some `ℝ^d`.
* `|∑ a_ij ⟨xᵢ, yⱼ⟩| ≤ K · max |∑ a_ij sᵢ tⱼ|` over sign vectors is written as the existence
  of signs `s`, `t` with `|∑ a_ij ⟨xᵢ, yⱼ⟩| ≤ K · |∑ a_ij sᵢ tⱼ|`; the maximum is over a finite
  nonempty set, so the two forms are equivalent.
* The bounds are written with the exact decimals printed by the catalogue,
  `1773/1000` and `177987164/100000000`.
-/

namespace OMA.S_aist_real_grothendieck_constant

/-- The constant `K` satisfies the real Grothendieck inequality: for all `m, n, d`, every real
`m×n` matrix `a` and all unit vectors `xᵢ, yⱼ ∈ ℝ^d`, the bilinear sum of inner products is at
most `K` times `|∑ a_ij sᵢ tⱼ|` for some choice of signs `s`, `t`. -/
def Works (K : ℝ) : Prop :=
  ∀ m n d : ℕ, ∀ a : Fin m → Fin n → ℝ, ∀ x : Fin m → Fin d → ℝ, ∀ y : Fin n → Fin d → ℝ,
    (∀ i, ∑ k, x i k ^ 2 = 1) → (∀ j, ∑ k, y j k ^ 2 = 1) →
      ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
        |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j|

/-- The bounds recorded by the catalogue: `1.773 ≤ K_G < 1.77987164` (Heilman, Jones and
Malavolta; Peng). -/
theorem main :
    (∃ K : ℝ, K < 177987164 / 100000000 ∧ Works K) ∧
      ∀ K : ℝ, K < 1773 / 1000 → ¬ Works K := by
  sorry

end OMA.S_aist_real_grothendieck_constant
