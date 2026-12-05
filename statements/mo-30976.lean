import Mathlib

/-!
# Condition number for Ellipsoid method matrix

Source: https://mathoverflow.net/questions/30976
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

The ellipsoid method keeps an ellipsoid `E = {x | (x - c)ᵀ S⁻¹ (x - c) < 1}` in `ℝⁿ` with centre
`c` and positive definite shape matrix `S`. Each step replaces it by the standard ellipsoid
covering its intersection with a half-space, and the volume falls by a factor of at least
`e^{1/(2n)}`. The source asks what can be said about the condition number of the ellipsoid,
ideally a guarantee that it grows slowly. In the comments the asker defines the condition number
as `κ(S) = λ_max / λ_min` (the extreme eigenvalues of `S`) and restricts to central cuts (the
hyperplane passes through the centre `c`). The asker then guesses that, starting from a ball,
cutting in the same direction at every step makes the condition number grow fastest, and
exponentially.

`main` states the exact worst-case growth, in every dimension `n ≥ 2`:
1. for every positive definite `S₀` and every sequence of nonzero cut normals `a₀, a₁, …`,
   `κ(S_k) ≤ ((n + 1) / (n - 1))^k · κ(S₀)` for every `k`;
2. starting from the unit ball (`S₀ = 1`) and cutting with the same nonzero normal at every step,
   `κ(S_k) = ((n + 1) / (n - 1))^k` for every `k`.
So the condition number grows at most geometrically, by the factor `(n + 1) / (n - 1)` per step.
The factor cannot be lowered, and the run the asker guessed attains it. Not stated: a bound in
terms of the volume decrease (which the source mentions as a possibility), deep (non-central)
cuts, and the asker's side remark comparing this exponent with the one for the volume.

Conventions.
* Matrices are `Matrix (Fin n) (Fin n) ℝ` and vectors are `Fin n → ℝ`. `xᵀ S y` is
  `x ⬝ᵥ (S *ᵥ y)`, and `a aᵀ` is `vecMulVec a a`.
* The central cut with normal `a ≠ 0` keeps the half-ellipsoid `E ∩ {x | aᵀ (x - c) ≤ 0}`. The new
  shape matrix is the textbook update (Khachiyan; see the survey of Bland, Goldfarb and Todd, 1981)
  `S' = n² / (n² - 1) · (S - 2 / (n + 1) · S a aᵀ S / (aᵀ S a))`.
  It is the shape matrix of the smallest-volume ellipsoid containing the half-ellipsoid; that
  characterisation is not formalised here. The centre moves to `c - S a / ((n + 1) √(aᵀ S a))`.
  `S'` does not depend on the centre, so centres are left out. `S'` does not change when `a` is
  scaled or its sign flipped.
* The normals are an arbitrary sequence, so part 1 covers every run, whatever rule (for example a
  separation oracle) picks the next normal from the history.
* `κ(S) = sSup (spectrum ℝ S) / sInf (spectrum ℝ S)`. For a symmetric `S` with `n ≥ 1` the real
  spectrum is the finite nonempty set of eigenvalues, so this is `λ_max / λ_min`. The asker wrote
  positive semi-definite, but `S⁻¹` must exist, so `S₀` is positive definite (`Matrix.PosDef`,
  which includes symmetry). Every `S_k` is then positive definite too; this is part of the proof,
  not an assumption.
* `n ≥ 2`. For `n = 1` the formula divides by `n² - 1 = 0`, and the method is bisection.
* `κ` is a ratio of eigenvalues of `S`, which are the squared semi-axes of `E`. The ratio of the
  longest to the shortest semi-axis is `√κ`, so it grows at most by `√((n + 1) / (n - 1))` per step.
-/

namespace OMA.S_mo_30976

open Matrix

/-- The condition number `λ_max / λ_min`: the largest real eigenvalue divided by the smallest. -/
noncomputable def condNum {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (spectrum ℝ S) / sInf (spectrum ℝ S)

/-- The central-cut update of the shape matrix with cut normal `a`:
`n² / (n² - 1) · (S - 2 / (n + 1) · S a aᵀ S / (aᵀ S a))`. -/
noncomputable def cutUpdate {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
    (S - (2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a))) • (S * vecMulVec a a * S))

/-- The shape matrices of a run with normals `a 0, a 1, …`: `S_0 = S₀`, `S_{k+1} = S_k'`. -/
noncomputable def shape {n : ℕ} (S₀ : Matrix (Fin n) (Fin n) ℝ) (a : ℕ → Fin n → ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => S₀
  | k + 1 => cutUpdate (shape S₀ a k) (a k)

/-- The condition number grows by at most `(n + 1) / (n - 1)` per central cut, and cutting a ball
in a fixed direction attains this rate at every step. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ S₀ : Matrix (Fin n) (Fin n) ℝ, S₀.PosDef → ∀ a : ℕ → Fin n → ℝ, (∀ k, a k ≠ 0) →
      ∀ k : ℕ, condNum (shape S₀ a k) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S₀) ∧
    (∀ a₀ : Fin n → ℝ, a₀ ≠ 0 →
      ∀ k : ℕ, condNum (shape 1 (fun _ => a₀) k) = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k) := by
  sorry

end OMA.S_mo_30976
