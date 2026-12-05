import Mathlib

/-!
# Optimal survival time of a runner choosing signs of random unit steps

Source: https://mathoverflow.net/questions/448357
Credit: Sudharsan Rajendiran

A runner starts at the centre of the open disc of radius `r > 1` in `ℝ²`. At each turn a
direction `x ∈ S¹` is chosen uniformly at random and the runner moves one unit along `x`
or along `-x`, the choice being allowed to depend on all directions seen so far (including the
current one). Let `τ` be the first time the runner is outside the open disc. The asker asks
whether `log sup_S E[τ] = Θ(r²)` as `r → ∞` (sup over admissible strategies), reports a proof
of the upper bound and asks for the lower bound. We state the asker's suggested answer: there
are constants `0 < c ≤ C` and `R` with `c r² ≤ log sup_S E[τ] ≤ C r²` for all `r > R`.

Conventions: the `k`-th direction is the angle `θ k`, uniform on `[0, 2π)`, all independent.
A strategy is a family of measurable maps `σ n` from the first `n + 1` angles to `Bool`
(`true` = move along `x`, `false` = along `-x`); this is the same as a sign sequence adapted
to the natural filtration. `E[τ]` is computed as `∑_{t ≥ 0} P(τ > t)`, where `τ > t` means
the positions at times `0, …, t` all lie in the open disc; this event depends only on the
first `t` angles, so `P(τ > t)` is taken under the uniform product measure on `[0, 2π)^t`.
The sup is taken in `ℝ≥0∞` and then converted to a real number (the asker notes it is
finite for every `r > 1`).
-/

namespace OMA.S_mo_448357

open MeasureTheory

/-- A strategy: at step `n` the sign is a measurable function of the angles `θ 0, …, θ n`. -/
structure Strategy where
  choice : (n : ℕ) → (Fin (n + 1) → ℝ) → Bool
  meas : ∀ n, Measurable (choice n)

/-- Position after `k` steps when the angles are `θ`. -/
noncomputable def pos (σ : Strategy) (θ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    let s : ℝ := if σ.choice k (fun i => θ i) then 1 else -1
    ((pos σ θ k).1 + s * Real.cos (θ k), (pos σ θ k).2 + s * Real.sin (θ k))

/-- The runner is still inside the open disc of radius `r` at times `0, …, t`, for the first
`t` angles `θ` (later angles are irrelevant and set to `0`). -/
def Survives (σ : Strategy) (r : ℝ) (t : ℕ) (θ : Fin t → ℝ) : Prop :=
  ∀ k ≤ t,
    (pos σ (fun j => if h : j < t then θ ⟨j, h⟩ else 0) k).1 ^ 2 +
      (pos σ (fun j => if h : j < t then θ ⟨j, h⟩ else 0) k).2 ^ 2 < r ^ 2

/-- The uniform probability measure on `[0, 2π)`. -/
noncomputable def unifAngle : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Set.Ico 0 (2 * Real.pi))

/-- `E[τ] = ∑_{t ≥ 0} P(τ > t)` for the strategy `σ` in the disc of radius `r`. -/
noncomputable def expectedExit (σ : Strategy) (r : ℝ) : ENNReal :=
  ∑' t : ℕ, (Measure.pi fun _ : Fin t => unifAngle) {θ | Survives σ r t θ}

/-- The optimal expected survival time `sup_S E[τ]`. -/
noncomputable def optTime (r : ℝ) : ℝ :=
  (⨆ σ : Strategy, expectedExit σ r).toReal

theorem main :
    ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R ∧
      ∀ r : ℝ, R < r → c * r ^ 2 ≤ Real.log (optTime r) ∧ Real.log (optTime r) ≤ C * r ^ 2 := by
  sorry

end OMA.S_mo_448357
