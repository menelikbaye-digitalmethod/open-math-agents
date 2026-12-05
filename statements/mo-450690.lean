import Mathlib

/-!
# MathOverflow 450690: Differential entropy of random Gibbs measure

Source: https://mathoverflow.net/questions/450690
Credit: @YevhenDiachenko0

`S` is a finite set, `w ∈ [0, 1]^m`, and `J(x, w) ≥ 0` is linear in `w` for each `x ∈ S`. For
`λ ≥ 0` the Gibbs measure is `π_λ(x | w) = e^{-λ J(x, w)} / Z_λ(w)`, `Z_λ(w) = ∑_y e^{-λ J(y, w)}`.
With `μ` the uniform distribution on `[0, 1]^m` and `ν_λ(w) = μ(w) Z_λ(w) / E_μ[Z_λ(W)]`, the post
compares the differential entropy `H_μ(π_λ)` of the joint density `π_λ(x | w) μ(w)` of `(X, W)`
(the quenched density) with the entropy `H_{ν_λ}(π_λ)` of the density `π_λ(x | w) ν_λ(w)` (the
annealed density), and conjectures from numerical experiments that
`H_μ(π_λ) ≥ H_{ν_λ}(π_λ)` for all `λ`, which the author wants to prove.

Conventions. `J(x, w) = ∑_k a_{x,k} w_k` with real coefficients `a`, assumed nonnegative on the
cube. The entropy of a density `p` on `S × [0, 1]^m` is `-∫ ∑_x p(x, w) ln p(x, w) dw` (Lebesgue
integral over the cube, `Real.log`). Since `μ = 1` on the cube, `H_μ(π_λ)` is `Hq` below and
`H_{ν_λ}(π_λ)` is `Ha` below. The post writes `π_λ(x, w)` both for `π_λ(x | w)` (in the entropy
formula and in "the density `π_λ(x, w) ν_λ(w)` is the annealed density") and, in one line, for
the joint density `π_λ(x | w) μ(w)`; for the uniform `μ` the displayed formula for `H_μ` is `Hq`
under either use. Only the inequality is stated (the post adds "with equality iff `λ = 0`").
-/

namespace OMA.S_mo_450690

open MeasureTheory

/-- The cost `J(x, w) = ∑_k a_{x,k} w_k`, linear in `w`. -/
def J {S : Type} {m : ℕ} (a : S → Fin m → ℝ) (x : S) (w : Fin m → ℝ) : ℝ := ∑ k, a x k * w k

/-- The partition function `Z_λ(w) = ∑_y e^{-λ J(y, w)}`. -/
noncomputable def Z {S : Type} [Fintype S] {m : ℕ} (a : S → Fin m → ℝ) (lam : ℝ)
    (w : Fin m → ℝ) : ℝ := ∑ y, Real.exp (-lam * J a y w)

/-- The Gibbs measure `π_λ(x | w) = e^{-λ J(x, w)} / Z_λ(w)`. -/
noncomputable def gibbs {S : Type} [Fintype S] {m : ℕ} (a : S → Fin m → ℝ) (lam : ℝ) (x : S)
    (w : Fin m → ℝ) : ℝ := Real.exp (-lam * J a x w) / Z a lam w

/-- The cube `[0, 1]^m`. -/
def cube (m : ℕ) : Set (Fin m → ℝ) := Set.Icc 0 1

/-- The density `ν_λ(w) = Z_λ(w) / E_μ[Z_λ(W)]` on the cube, `μ` uniform on `[0, 1]^m`. -/
noncomputable def nu {S : Type} [Fintype S] {m : ℕ} (a : S → Fin m → ℝ) (lam : ℝ)
    (w : Fin m → ℝ) : ℝ := Z a lam w / ∫ v in cube m, Z a lam v

/-- `H_μ(π_λ)`: the differential entropy of the density `π_λ(x | w) μ(w)` on `S × [0, 1]^m`. -/
noncomputable def Hq {S : Type} [Fintype S] {m : ℕ} (a : S → Fin m → ℝ) (lam : ℝ) : ℝ :=
  -∫ w in cube m, ∑ x, gibbs a lam x w * Real.log (gibbs a lam x w)

/-- `H_{ν_λ}(π_λ)`: the differential entropy of the density `π_λ(x | w) ν_λ(w)`. -/
noncomputable def Ha {S : Type} [Fintype S] {m : ℕ} (a : S → Fin m → ℝ) (lam : ℝ) : ℝ :=
  -∫ w in cube m, ∑ x, (gibbs a lam x w * nu a lam w) * Real.log (gibbs a lam x w * nu a lam w)

theorem main : ∀ (S : Type) [Fintype S] [Nonempty S] (m : ℕ) (a : S → Fin m → ℝ),
    (∀ x, ∀ w ∈ cube m, 0 ≤ J a x w) → ∀ lam : ℝ, 0 ≤ lam → Ha a lam ≤ Hq a lam := by
  sorry

end OMA.S_mo_450690
