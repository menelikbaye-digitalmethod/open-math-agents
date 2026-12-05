import Mathlib

/-!
# MathOverflow 362650: Principal ideals in Banach lattices

Source: https://mathoverflow.net/questions/362650
Credit: @YevhenDiachenko0

For a Banach lattice `E` and `u ≥ 0`, `E_u = {f ∈ E : ∃ c ≥ 0, |f| ≤ c u}`. For a bounded domain
`Ω ⊆ ℝ^n` with smooth boundary and `u(x) = dist(x, ∂Ω)`, the asker claims
`(L^p(Ω))_{u²} = L^∞(Ω)` for `1 ≤ p < ∞` and `(C_0(Ω))_u = L^∞(Ω)`, and asks: am I right?
`main` says that at least one of the two claims holds for at least one nonempty bounded open
set `Ω` (in some `ℝ^n`, some `p`); connectedness and smoothness of the boundary are not
required, so its negation says that both claims fail for every bounded domain, smooth or not.
Conventions: functions are maps `ℝ^n → ℝ` looked at on `Ω` (Lebesgue measure restricted to `Ω`);
`L^p(Ω)` membership is `MemLp`, inequalities in `L^p` are a.e.; a set of continuous functions is
compared with `L^∞(Ω)` through a.e. equality; `dist(x, ∂Ω)` is `Metric.infDist x (frontier Ω)`
(which is `0` when the frontier is empty, possible only for `n = 0`).
-/

namespace OMA.S_mo_362650

open MeasureTheory

/-- `u(x) = dist(x, ∂Ω)`. -/
noncomputable def u {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist x (frontier Ω)

/-- The asker's first claim, `(L^p(Ω))_{u²} = L^∞(Ω)`: a function is in `L^p(Ω)` and is
dominated a.e. on `Ω` by a multiple of `u²` if and only if it is in `L^∞(Ω)`. -/
def ClaimLp {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : ENNReal) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
    (MemLp f p (volume.restrict Ω) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ x ∂(volume.restrict Ω), |f x| ≤ c * (u Ω x) ^ 2)
      ↔ MemLp f ⊤ (volume.restrict Ω)

/-- The asker's second claim, `(C_0(Ω))_u = L^∞(Ω)`: a function is in `L^∞(Ω)` if and only if
it agrees a.e. on `Ω` with some `f` that is continuous on `Ω`, vanishes at infinity of `Ω`
(for every `ε` it is smaller than `ε` off a compact subset of `Ω`) and is dominated on `Ω` by a
multiple of `u`. -/
def ClaimC0 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
    MemLp g ⊤ (volume.restrict Ω) ↔
      ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn f Ω ∧
        (∀ ε > 0, ∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∈ Ω \ K, |f x| < ε) ∧
        (∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ Ω, |f x| ≤ c * u Ω x) ∧
        g =ᵐ[volume.restrict Ω] f

theorem main : ∃ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))),
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
      ((∃ p : ENNReal, 1 ≤ p ∧ p ≠ ⊤ ∧ ClaimLp Ω p) ∨ ClaimC0 Ω) := by
  sorry

end OMA.S_mo_362650
