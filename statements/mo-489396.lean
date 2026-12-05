import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Problem: mo-489396 — Long-term behaviour of the heat equation for unbounded initial data
Source: https://mathoverflow.net/questions/489396
LeftToSolve: https://lefttosolve.com/p/mo-489396

Let `C_p^∞(ℝᵈ)` be the space of smooth functions `f : ℝᵈ → ℝ` all of whose derivatives have
at most polynomial growth, and let `(P_t)_{t > 0}` denote the heat semigroup given by
convolution with the heat kernel `(4πt)^{-d/2} exp(-‖x - y‖² / (4t))`.
If `f ∈ C_p^∞(ℝᵈ)` and `t_n ↑ ∞` is a sequence of times such that `P_{t_n} f → f*` in
`C_p^∞(ℝᵈ)`, is the limit `f*` necessarily harmonic (`Δ f* ≡ 0`)?
-/

namespace OMA.S_mo_489396

open MeasureTheory

/-- `IsPolyGrowthSmooth f` asserts `f ∈ C_p^∞(ℝᵈ)`: `f` is smooth (`C^∞`) and every `k`-th
Fréchet derivative has at most polynomial growth. -/
def IsPolyGrowthSmooth {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧
  ∀ k : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖) ^ N

/-- The heat semigroup `(P_t f)(x) = (4πt)^{-d/2} ∫_{ℝᵈ} exp(-‖x - y‖² / (4t)) f(y) dy`. -/
noncomputable def heatSemigroup {d : ℕ} (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
    ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y

/-- Convergence `u_n → f*` in `C_p^∞(ℝᵈ)`: for every derivative order `k`, there is a
polynomial weight `(1 + ‖x‖)^N` such that `‖D^k(u_n - f*)(x)‖ / (1 + ‖x‖)^N → 0`
uniformly in `x ∈ ℝᵈ`. (This is stronger than both `C^∞_loc` and Schwartz-multiplier `𝒪_M`
convergence.) -/
def TendstoInCpInfty {d : ℕ}
    (u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (fStar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M,
    ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (fun z => u n z - fStar z) x‖ ≤ ε * (1 + ‖x‖) ^ N

/-- The Euclidean Laplacian `Δ f(x) = ∑_{i=1}^d ∂_i² f(x)`. -/
noncomputable def laplacian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, iteratedDeriv 2 (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ))) 0

/--
If `f ∈ C_p^∞(ℝᵈ)` and `t_n ↑ ∞` is a strictly increasing sequence of positive times such
that `P_{t_n} f` converges to `f* ∈ C_p^∞(ℝᵈ)` in `C_p^∞(ℝᵈ)`, must `f*` be harmonic?
-/
theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (f fStar : EuclideanSpace ℝ (Fin d) → ℝ),
      IsPolyGrowthSmooth f →
      IsPolyGrowthSmooth fStar →
      ∀ (t : ℕ → ℝ),
        StrictMono t →
        (∀ n, 0 < t n) →
        Filter.Tendsto t Filter.atTop Filter.atTop →
        TendstoInCpInfty (fun n => heatSemigroup (t n) f) fStar →
        ∀ x, laplacian fStar x = 0 := by
  sorry

end OMA.S_mo_489396
