import Mathlib

/-!
# Clarification of Shabat's proof of Hartogs' lemma

Source: https://mathoverflow.net/questions/334008

The question asks why, for a holomorphic function `f('z, z_n)` on a polydisc `'W × U_n ⊂ ℂ^{n-1} × ℂ`
with power series expansion `f('z, z_n) = ∑_k c_k(z_n) ('z)^k`, the Taylor coefficients
`c_k(z_n) = (1 / k!) ∂^{|k|} f('0, z_n) / (∂ 'z)^k` are holomorphic in `z_n ∈ U_n`.

Here we formalize the positive answer for every `m : ℕ` (representing `n - 1`), `0 < r`, `0 < R`,
and every holomorphic function `f : (Fin m → ℂ) × ℂ → ℂ` on `polydisc m r R`: for every
multi-index `k : Fin m → ℕ`, the Taylor coefficient `taylorCoeff m k f` is complex
differentiable and analytic on the open disc `Metric.ball (0 : ℂ) R`.
-/

namespace OMA.S_mo_334008

/-- The open polydisc `{'z | ∀ j, ‖'z j‖ < r} × {|w| < R}` in `ℂ^m × ℂ`. -/
def polydisc (m : ℕ) (r R : ℝ) : Set ((Fin m → ℂ) × ℂ) :=
  {p | (∀ j, ‖p.1 j‖ < r) ∧ ‖p.2‖ < R}

/-- The `k`-th Taylor coefficient `c_k(w) = (1 / k!) ∂^{|k|} f(0, w) / (∂ z)^k` of
`f : (Fin m → ℂ) × ℂ → ℂ` around `z = 0`, defined recursively by taking the `(k 0)`-th
coefficient in the first variable and descending to the remaining variables. -/
noncomputable def taylorCoeff :
    ∀ (m : ℕ), (Fin m → ℕ) → ((Fin m → ℂ) × ℂ → ℂ) → ℂ → ℂ
  | 0, _, f, w => f (Fin.elim0, w)
  | m + 1, k, f, w =>
      taylorCoeff m (Fin.tail k)
        (fun p => ((k 0).factorial : ℂ)⁻¹ *
          iteratedDeriv (k 0) (fun z₀ => f (Fin.cons z₀ p.1, p.2)) 0)
        w

theorem main :
    ∀ (m : ℕ) (r R : ℝ), 0 < r → 0 < R →
      ∀ f : (Fin m → ℂ) × ℂ → ℂ,
        DifferentiableOn ℂ f (polydisc m r R) →
        ∀ k : Fin m → ℕ,
          DifferentiableOn ℂ (taylorCoeff m k f) (Metric.ball (0 : ℂ) R) ∧
          AnalyticOnNhd ℂ (taylorCoeff m k f) (Metric.ball (0 : ℂ) R) := by
  sorry

end OMA.S_mo_334008
