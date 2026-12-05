import Mathlib

/-!
# MathOverflow 451279: Leibniz rule bound for the inverse of the Laplacian?

Source: https://mathoverflow.net/questions/451279
Credit: @YevhenDiachenko0

For real `f, g ∈ L²(𝕋²)` without zero modes (`𝕋² = (ℝ/ℤ)²`), the post asks whether there are
positive constants `C₀, …, C₃` independent of `f, g` with
`‖(-Δ)^{-3}[fg - ∫fg]‖₁ ≤ ∑_{i=0}^{3} C_i ‖Δ^{-3+i} f‖₂ ‖Δ^{-i} g‖₂`.
Conventions: `𝕋²` is `UnitAddTorus (Fin 2)` with its probability Haar measure `volume`;
`mFourier k x = e^{2πi k·x}`; `coeff h k` is the Fourier coefficient `∫ h(x) e^{-2πi k·x} dx`;
inverse powers of the Laplacian are the Fourier multipliers with symbol `(4π²|k|²)^{-j}` on the
modes `k ≠ 0` (the zero mode is discarded; `fg - ∫fg`, `f`, `g` have none anyway). `invLap3 h` is
the pointwise sum of the (absolutely convergent, for integrable `h`) series, the `L¹` norm is the
integral of its absolute value, and `‖Δ^{-j} f‖₂` is given by Parseval's formula `normInvLap j f`
(for `j = 0` this is `‖f‖₂` for mean-zero `f`).
-/

namespace OMA.S_mo_451279

open MeasureTheory

/-- Fourier coefficient `ĥ(k) = ∫_{𝕋²} h(x) e^{-2πi k·x} dx` on the torus `(ℝ/ℤ)²`. -/
noncomputable def coeff (h : UnitAddTorus (Fin 2) → ℂ) (k : Fin 2 → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) x * h x

/-- The symbol of `-Δ` on `(ℝ/ℤ)²`: `-Δ e^{2πi k·x} = 4π²|k|² e^{2πi k·x}`. -/
noncomputable def lam (k : Fin 2 → ℤ) : ℝ :=
  4 * Real.pi ^ 2 * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)

/-- `(-Δ)^{-3} h` for an integrable `h` (the zero mode is discarded): the absolutely convergent
Fourier series `∑_{k ≠ 0} ĥ(k) / (4π²|k|²)³ e^{2πi k·x}`. -/
noncomputable def invLap3 (h : UnitAddTorus (Fin 2) → ℂ) (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∑' k : Fin 2 → ℤ,
    if k = 0 then 0 else coeff h k / ((lam k : ℝ) : ℂ) ^ 3 * UnitAddTorus.mFourier k x

/-- `‖Δ^{-j} f‖₂` for `f ∈ L²` without zero mode, computed by Parseval:
`(∑_{k ≠ 0} |f̂(k)|² / (4π²|k|²)^{2j})^{1/2}`. -/
noncomputable def normInvLap (j : ℕ) (f : UnitAddTorus (Fin 2) → ℝ) : ℝ :=
  Real.sqrt (∑' k : Fin 2 → ℤ,
    if k = 0 then 0 else ‖coeff (fun x => (f x : ℂ)) k‖ ^ 2 / lam k ^ (2 * j))

theorem main : ∃ C : Fin 4 → ℝ, (∀ i, 0 < C i) ∧
    ∀ f g : UnitAddTorus (Fin 2) → ℝ, MemLp f 2 volume → MemLp g 2 volume →
      ∫ x, f x = 0 → ∫ x, g x = 0 →
      ∫ x, ‖invLap3 (fun y => ((f y * g y - ∫ t, f t * g t : ℝ) : ℂ)) x‖
        ≤ ∑ i : Fin 4, C i * normInvLap (3 - (i : ℕ)) f * normInvLap (i : ℕ) g := by
  sorry

end OMA.S_mo_451279
