import Mathlib

/-!
# Bounds of diagonally modular functions on pairs of Ford circles

Source: https://mathoverflow.net/questions/481413
Credit: Sudharsan Rajendiran

Let `Z(τ, τ') = ∑_{(h,h') ∈ S} a_{h,h'} q^h q'^{h'}` with `q = e^{2πiτ}`, `q' = e^{2πiτ'}` on
`ℍ × ℍ`, where `S` is a discrete subset of `[h₀, ∞) × [h₀, ∞)` for a constant `h₀ < 0`,
`(h₀, h₀) ∈ S`, all `a_{h,h'} ≥ 0` and `a_{h₀,h₀} = 1`, and assume `Z` is invariant under the
diagonal action `(τ, τ') ↦ ((aτ+b)/(cτ+d), (aτ'-b)/(-cτ'+d))` of `SL(2, ℤ)`. The askers
conjecture that `Z` is uniformly bounded on any two Ford circles: there is a constant `C`
(depending on `Z` only) with `|Z(τ, τ')| ≤ C` whenever `τ` and `τ'` lie on Ford circles.

Conventions: the coefficients are a function `a : ℝ × ℝ → ℝ`, and `S` is its support;
discreteness of `S` in the closed quadrant is encoded as: `S ∩ [h₀, R]²` is finite for every
`R`. We assume the series converges absolutely (is summable) at every point of `ℍ × ℍ`, and
`Z` is its sum. `q^h` means `exp(2πi h τ)`. The Ford circle at `p / k` (with `k ≥ 1`,
`gcd(p, k) = 1`) is the circle of radius `1/(2k²)` centred at `p/k + i/(2k²)`, without its
point of tangency `p/k`; the Ford circle at `∞` is the line `Im τ = 1`.
-/

namespace OMA.S_mo_481413

open Complex

/-- The point `τ` lies on a Ford circle (including the one at infinity, the line `Im τ = 1`). -/
def OnFordCircle (τ : ℂ) : Prop :=
  τ.im = 1 ∨ ∃ (p : ℤ) (k : ℕ), 0 < k ∧ Int.gcd p k = 1 ∧ τ ≠ ((p : ℂ) / k) ∧
    ‖τ - ((p : ℂ) / k + I / (2 * (k : ℂ) ^ 2))‖ = 1 / (2 * (k : ℝ) ^ 2)

/-- The general term `a_{h,h'} q^h q'^{h'}` of the expansion. -/
noncomputable def term (a : ℝ × ℝ → ℝ) (τ τ' : ℂ) (hh : ℝ × ℝ) : ℂ :=
  (a hh : ℂ) * Complex.exp (2 * Real.pi * I * hh.1 * τ) * Complex.exp (2 * Real.pi * I * hh.2 * τ')

/-- The function `Z(τ, τ')` defined by the expansion. -/
noncomputable def Zfun (a : ℝ × ℝ → ℝ) (τ τ' : ℂ) : ℂ :=
  ∑' hh : ℝ × ℝ, term a τ τ' hh

theorem main :
    ∀ (a : ℝ × ℝ → ℝ) (h₀ : ℝ), h₀ < 0 →
      (∀ hh, 0 ≤ a hh) →
      a (h₀, h₀) = 1 →
      (∀ hh, a hh ≠ 0 → h₀ ≤ hh.1 ∧ h₀ ≤ hh.2) →
      (∀ R : ℝ, {hh : ℝ × ℝ | a hh ≠ 0 ∧ hh.1 ≤ R ∧ hh.2 ≤ R}.Finite) →
      (∀ τ τ' : ℂ, 0 < τ.im → 0 < τ'.im → Summable (fun hh => ‖term a τ τ' hh‖)) →
      (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ τ' : ℂ), 0 < τ.im → 0 < τ'.im →
        Zfun a ((g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1))
            ((g 0 0 * τ' - g 0 1) / (-(g 1 0) * τ' + g 1 1)) = Zfun a τ τ') →
      ∃ C : ℝ, ∀ τ τ' : ℂ, OnFordCircle τ → OnFordCircle τ' → ‖Zfun a τ τ'‖ ≤ C := by
  sorry

end OMA.S_mo_481413
