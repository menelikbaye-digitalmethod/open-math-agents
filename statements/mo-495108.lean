import Mathlib

namespace OMA.S_mo_495108

open scoped Topology ContDiff

abbrev Coord (n : ℕ) := Fin n → ℝ

def residual {n N : ℕ} (f : Coord n → Coord N) (L : Coord N →L[ℝ] Coord n)
    (u : Coord n → Coord n) (d : Fin n → ℕ) (x : Coord n) : Coord n :=
  L (f x) - fun i => u x i ^ d i

theorem main :
    ∀ (n N : ℕ) (f : Coord n → Coord N), ContDiff ℝ ∞ f →
      ∀ (L : Coord N →L[ℝ] Coord n) (u : Coord n → Coord n)
        (e : Coord n ≃L[ℝ] Coord n) (d : Fin n → ℕ),
        ContDiff ℝ ∞ u → fderiv ℝ u 0 = e.toContinuousLinearMap → (∀ i, Odd (d i)) →
        AnalyticAt ℝ (residual f L u d) 0 →
        (∀ k : ℕ, iteratedFDeriv ℝ k (residual f L u d) 0 = 0) →
        ∃ U ∈ 𝓝 (0 : Coord n), Set.InjOn f U := by
  sorry

end OMA.S_mo_495108
