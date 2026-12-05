import Mathlib

/-! # Non-invariant Lagrangian on SU(n)
https://mathoverflow.net/questions/248372

We write the trace-metric pairing with grad J in its metric-dual form dJ(v).
On tangent velocities one may compute dJ using the ambient extension of J.
-/
namespace OMA.S_mo_248372
open MeasureTheory
open scoped Matrix.Norms.Elementwise
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
noncomputable def J {n} (G U : M n) : ℝ := Complex.normSq (G.conjTranspose * U).trace
noncomputable def L {n} (G U v : M n) : ℝ := fderiv ℝ (J G) U v

theorem main : ∀ {n : ℕ} (G A B : M n) (_hG : G ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (a b : ℝ) (U : ℝ → ℝ → M n) (w : ℝ → ℝ → ℝ)
    (_hSU : ∀ s t, U s t ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hODE : ∀ s t, HasDerivAt (U s) ((A + w s t • B) * U s t) t)
    (hint : ∀ s, IntervalIntegrable (fun t => L G (U s t) ((A + w s t • B) * U s t)) volume a b)
    (ha : ∀ s, U s a = U 0 a) (hb : ∀ s, U s b = U 0 b),
    (∀ s, (∫ t in a..b, L G (U s t) ((A + w s t • B) * U s t)) = J G (U s b) - J G (U s a)) ∧
    HasDerivAt (fun s => ∫ t in a..b, L G (U s t) ((A + w s t • B) * U s t)) 0 0 := by sorry
end OMA.S_mo_248372
