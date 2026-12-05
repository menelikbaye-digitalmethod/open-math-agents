import Mathlib

/-!
# MathOverflow 430055: Right spectral gap of vector of two independent Markov chains

Source: https://mathoverflow.net/questions/430055
Credit: @YevhenDiachenko0

`(X_i)` is a stationary Markov chain on a state space `S` (with its Borel sigma algebra), with
stationary distribution `π` and transition kernel `P`; `(Y_i)` is an independent copy. The pair
chain `((X_i, Y_i))` has stationary distribution `π × π` and kernel
`P' ((x, y), ·) = P (x, ·) × P (y, ·)`. The post assumes that `P` has positive right spectral gap
`1 - λ_r > 0`, where `λ_r` is the supremum of the spectrum of `(P + P*) / 2` on
`A₂ = {f ∈ L²(π) : π(f) = 0}`, `(P f)(x) = ∫ f(y) P(x, dy)`, and asks for the right spectral gap of
`P'`; failing a formula, it asks to show that the right spectral gap of `P'` is also positive
(`That is my eventual goal`). `main` is that claim.

Conventions: `(P + P*) / 2` is a bounded self-adjoint operator on the real Hilbert space `A₂`, so the
supremum of its spectrum is `sup {⟨f, P f⟩ / ⟨f, f⟩ : f ∈ A₂, f ≠ 0}` (note
`⟨f, (P + P*) / 2 f⟩ = ⟨f, P f⟩`). Hence `1 - λ_r > 0` is stated as: there is `c < 1` with
`∫ f · P f dπ ≤ c ∫ f² dπ` for all `f ∈ L²(π)` with `∫ f dπ = 0` (`PosRightGap`). Stationarity is
`P.Invariant π` (`π.bind P = π`); `S × S` carries the product sigma algebra, and `P'` is any kernel
with `P' (x, y) = (P x).prod (P y)`.
-/

namespace OMA.S_mo_430055

open MeasureTheory ProbabilityTheory

/-- The kernel `P` has positive right spectral gap with respect to `π`: there is `c < 1` such that
`⟨f, P f⟩ ≤ c ⟨f, f⟩` in `L²(π)` for every `f ∈ L²(π)` with `∫ f dπ = 0`, where
`(P f)(x) = ∫ f(y) P(x, dy)`. -/
def PosRightGap {S : Type} [MeasurableSpace S] (π : Measure S) (P : Kernel S S) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ f : S → ℝ, MemLp f 2 π → ∫ x, f x ∂π = 0 →
    ∫ x, f x * (∫ y, f y ∂(P x)) ∂π ≤ c * ∫ x, f x ^ 2 ∂π

theorem main : ∀ (S : Type) [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (π : Measure S) [IsProbabilityMeasure π] (P : Kernel S S) [IsMarkovKernel P]
    (P' : Kernel (S × S) (S × S)),
    P.Invariant π → (∀ x y, P' (x, y) = (P x).prod (P y)) →
    PosRightGap π P → PosRightGap (π.prod π) P' := by
  sorry

end OMA.S_mo_430055
