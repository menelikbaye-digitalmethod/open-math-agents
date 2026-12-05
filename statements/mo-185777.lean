import Mathlib

/-!
# Large Deviations: Exponential decay in normed spaces

Source: https://mathoverflow.net/questions/185777 (Manuel Schmidt, 30 October 2014).

The question asks whether uniform boundedness `‖X_i‖ ≤ τ` of i.i.d. random variables in a
general normed space `(V, ‖·‖)` is sufficient for a Hoeffding-type exponential tail decay
`Pr[‖S_n - μ‖ ≥ ε] ≤ exp(-n^2 * ε^2 * c)` for some `c > 0`, where `S_n = (1/n) * (X_1 + ... + X_n)`
and `μ = E[X_1]`.

We formalize the strong negative answer at `τ = 1`, `ε = 1`, disproving both `exp(-n^2 * ε^2 * c)`
and any dimension-free universal bound `C * exp(-n * ε^2 * c)` across finite-dimensional real
Banach spaces: for every `C > 0` and `c > 0`, there exist `n ≥ 1`, a finite-dimensional real normed
space `V`, a finite nonempty alphabet `S`, and `f : S → V` with `∀ s, ‖f s‖ ≤ 1` and
`∑ s : S, f s = 0` (inducing `n` i.i.d. random variables `X i ω = f (ω i)` on the uniform product
space `Ω = Fin n → S`, so `‖X i ω‖ ≤ 1` and `E[X i] = 0`) such that
`Pr[‖(1/n) ∑ i, X i‖ ≥ 1] > C * exp(-c * n)`.
-/

namespace OMA.S_mo_185777

open Classical in
theorem main :
    ∀ C : ℝ, 0 < C → ∀ c : ℝ, 0 < c →
      ∃ (n : ℕ), 1 ≤ n ∧
        ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
          (_ : FiniteDimensional ℝ V) (S : Type) (_ : Fintype S) (_ : Nonempty S)
          (f : S → V),
          (∀ s : S, ‖f s‖ ≤ 1) ∧
          (∑ s : S, f s) = 0 ∧
          let Ω := Fin n → S
          let X : Fin n → Ω → V := fun i ω => f (ω i)
          (∀ i ω, ‖X i ω‖ ≤ 1) ∧
          (∀ i, (∑ ω : Ω, X i ω) = 0) ∧
          C * Real.exp (-c * (n : ℝ)) <
            ((Finset.univ.filter fun ω : Ω =>
              (1 : ℝ) ≤ ‖((n : ℝ)⁻¹) • ∑ i : Fin n, X i ω‖).card : ℝ) /
              (Fintype.card Ω : ℝ) := by
  sorry

end OMA.S_mo_185777
