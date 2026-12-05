import Mathlib

/-!
# A conjugate-gradient estimate for several spectral intervals

Source: https://mathoverflow.net/questions/471804

Write the error in an orthonormal eigenbasis of the real positive definite
system. Exact-arithmetic CG minimizes the squared energy among the normalized
residual-polynomial errors of degree at most the iteration number. On m ordered
positive spectral intervals, set G(X) equal to the product of the 2m endpoint
factors and D to the maximum of -G on their union. After 2mk steps the energy
norm contracts by at least the factor 1/T_k(1+2G(0)/D), with exact termination
in at most 2m steps when D vanishes. Singleton intervals are allowed.
-/

namespace OMA.S_mo_471804

open Polynomial

def bands {m : ℕ} (a b : Fin m → ℝ) : Set ℝ := ⋃ i, Set.Icc (a i) (b i)

noncomputable def gapPoly {m : ℕ} (a b : Fin m → ℝ) : ℝ[X] :=
  ∏ i, (X-C (a i))*(X-C (b i))

noncomputable def depth {m : ℕ} (a b : Fin m → ℝ) : ℝ :=
  sSup ((fun x => -(gapPoly a b).eval x) '' bands a b)

def energy {n : ℕ} (ev e : Fin n → ℝ) : ℝ := ∑ i, ev i * (e i)^2

def cgError {n : ℕ} (ev e₀ e : Fin n → ℝ) (j : ℕ) : Prop :=
  (∃ p : ℝ[X], p.natDegree ≤ j ∧ p.eval 0 = 1 ∧ ∀ i, e i = p.eval (ev i) * e₀ i) ∧
  ∀ p : ℝ[X], p.natDegree ≤ j → p.eval 0 = 1 →
    energy ev e ≤ energy ev (fun i => p.eval (ev i) * e₀ i)

theorem main : ∀ (m n : ℕ) (a b : Fin m → ℝ) (ev e₀ : Fin n → ℝ),
    0 < m → (∀ i, 0 < a i ∧ a i ≤ b i) → (∀ i j, i < j → b i ≤ a j) →
    (∀ i, ev i ∈ bands a b) →
    let G := gapPoly a b
    let D := depth a b
    0 < G.eval 0 ∧ 0 ≤ D ∧
    (D = 0 → ∀ e, cgError ev e₀ e (2*m) → e = 0) ∧
    (0 < D → ∀ (k : ℕ) e, cgError ev e₀ e (2*m*k) →
      Real.sqrt (energy ev e) ≤ Real.sqrt (energy ev e₀) /
        (Chebyshev.T ℝ (k:ℤ)).eval (1+2*G.eval 0/D)) := by
  sorry

end OMA.S_mo_471804
