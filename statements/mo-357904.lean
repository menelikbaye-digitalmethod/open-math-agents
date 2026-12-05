import Mathlib
/-! # Sato-Tate for modular forms
https://mathoverflow.net/questions/357904

We use the normalized Hecke coefficients λ(m) = a(m)/m^((k-1)/2) of a normalized eigenform with trivial character. At primes away from the level their Hecke relation has determinant one. The prime Sato–Tate theorem is taken as known, in its continuous-test-function formulation. -/
namespace OMA.S_mo_357904
open Filter MeasureTheory
open scoped Topology
def primes (N X : ℕ) := (Finset.range (X+1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)
noncomputable def avg (N X : ℕ) (g : ℕ → ℝ) := (∑ p ∈ primes N X, g p) / ((primes N X).card : ℝ)
noncomputable def tracePower (n : ℕ) (x : ℝ) := (Polynomial.Chebyshev.U ℝ n).eval (x/2)
noncomputable def ST (g : ℝ → ℝ) := ∫ θ in (0 : ℝ)..Real.pi, g (2 * Real.cos θ) * (2 / Real.pi * Real.sin θ ^ 2)

theorem main : ∀ (N : ℕ) (_ : 0 < N) (a : ℕ → ℝ), a 1 = 1 →
  (∀ p, Nat.Prime p → ¬ p ∣ N → ∀ m : ℕ, a (p^(m+2)) = a p * a (p^(m+1)) - a (p^m)) →
  (∀ g : ℝ → ℝ, Continuous g → Tendsto (fun X => avg N X (fun p => g (a p))) atTop (𝓝 (ST g))) →
  ∀ n : ℕ, ∀ g : ℝ → ℝ, Continuous g → Tendsto (fun X => avg N X (fun p => g (a (p^n)))) atTop (𝓝 (ST (fun x => g (tracePower n x)))) := by sorry
end OMA.S_mo_357904
