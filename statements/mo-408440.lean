import Mathlib

/-! # Stronger estimates for dynamical analogue of a sum of multiplicative order and primes
Source: https://mathoverflow.net/questions/408440

A necessary condition for the requested finite upper bounds, with the hypotheses
on the polynomial and starting point as stated in the question, is convergence
of the displayed nonnegative prime series.
-/

namespace OMA.S_mo_408440

noncomputable def orbitSize (φ : Polynomial ℤ) (α : ℤ) (p : ℕ) : ℕ :=
  (Set.range fun n : ℕ => ((fun x : ZMod p => φ.eval₂ (Int.castRingHom (ZMod p)) x)^[n]) (α : ZMod p)).ncard

theorem main : ∀ (φ : Polynomial ℤ) (α : ℤ) (s l : ℝ), 0 < s → 1 ≤ l →
    Summable (fun p : Nat.Primes =>
      Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * Real.exp (s * (orbitSize φ α (p : ℕ) : ℝ) ^ l))) := by
  sorry

end OMA.S_mo_408440
