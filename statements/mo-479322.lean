import Mathlib
/-! # Does a dual basis for the h-adic quantum enveloping algebra exist?
https://mathoverflow.net/questions/479322

We use only the matrix-coalgebra part of the Hopf pairing: pairing the matrix of coordinate generators against the enveloping algebra is a matrix representation. The obstruction already rules out h-adically dense span, without a uniqueness assumption.
-/
namespace OMA.S_mo_479322
abbrev R := PowerSeries ℂ
abbrev Idx := ℕ × ℕ × ℕ
abbrev Mat := Matrix (Fin 2) (Fin 2) R

def AdicSpans {A : Type*} [AddCommGroup A] [Module R A] (f : Idx → A) : Prop :=
  ∀ (x : A) (n : ℕ), ∃ (s : Finset Idx) (r : Idx → R) (y : A),
    x = (∑ p ∈ s, r p • f p) + (PowerSeries.X ^ n : R) • y

theorem main : ∀ (A U : Type*) [Ring A] [Algebra R A] [Ring U] [Algebra R U]
    (pair : A →ₗ[R] U →ₗ[R] R) (t : Matrix (Fin 2) (Fin 2) A)
    (H E F : U) (ρ : U →ₐ[R] Mat),
    (∀ u i j, pair (t i j) u = ρ u i j) →
    ρ H = !![1, 0; 0, -1] → ρ E = !![0, 1; 0, 0] → ρ F = !![0, 0; 1, 0] →
    ¬ ∃ f : Idx → A, AdicSpans f ∧ ∀ (p : Idx) (i j k : ℕ),
      pair (f p) (E^i * F^j * H^k) = if p = (i,j,k) then 1 else 0 := by sorry
end OMA.S_mo_479322
