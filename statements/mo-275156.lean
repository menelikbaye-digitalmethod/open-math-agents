import Mathlib
open scoped Matrix.Norms.Elementwise

/-! # The dimension of the subspace of flat spin connections
https://mathoverflow.net/questions/275156

We test the proposed description on Minkowski space with its global spin frame.
Via the differential of the spin covering, spin connection coefficients are
so(1,3)-valued. The frame identifies connections with their four coefficients.
-/
namespace OMA.S_mo_275156
abbrev E := Fin 4 → ℝ
abbrev M := Matrix (Fin 4) (Fin 4) ℝ
abbrev Field := Fin 4 → E → M
def η : M := Matrix.diagonal ![-1,1,1,1]
def spin (A : Field) : Prop := ∀ i, ContDiff ℝ (⊤ : ℕ∞) (A i) ∧ ∀ p, (A i p).transpose * η + η * A i p = 0
def flat (A : Field) : Prop := ∀ p i j, fderiv ℝ (A j) p (Pi.single i 1) - fderiv ℝ (A i) p (Pi.single j 1) + A i p * A j p - A j p * A i p = 0

theorem main : ∃ S : AffineSubspace ℝ Field, (∀ A, A ∈ S ↔ spin A ∧ flat A) ∧ Module.finrank ℝ S.direction = 6 := by sorry
end OMA.S_mo_275156
