import Mathlib

/-! # Weak admissibility in algebraic families
https://mathoverflow.net/questions/106408

Counterexample: on the principal open D(X) of the affine line over Q_p take
one generator e, Frobenius e ↦ X e (ground isocrystal field Q_p, so its
Frobenius on scalars is the identity), and the filtration of weight zero.
At a rational point x the Newton/Hodge equality is |x|_p = 1; the only
subobjects of a line are zero and the whole line. We test on rational
points: a closed subset of D(X) restricts there to the common zeros of
polynomials (clear powers of X in Laurent polynomials). Thus failure for
both traces rules out closedness and openness on the scheme itself.
-/
namespace OMA.S_mo_106408

/-- Relative polynomial zero sets on the punctured affine line. -/
def ClosedTrace {K : Type*} [Field K] (s : Set K) : Prop :=
  ∃ I : Set (Polynomial K), ∀ x : K, x ≠ 0 → (x ∈ s ↔ ∀ f ∈ I, f.eval x = 0)

/-- Weak admissibility of a weight-zero filtered Frobenius line with scalar a. -/
def WALine {p : ℕ} [Fact p.Prime] (a : ℚ_[p]) : Prop := ‖a‖ = 1

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ¬ ClosedTrace {x : ℚ_[p] | WALine x} ∧
    ¬ ClosedTrace {x : ℚ_[p] | ¬ WALine x} := by sorry
end OMA.S_mo_106408
