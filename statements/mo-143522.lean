import Mathlib

/-! # Weighted projective space with rational or real weights
Source: https://mathoverflow.net/questions/143522

Rational weights are interpreted on the additive universal cover of ℂ*. They
have exactly the orbit equivalence relation of signed integral weights. The
coordinate slices are quotients by finite groups of roots of unity. For general
real weights the universal-cover formula descends to ℂ* precisely for integral
weights: choosing a branch does not supply the proposed ℂ* action.
-/
namespace OMA.S_mo_143522

def coverOrbit {n : ℕ} (w : Fin n → ℝ) (x y : Fin n → ℂ) : Prop :=
  ∃ t : ℂ, ∀ i, y i = Complex.exp ((w i : ℂ) * t) * x i

def intOrbit {n : ℕ} (a : Fin n → ℤ) (x y : Fin n → ℂ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ ∀ i, y i = z ^ a i * x i

def slice {n : ℕ} (j : Fin n) := {x : Fin n → ℂ // x j = 1}

theorem main :
    (∀ {n : ℕ} (q : Fin n → ℚ), (∀ i, q i ≠ 0) →
      ∃ (d : ℕ) (a : Fin n → ℤ), 0 < d ∧
        (∀ i, (a i : ℝ) = (d : ℝ) * (q i : ℝ) ∧ a i ≠ 0) ∧
        (∀ x y, coverOrbit (fun i => (q i : ℝ)) x y ↔ intOrbit a x y) ∧
        (∀ (j : Fin n) (x : Fin n → ℂ), x j ≠ 0 →
          ∃ y : slice j, intOrbit a x y.val) ∧
        (∀ (j : Fin n) (x y : slice j), intOrbit a x.val y.val ↔
          ∃ z : ℂ, z ^ (a j).natAbs = 1 ∧ ∀ i, y.val i = z ^ a i * x.val i)) ∧
    (∀ {n : ℕ} (w : Fin n → ℝ),
      (∀ (s t : ℂ), Complex.exp s = Complex.exp t →
        ∀ i, Complex.exp ((w i : ℂ) * s) = Complex.exp ((w i : ℂ) * t)) ↔
      ∃ a : Fin n → ℤ, ∀ i, w i = (a i : ℝ)) := by sorry

end OMA.S_mo_143522
