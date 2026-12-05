import Mathlib

/-!
# Comparison between different elliptic operators

Source: Matías Díaz Vera, https://mathoverflow.net/questions/507046 .
The author asks for conditions for comparison between two divergence-form operators,
and specifically asks whether ellipticity of the difference suffices, welcoming a
counterexample. We state the requested counterexample, not a characterization of
all conditions for comparison. In fact the failure occurs on the smooth bounded
unit ball in every positive dimension, even for constant scalar coefficient fields:
we allow arbitrary positive scalar coefficients `a < b`. The corresponding three
coefficient matrices `a I`, `b I`, `(b-a) I` are uniformly positive. For a constant
scalar coefficient `a`, the divergence-form operator is `-a` times the sum of the
pure second coordinate derivatives. The squared radius inequalities below specify
the closed ball, its sphere, and the open ball respectively.
-/

namespace OMA.S_mo_507046

open scoped ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ

noncomputable def radiusSq {n : ℕ} (x : Point n) : ℝ := ∑ i, x i ^ 2

noncomputable def ellipticOp {n : ℕ} (a : ℝ) (u : Point n → ℝ) (x : Point n) : ℝ :=
  -a * ∑ i, iteratedDeriv 2 (fun t : ℝ => u (Function.update x i (x i + t))) 0

theorem main : ∀ (n : ℕ), 0 < n → ∀ a b : ℝ, 0 < a → a < b →
    ∃ u v : Point n → ℝ,
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ x, radiusSq x ≤ 1 → 0 ≤ u x ∧ 0 ≤ v x) ∧
      (∀ x, radiusSq x = 1 → v x ≤ u x) ∧
      (∀ x, radiusSq x < 1 → ellipticOp b v x ≤ ellipticOp a u x) ∧
      ∃ x, radiusSq x < 1 ∧ u x < v x := by
  sorry

end OMA.S_mo_507046
