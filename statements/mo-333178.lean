import Mathlib

/-!
# Quasiconvexity of log determinant on a relaxed Stiefel manifold

Source: https://mathoverflow.net/questions/333178
Credit: @marcusbuffett

We answer the specified single-channel log-determinant question in the
negative with strictly reduced rank and P > N. This also gives a counterexample
to the unconditional claim for several channels by taking K = 1.
-/
namespace OMA.S_mo_333178

open Matrix
open scoped ComplexOrder
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def domain (m n : ℕ) : Set (Mat m n) :=
  {L | ((1 : Mat n n) - L.conjTranspose * L).PosSemidef}

noncomputable def value {m n p : ℕ} (H : Mat p m) (L : Mat m n) : ℝ :=
  Real.log (((1 : Mat p p) + H * (L * L.conjTranspose) * H.conjTranspose).det.re)

theorem main : ∃ (m n p : ℕ) (H : Mat p m), 0 < n ∧ n < m ∧ n < p ∧
    ¬ QuasiconvexOn ℝ (domain m n) (value (n := n) H) := by sorry

end OMA.S_mo_333178
