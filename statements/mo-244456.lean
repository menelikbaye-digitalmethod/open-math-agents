import Mathlib

/-!
# An affine-invariant metric on unimodular polynomial matrices

Source: https://mathoverflow.net/questions/244456
Credit: @marcusbuffett

Equip the group of invertible real matrices with a continuous
left-invariant metric. The supremum of the distances between
evaluations on the unit interval defines a left-invariant metric on
the group of invertible real polynomial matrices. Its restriction to
constant matrices is the original metric.
-/

namespace OMA.S_mo_244456

open Matrix Polynomial

noncomputable def evaluate (n : ℕ) (t : ℝ) :
    GL (Fin n) ℝ[X] →* GL (Fin n) ℝ :=
  GeneralLinearGroup.map (evalRingHom t)

noncomputable def constants (n : ℕ) :
    GL (Fin n) ℝ →* GL (Fin n) ℝ[X] :=
  GeneralLinearGroup.map C

theorem main :
    ∀ (n : ℕ) (m : MetricSpace (GL (Fin n) ℝ)),
      Continuous (fun p : GL (Fin n) ℝ × GL (Fin n) ℝ =>
        @dist _ m.toDist p.1 p.2) →
      (∀ A B C : GL (Fin n) ℝ, @dist _ m.toDist (A * B) (A * C) = @dist _ m.toDist B C) →
      ∃ M : MetricSpace (GL (Fin n) ℝ[X]),
        (∀ A B : GL (Fin n) ℝ[X], @dist _ M.toDist A B =
          ⨆ t : Set.Icc (0 : ℝ) 1, @dist _ m.toDist (evaluate n t A) (evaluate n t B)) ∧
        (∀ A B C : GL (Fin n) ℝ[X],
          @dist _ M.toDist (A * B) (A * C) = @dist _ M.toDist B C) ∧
        ∀ A B : GL (Fin n) ℝ,
          @dist _ M.toDist (constants n A) (constants n B) = @dist _ m.toDist A B := by
  sorry

end OMA.S_mo_244456
