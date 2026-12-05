import Mathlib

/-!
# Comparing an integral to zero by slicing and stacking

Marty, MathOverflow question 346454 (2019), updated conjecture:
https://mathoverflow.net/questions/346454 (CC BY-SA 4.0).
Formalization by AndrewG179. Stabilization is used in the author's sense:
the graph stays entirely on one side of the axis. Rational functions over ℚ
are presented as quotients of integer polynomials after clearing denominators.
Bounding all presentations is equivalent to bounding reduced ones: for each
fixed degree and height there are only finitely many possible presentations.
-/
namespace OMA.S_mo_346454

/-- Starting at `a`, cut at the listed right endpoints. Alternate orientations. -/
noncomputable def stack (f : ℝ → ℝ) (x : ℝ) : Bool → ℝ → List ℝ → ℝ
  | _, _, [] => 0
  | rev, a, b :: bs =>
      (b-a) * f (if rev then b-(b-a)*x else a+(b-a)*x) + stack f x (!rev) b bs

/-- One stacking step, determined on the interval by all the interior zeros.
The identically zero function is already stable. -/
def Step (f g : ℝ → ℝ) : Prop :=
  ((∀ x ∈ Set.Icc (0:ℝ) 1, f x = 0) ∧ (∀ x ∈ Set.Icc (0:ℝ) 1, g x = 0)) ∨
  ∃ roots : List ℝ, (0 :: (roots ++ [1])).Pairwise (· < ·) ∧
    (∀ x, x ∈ roots ↔ x ∈ Set.Ioo (0:ℝ) 1 ∧ f x = 0) ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, g x = stack f x false 0 (roots ++ [1])

def height (p : Polynomial ℤ) : ℕ := p.support.sup (fun k => (p.coeff k).natAbs)

theorem main : ∃ B : ℕ → ℕ → ℕ, ∀ (p q : Polynomial ℤ),
    (∀ x ∈ Set.Icc (0:ℝ) 1, q.eval₂ (Int.castRingHom ℝ) x ≠ 0) →
    ∀ orbit : ℕ → ℝ → ℝ,
    (∀ x ∈ Set.Icc (0:ℝ) 1, orbit 0 x = p.eval₂ (Int.castRingHom ℝ) x /
      q.eval₂ (Int.castRingHom ℝ) x) → (∀ n, Step (orbit n) (orbit (n+1))) →
    ∀ n ≥ B (max p.natDegree q.natDegree) (max (height p) (height q)),
      (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ orbit n x) ∨
      (∀ x ∈ Set.Icc (0:ℝ) 1, orbit n x ≤ 0) := by
  sorry

end OMA.S_mo_346454
