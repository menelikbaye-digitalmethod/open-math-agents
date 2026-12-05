import Mathlib

open scoped BigOperators Matrix

namespace OMA.S_mo_114530

/-- A finite system of linear constraints, of the kind accepted by an LP or
BLEIC solver, in the original variables `x : Fin n → ℝ` together with `m`
auxiliary real (continuous) variables `y : Fin m → ℝ`: `k` linear inequalities
`A x + B y ≤ c` and `l` linear equalities `E x + F y = d`. Box constraints are
special linear inequalities, so they are included. -/
structure LinearSystem (n m : ℕ) where
  k : ℕ
  l : ℕ
  A : Matrix (Fin k) (Fin n) ℝ
  B : Matrix (Fin k) (Fin m) ℝ
  c : Fin k → ℝ
  E : Matrix (Fin l) (Fin n) ℝ
  F : Matrix (Fin l) (Fin m) ℝ
  d : Fin l → ℝ

/-- The point `(x, y)` satisfies every constraint of the system. -/
def LinearSystem.Sat {n m : ℕ} (S : LinearSystem n m) (x : Fin n → ℝ)
    (y : Fin m → ℝ) : Prop :=
  (∀ i, (S.A *ᵥ x) i + (S.B *ᵥ y) i ≤ S.c i) ∧
  (∀ j, (S.E *ᵥ x) j + (S.F *ᵥ y) j = S.d j)

/-- The values of `x` that the system allows (the auxiliary variables are
projected out). -/
def LinearSystem.feasibleX {n m : ℕ} (S : LinearSystem n m) : Set (Fin n → ℝ) :=
  {x | ∃ y : Fin m → ℝ, S.Sat x y}

/-- The constraint of the question: `|x₁| + |x₂| + ... + |xₙ| = 1`. -/
def AbsSumOne (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∑ i, |x i| = 1}

/-- The question asks how to impose `|A| + |B| + |C| + ... = 1` (about 100
variables) as linear constraints in a solver that accepts only linear
equalities and inequalities, without one constraint per sign pattern and
without 0/1 indicator variables.

Answer: this is impossible. For every `n ≥ 1`, every number `m` of auxiliary
continuous variables and every finite system of linear equalities and
inequalities in `(x, y)`, the set of `x` admitted by the system is never
exactly `{x | ∑ |xᵢ| = 1}` (that set is not convex, while the projection of a
polyhedron is). -/
theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (m : ℕ) (S : LinearSystem n m),
     
    S.feasibleX ≠ AbsSumOne n := by
  sorry

end OMA.S_mo_114530
