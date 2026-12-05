import Mathlib

/-!
# The set of polytopes with given f-vector

Source: https://mathoverflow.net/questions/313517 (Avi Steiner, 22 October 2018).
Credit: @antigravity

Let `f = (f_0, ..., f_n) ∈ ℕ^{n+1}`. Let `X` be the set of all ordered `f_0`-tuples in `ℝ^n`
whose convex hull has `f` as its `f`-vector, assuming `X` is nonempty. The question asks
whether `X` is locally closed, or more generally constructible, in the Zariski topology on
`ℝ^{f_0 * n}`.
-/

namespace OMA.S_mo_313517

/-- A nonempty face of a convex set `P ⊆ ℝ^n`. -/
def IsFace {n : ℕ} (F P : Set (Fin n → ℝ)) : Prop :=
  F.Nonempty ∧ Convex ℝ F ∧ F ⊆ P ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • x + t • y ∈ F → x ∈ F ∧ y ∈ F

/-- The `f`-vector of a convex set `P ⊆ ℝ^n`, where component `k` counts the nonempty
`k`-dimensional faces of `P`. -/
noncomputable def fVector {n : ℕ} (P : Set (Fin n → ℝ)) : Fin (n + 1) → ℕ :=
  fun k => Set.ncard {F : Set (Fin n → ℝ) | IsFace F P ∧ Module.finrank ℝ (vectorSpan ℝ F) = k}

/-- The set of ordered `f_0`-tuples in `ℝ^n` whose convex hull has `f`-vector `f`. -/
def polytopesWithFVector (n : ℕ) (f : Fin (n + 1) → ℕ) : Set (Fin (f 0) → Fin n → ℝ) :=
  {p | fVector (convexHull ℝ (Set.range p)) = f}

/-- A subset of `ℝ^{m * n}` is Zariski closed if it is the common zero locus of a set of
real polynomials in `m * n` variables. -/
def IsZariskiClosed {m n : ℕ} (S : Set (Fin m → Fin n → ℝ)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin m × Fin n) ℝ),
    S = {x | ∀ p ∈ P, MvPolynomial.eval (Function.uncurry x) p = 0}

/-- A subset of `ℝ^{m * n}` is Zariski constructible if it is a finite union of Zariski locally
closed sets (intersections of a Zariski open set and a Zariski closed set). -/
def IsZariskiConstructible {m n : ℕ} (S : Set (Fin m → Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (U C : Fin k → Set (Fin m → Fin n → ℝ)),
    (∀ i, IsZariskiClosed (U i)ᶜ) ∧ (∀ i, IsZariskiClosed (C i)) ∧ S = ⋃ i, U i ∩ C i

/-- For every `n` and every `f ∈ ℕ^{n+1}` with nonempty `polytopesWithFVector n f`, the set
`polytopesWithFVector n f` is Zariski constructible. -/
theorem main : ∀ (n : ℕ) (f : Fin (n + 1) → ℕ),
    (polytopesWithFVector n f).Nonempty → IsZariskiConstructible (polytopesWithFVector n f) := by
  sorry

end OMA.S_mo_313517
