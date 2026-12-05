import Mathlib

/-! # Are affine maps (wrt to a connection), which preserve a tensor field, given by a PDE?
https://mathoverflow.net/questions/238666

Use the flat real line and the zero covariant two-tensor, so tensor
preservation imposes no additional restriction. For the flat connection
the pullback connection equation on a local diffeomorphism is `f'' = 0`.
The scalar jet coordinates are the base point and derivatives of orders
`0, …, k` (without factorial normalization). Closedness is taken in the
full jet bundle, not the invertible locus.
-/
namespace OMA.S_mo_238666
open scoped ContDiff

noncomputable def jet (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ × (Fin (k+1) → ℝ) :=
  (x, fun i => iteratedDeriv i.val f x)

def Preserves (U : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, deriv f x ≠ 0 ∧ deriv (deriv f) x = 0

def G : Set (ℝ × (Fin 2 → ℝ)) :=
  {j | ∃ (U : Set ℝ) (f : ℝ → ℝ) (x : ℝ), IsOpen U ∧ x ∈ U ∧
    Preserves U f ∧ jet 1 f x = j}

/-- A transitive example in which the first-jet set is an open submanifold,
but is not closed, and even increasing the order cannot yield a closed PDE.
The local solution condition is tested on every open domain. -/
theorem main :
    (∀ x y : ℝ, ∃ f : ℝ → ℝ, Preserves Set.univ f ∧ f x = y) ∧
    G = {j | j.2 1 ≠ 0} ∧ IsOpen G ∧ ¬ IsClosed G ∧
    ¬ ∃ (k : ℕ) (P : Set (ℝ × (Fin (k+1) → ℝ))), IsClosed P ∧
      ∀ (U : Set ℝ) (f : ℝ → ℝ), IsOpen U → ContDiffOn ℝ ∞ f U →
        (Preserves U f ↔ ∀ x ∈ U, jet k f x ∈ P) := by
  sorry

end OMA.S_mo_238666
