import Mathlib

namespace OMA.S_mo_372427

open scoped BigOperators

/-- The complement of the hyperplanes defined by nonempty coordinate sums. -/
def Complement (n : ℕ) :=
  {x : Fin n → ℂ // ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, x i ≠ 0}

/-- Coefficient of the wedge of the logarithmic differentials in the standard
coordinate volume form. Rows of the determinant are indexed by the factors. -/
noncomputable def wedgeCoefficient {n : ℕ} (supports : Fin n → Finset (Fin n))
    (x : Complement n) : ℂ := by
  classical
  exact (Matrix.of fun i j : Fin n =>
    if j ∈ supports i then (∑ k ∈ supports i, x.val k)⁻¹ else 0).det

/-- Non-root vertices are named by the labels of their incoming edges.
The root is represented by `none`, which remains fixed under the parent map. -/
def parentStep {n : ℕ} (parent : Fin n → Option (Fin n)) :
    Option (Fin n) → Option (Fin n)
  | none => none
  | some i => parent i

def RootedTree {n : ℕ} (parent : Fin n → Option (Fin n)) : Prop :=
  ∀ i, (parentStep parent)^[n] (some i) = none

/-- Labels encountered from a vertex up to the root, including its incoming edge. -/
def pathLabels {n : ℕ} (parent : Fin n → Option (Fin n)) (i : Fin n) :
    Finset (Fin n) :=
  ((Finset.range n).image fun k => (parentStep parent)^[k] (some i)).filterMap id
    (by intro a b c ha hb; cases a <;> cases b <;> simp_all)

/-- Nikita Markarian's conjecture that tree forms span the top-degree
logarithmic forms of the resonance arrangement.
Source: https://mathoverflow.net/questions/372427 -/
theorem main : ∀ n : ℕ,
    Submodule.span ℂ
        {f : Complement n → ℂ | ∃ supports : Fin n → Finset (Fin n),
          (∀ i, (supports i).Nonempty) ∧ f = wedgeCoefficient supports} =
      Submodule.span ℂ
        {f : Complement n → ℂ | ∃ parent : Fin n → Option (Fin n),
          RootedTree parent ∧ f = wedgeCoefficient (pathLabels parent)} := by
  sorry

end OMA.S_mo_372427
