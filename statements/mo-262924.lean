import Mathlib
/-! # Numerical algorithm for extracting the coefficients of transseries
https://mathoverflow.net/questions/262924
-/
namespace OMA.S_mo_262924

abbrev Pos := {x : ℝ // 0 < x}

/-- Local determination by finitely many exact oracle answers. -/
def FiniteQuery (A : (Pos → ℝ) → ℝ) : Prop :=
  ∀ f, ∃ s : Finset Pos, ∀ g, (∀ x ∈ s, f x = g x) → A f = A g

/-- Zero and the computable linearly cut-off exponentials. -/
def TestInput (f : Pos → ℝ) : Prop :=
  f = (fun _ => 0) ∨ ∃ n : ℕ, f = fun x => Real.exp (-1 / x.val) * max 0 (min 1 (2 - (n : ℝ) * x.val))

theorem main : ¬ ∃ A : (Pos → ℝ) → ℝ, FiniteQuery A ∧
  ∀ f, TestInput f → ∀ d : ℝ, (∃ ε : ℝ, 0 < ε ∧ ∀ x : Pos, x.val < ε → f x = d * Real.exp (-1 / x.val)) → |A f - d| ≤ 1/4 := by sorry
end OMA.S_mo_262924
