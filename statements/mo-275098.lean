import Mathlib
/-! Does one need Second Order Logic to do Calculus?
https://mathoverflow.net/questions/275098 -/
namespace OMA.S_mo_275098
open FirstOrder
open scoped Topology
inductive Fn : ℕ → Type
| zero : Fn 0
| app : Fn 1
| abs : Fn 1
| sub : Fn 2
inductive Rel : ℕ → Type
| lt : Rel 2
def L : Language := ⟨Fn, Rel⟩
def realStructure (f : ℝ → ℝ) : L.Structure ℝ where
  funMap := fun {n} s => match (s : Fn n) with
    | .zero => fun _ => 0
    | .app => fun a => f (a 0)
    | .abs => fun a => |a 0|
    | .sub => fun a => a 0 - a 1
  RelMap := fun {n} s => match (s : Rel n) with
    | .lt => fun a => a 0 < a 1
/-- Uniform first-order definability of the punctured limit relation on ℝ. -/
theorem main : Uncountable ℝ ∧ ∃ φ : L.Formula (Fin 2),
    ∀ (f : ℝ → ℝ) (a b : ℝ),
      letI := realStructure f
      φ.Realize ![a, b] ↔ Filter.Tendsto f (nhdsWithin a ({a}ᶜ)) (𝓝 b) := by sorry
end OMA.S_mo_275098
