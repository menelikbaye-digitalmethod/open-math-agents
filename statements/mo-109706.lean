import Mathlib
/-! # Minimizing the Fourier peak by permutations
https://mathoverflow.net/questions/109706
-/
namespace OMA.S_mo_109706
open scoped NNReal
noncomputable def coeff (x : List ℂ) (k : Fin x.length) : ℂ :=
  ∑ j : Fin x.length, x[j.val] * Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) * (k.val : ℂ)) / (x.length : ℂ))
noncomputable def peak (x : List ℂ) : ℝ≥0 := Finset.univ.sup fun k => ‖coeff x k‖₊
/-- Stop when the incumbent attains the invariant DC lower bound. -/
def search {α : Type*} (stop : α → Bool) (improves : α → α → Bool) (a : α) : List α → α
  | [] => a
  | b :: bs => if stop a then a else search stop improves (if improves b a then b else a) bs
noncomputable def arrange {α : Type*} (signal : List α → List ℂ) (x : List α) :=
  search (fun a => decide (peak (signal a) ≤ ‖(signal x).sum‖₊))
    (fun b a => decide (peak (signal b) < peak (signal a))) x x.permutations

theorem main : (∀ x : List ℂ, x ≠ [] → (arrange id x).Perm x ∧ ∀ y : List ℂ, y.Perm x → peak (arrange id x) ≤ peak y) ∧
  (∀ B : List (List ℂ), B ≠ [] → (∀ b ∈ B, b ≠ [] ∧ ∃ r : ℝ, ∀ z ∈ b, ‖z‖ = r) →
    (arrange List.flatten B).Perm B ∧ ∀ C : List (List ℂ), C.Perm B → peak (arrange List.flatten B).flatten ≤ peak C.flatten) := by sorry
end OMA.S_mo_109706
