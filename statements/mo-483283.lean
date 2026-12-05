import Mathlib
/-! # Resolution of constant sheaf by L² function sheaves
Source: https://mathoverflow.net/questions/483283

The asserted sheaf property fails: on the compact Hausdorff space OnePoint ℕ,
for every finite full-support regular Borel measure, the singleton cover of
the open copy of ℕ admits compatible square-integrable sections with no
square-integrable gluing. Sections are represented by complex-valued functions;
all agreements are almost-everywhere agreements, as required for L².
-/
namespace OMA.S_mo_483283
open MeasureTheory Set Filter
local instance : MeasurableSpace (OnePoint ℕ) := borel _
local instance : BorelSpace (OnePoint ℕ) := ⟨rfl⟩
theorem main :
  ∀ (μ : Measure (OnePoint ℕ)) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [μ.Regular],
  ∃ (U : Set (OnePoint ℕ)) (V : ℕ → Set (OnePoint ℕ))
    (s : ℕ → OnePoint ℕ → ℂ),
    IsOpen U ∧ (∀ n, IsOpen (V n)) ∧ (⋃ n, V n) = U ∧
    (∀ n, MemLp (s n) 2 (μ.restrict (V n))) ∧
    (∀ n m, s n =ᵐ[μ.restrict (V n ∩ V m)] s m) ∧
    ¬ ∃ g : OnePoint ℕ → ℂ, MemLp g 2 (μ.restrict U) ∧
      ∀ n, g =ᵐ[μ.restrict (V n)] s n := by sorry
end OMA.S_mo_483283
