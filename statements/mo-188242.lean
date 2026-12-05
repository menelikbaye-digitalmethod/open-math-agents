import Mathlib
/-! # Newvectors in tensor product representations
https://mathoverflow.net/questions/188242

Basis model for the algebraic restricted tensor product (including the ordinary
binary tensor product for a two-element place set). At each place choose a
Hamel basis containing the distinguished newvector `b i`. Pure basis tensors
are indexed by finite deviations from `b`. The local tests `A i k` are the
level-subgroup operators with prescribed eigenvalues `χ i k`; at infinity
include the archimedean newform-type conditions. The hypothesis is local
newvector uniqueness. Testing the separate factors is equivalent to testing
the product with the product character (restrict to one coordinate, or compose).
-/
namespace OMA.S_mo_188242
variable {I : Type} (D : I → Type) (b : ∀ i, D i)
def Config := {s : (∀ i, D i) // {i | s i ≠ b i}.Finite}
def base : Config D b := ⟨b, by simp⟩
noncomputable def replace (s : Config D b) (i : I) (a : D i) : Config D b := by
  classical
  refine ⟨Function.update s.val i a, (s.property.insert i).subset ?_⟩
  intro j hj
  by_cases h : j = i
  · simp [h]
  · apply Set.mem_insert_of_mem
    change Function.update s.val i a j ≠ b j at hj
    simpa [Function.update_of_ne h] using hj
/-- Coefficients in one slot with all other basis labels fixed. -/
noncomputable def slice (x : Config D b →₀ ℂ) (s : Config D b) (i : I) : D i →₀ ℂ := by
  classical
  exact Finsupp.comapDomain (replace D b s i) x (by intro a _ c _ h; have e := congrArg (fun t : Config D b => t.val i) h; simpa [replace] using e)
theorem main : ∀ (K : I → Type) (A : ∀ i, K i → Module.End ℂ (D i →₀ ℂ)) (χ : ∀ i, K i → ℂ),
  (∀ i (y : D i →₀ ℂ), (∀ k, A i k y = χ i k • y) ↔ ∃ c : ℂ, y = Finsupp.single (b i) c) →
  ∀ x : Config D b →₀ ℂ, (∀ i k s, A i k (slice D b x s i) = χ i k • slice D b x s i) ↔ ∃ c : ℂ, x = Finsupp.single (base D b) c := by sorry
end OMA.S_mo_188242
