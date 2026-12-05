import Mathlib

/-! # Regularity of simplices, part deux
https://mathoverflow.net/questions/105395 -/

namespace OMA.S_mo_105395

/-- Direction space of the closed affine hull of a subfamily. -/
def directions {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : I → H) (s : Set I) : Submodule ℝ H :=
  (Submodule.span ℝ {x | ∃ i ∈ s, ∃ j ∈ s, x = v i - v j}).topologicalClosure

/-- In the closed affine hull of the simplex, each opposite facet spans a closed
hyperplane and the unit normal points toward the omitted vertex. -/
def FacetNormals {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v n : I → H) : Prop :=
  directions v Set.univ = ⊤ ∧
  (∀ i, ‖n i‖ = 1) ∧
  (∀ i, ∀ x : H, x ∈ directions v ({i}ᶜ : Set I) ↔ inner ℝ (n i) x = 0) ∧
  (∀ i j, i ≠ j → 0 < inner ℝ (n i) (v i - v j))

abbrev Model := lp (fun _ : ℕ => ℝ) 2

/-- The common cosine (up to sign) must vanish, and infinitely many pairwise
noncongruent simplices realize this angle. -/
theorem main :
    (∀ {I H : Type} [Infinite I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (v n : I → H) (c : ℝ),
      FacetNormals v n → (∀ i j, i ≠ j → inner ℝ (n i) (n j) = c) → c = 0) ∧
    (∃ v n : ℕ → ℕ → Model,
      (∀ k, FacetNormals (v k) (n k) ∧
        ∀ i j, i ≠ j → inner ℝ (n k i) (n k j) = 0) ∧
      ∀ k l, k ≠ l → ¬ ∃ e : ℕ ≃ ℕ,
        ∀ i j, dist (v k i) (v k j) = dist (v l (e i)) (v l (e j))) := by
  sorry

end OMA.S_mo_105395
