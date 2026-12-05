import Mathlib

open scoped BigOperators ENNReal

namespace OMA.S_arxiv_2609_39917

/-- Unimodularity tests the minors of size equal to the rank over ℚ. -/
private def IsUnimodular {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  let r := (M.map fun x : ℤ => (x : ℚ)).rank
  ∀ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
    (M.submatrix rows cols).det ∈ ({-1, 0, 1} : Set ℤ)

private noncomputable def fiberCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (a : Fin m → ℤ) : ℝ≥0∞ :=
  ({y : Fin n → ℕ | M.mulVec (fun j => (y j : ℤ)) = a} : Set _).encard.toENNReal

/-- An empty fiber with positive weight gives a zero geometric mean.
Otherwise the finite subproducts are increasing and their supremum
defines the product for arbitrary support. -/
private noncomputable def weightedProduct {m : ℕ} (count : (Fin m → ℤ) → ℝ≥0∞)
    (weight : (Fin m → ℤ) → ℝ) : ℝ≥0∞ := by
  classical
  exact if ∃ a, 0 < weight a ∧ count a = 0 then 0
    else ⨆ s : Finset (Fin m → ℤ), ∏ a ∈ s, ENNReal.rpow (count a) (weight a)

/-- Question 1.6 of Leake and Mohammadi Yekta. Compare the fiber count at
an integral mean with the weighted geometric mean of the fiber counts. -/
theorem main :
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℤ),
      IsUnimodular M →
      ∀ (weight : (Fin m → ℤ) → ℝ) (b : Fin m → ℤ),
        (∀ a, 0 ≤ weight a) → HasSum weight 1 →
        (∀ i, HasSum (fun a : Fin m → ℤ => weight a * (a i : ℝ)) (b i : ℝ)) →
        weightedProduct (fiberCount M) weight ≤ fiberCount M b := by
  sorry

end OMA.S_arxiv_2609_39917
