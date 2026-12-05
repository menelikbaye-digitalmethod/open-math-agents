import Mathlib

namespace OMA.S_arxiv_2108_06377

open scoped BigOperators

/-- The coordinatewise logarithms of the strictly positive points of the
number graph profile. A point counts homomorphisms into one common graph. -/
noncomputable def logProfile {s : ℕ} (v : Fin s → ℕ)
    (H : (i : Fin s) → SimpleGraph (Fin (v i))) : Set (Fin s → ℝ) :=
  {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    ∀ i : Fin s, 0 < Nat.card (H i →g G) ∧
      x i = Real.log (Nat.card (H i →g G) : ℝ)}

/-- The closure of the conical hull of the log profile, which equals its
logarithmic limit set by the Hadamard product property. -/
noncomputable def tropicalization {s : ℕ} (v : Fin s → ℕ)
    (H : (i : Fin s) → SimpleGraph (Fin (v i))) : Set (Fin s → ℝ) :=
  closure {x | ∃ (k : ℕ) (c : Fin k → ℝ) (p : Fin k → Fin s → ℝ),
    (∀ j, 0 ≤ c j ∧ p j ∈ logProfile v H) ∧
    ∀ i, x i = ∑ j : Fin k, c j * p j i}

/-- Conjecture 2.14 of Blekherman and Raymond. The rational matrix gives
a finite homogeneous half-space description of the tropicalization.
Source: https://arxiv.org/html/2108.06377 -/
theorem main :
    ∀ (s : ℕ) (v : Fin s → ℕ)
      (H : (i : Fin s) → SimpleGraph (Fin (v i))),
      (∀ i, (H i).Connected) →
      ∃ (k : ℕ) (A : Matrix (Fin k) (Fin s) ℚ),
        tropicalization v H =
          {x | ∀ j : Fin k, 0 ≤ ∑ i : Fin s, (A j i : ℝ) * x i} := by
  sorry

end OMA.S_arxiv_2108_06377
