import Mathlib

/-!
# Maximum size and constructions for uniform constant-intersection designs

Source: https://mathoverflow.net/questions/269548

The question asks for the maximum number of blocks `|B|` and extremal constructions for a family
`B` of `k`-element subsets of a `v`-element ground set such that any two distinct blocks intersect
in exactly `λ` elements (`0 ≤ λ < k ≤ v`).

`main` formalizes three fundamental results for such `(v, k, λ)` uniform constant-intersection
designs:
1. Fisher's inequality (dual form): `|B| ≤ v` for all `0 ≤ λ < k ≤ v`.
2. Deza's theorem for `λ = 1` (`2 ≤ k ≤ v`): either all blocks share a common point (a sunflower
   with `|B| ≤ (v - 1) / (k - 1)`), or `|B| ≤ k^2 - k + 1`.
3. Extremal `|B| = v` constructions for `k = 1, λ = 0` (`1 ≤ v`) and `k = v - 1, λ = v - 2`
   (`2 ≤ v`).
-/

namespace OMA.S_mo_269548

theorem main :
    (∀ (v k lam : ℕ), lam < k → k ≤ v →
        ∀ (B : Finset (Finset (Fin v))),
          (∀ A ∈ B, A.card = k) →
          (∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = lam) →
          B.card ≤ v) ∧
    (∀ (v k : ℕ), 2 ≤ k → k ≤ v →
        ∀ (B : Finset (Finset (Fin v))),
          (∀ A ∈ B, A.card = k) →
          (∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = 1) →
          ((∃ x : Fin v, ∀ A ∈ B, x ∈ A) ∧ B.card ≤ (v - 1) / (k - 1)) ∨
            B.card ≤ k ^ 2 - k + 1) ∧
    (∀ (v : ℕ), 1 ≤ v →
        ∃ (B : Finset (Finset (Fin v))),
          B.card = v ∧ (∀ A ∈ B, A.card = 1) ∧
          (∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = 0)) ∧
    (∀ (v : ℕ), 2 ≤ v →
        ∃ (B : Finset (Finset (Fin v))),
          B.card = v ∧ (∀ A ∈ B, A.card = v - 1) ∧
          (∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = v - 2)) := by
  sorry

end OMA.S_mo_269548
