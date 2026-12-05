import Mathlib

/-!
# Intersecting intermediate subfields of k(x_1, ..., x_n) with k[x_1, ..., x_n]

Source: https://mathoverflow.net/questions/131910
Credit: @Andyi955

Let `k` be a field, `n` a natural number, and `F` a subfield with
`k ⊆ F ⊆ k(x₁, ..., xₙ)`. MathOverflow #131910 asks whether the intersection
`F ∩ k[x₁, ..., xₙ]` can always be written as `k(f₁, ..., fₘ) ∩ k[x₁, ..., xₙ]`
for finitely many polynomials `f₁, ..., fₘ ∈ k[x₁, ..., xₙ]` (motivated by
comparing Hilbert's original formulation of his 14th problem with the modern
formulation).

## Encoding

* The polynomial ring `k[x₁, ..., xₙ]` is `MvPolynomial (Fin n) k` and its field of
  rational functions `k(x₁, ..., xₙ)` is `FractionRing (MvPolynomial (Fin n) k)`.
* An intermediate field `k ⊆ F ⊆ k(x₁, ..., xₙ)` is a term
  `F : IntermediateField k (FractionRing (MvPolynomial (Fin n) k))`.
* Since `algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k))`
  embeds `k[x₁, ..., xₙ]` injectively into `k(x₁, ..., xₙ)`, the intersection
  `F ∩ k[x₁, ..., xₙ]` is represented as the subset
  `{p : MvPolynomial (Fin n) k | algebraMap _ _ p ∈ F}` of `MvPolynomial (Fin n) k`.
* Given `m : ℕ` and `f : Fin m → MvPolynomial (Fin n) k`, the subfield
  `k(f₁, ..., fₘ) ⊆ k(x₁, ..., xₙ)` is
  `IntermediateField.adjoin k (Set.range (fun i => algebraMap _ _ (f i)))`.
-/

namespace OMA.S_mo_131910

/-- **MathOverflow #131910**: For every field `k`, every `n : ℕ`, and every intermediate
field `k ⊆ F ⊆ k(x₁, ..., xₙ)`, there exist finitely many polynomials
`f₁, ..., fₘ ∈ k[x₁, ..., xₙ]` such that
`F ∩ k[x₁, ..., xₙ] = k(f₁, ..., fₘ) ∩ k[x₁, ..., xₙ]`. -/
theorem main :
    ∀ (k : Type) [Field k] (n : ℕ)
      (F : IntermediateField k (FractionRing (MvPolynomial (Fin n) k))),
      ∃ (m : ℕ) (f : Fin m → MvPolynomial (Fin n) k),
        {p : MvPolynomial (Fin n) k |
            algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) p ∈ F} =
          {p : MvPolynomial (Fin n) k |
            algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) p ∈
              IntermediateField.adjoin k
                (Set.range (fun i =>
                  algebraMap (MvPolynomial (Fin n) k)
                    (FractionRing (MvPolynomial (Fin n) k)) (f i)))} := by
  sorry

end OMA.S_mo_131910
