import Mathlib

/-!
# How to tell when two abstract root data are isomorphic

Source: https://mathoverflow.net/questions/256508
-- Credit: @max-otc

Claim (the question): there exists an algorithm which, given two root data
`Ψ = (X, R, X^∨, R^∨)` and `Ψ₁ = (X₁, R₁, X₁^∨, R₁^∨)`, decides whether they are isomorphic,
i.e. whether there are isomorphisms `φ : X → X₁`, `ψ : X^∨ → X₁^∨` with `φ R = R₁`,
`ψ R^∨ = R₁^∨` and `⟨v, w⟩ = ⟨φ v, ψ w⟩₁` for all `v ∈ X`, `w ∈ X^∨`.

Conventions: a root datum of rank `n` is encoded as a triple `(n, roots, coroots)` where
`roots` and `coroots` are lists of integer vectors (lists of length `n`). Here
`X = X^∨ = ℤ^n` with the standard dot product as perfect pairing. This loses no generality,
since every root datum is isomorphic to one of this form by choosing dual bases.
`IsRootDatum` says that there is a bijection `α ↦ α^∨` from roots to coroots with
`⟨α, α^∨⟩ = 2` such that the reflections `s_α` preserve the roots and `s_{α^∨}` preserve the
coroots. "Algorithm" is formalised as a `Computable` function to `Bool` on the encodings
(correct on all pairs of encodings of root data).
-/

namespace OMA.S_mo_256508

/-- Encoding of a root datum: rank, list of roots, list of coroots. -/
abbrev Code := ℕ × List (List ℤ) × List (List ℤ)

/-- The set of vectors in `ℤ^n` described by a list of lists. -/
def vecs (n : ℕ) (L : List (List ℤ)) : Set (Fin n → ℤ) :=
  {v | ∃ l ∈ L, l.length = n ∧ ∀ i : Fin n, l[(i : ℕ)]? = some (v i)}

/-- The encoded data is a root datum on `ℤ^n × ℤ^n` with the dot product pairing. -/
def IsRootDatum (Ψ : Code) : Prop :=
  ∃ c : (Fin Ψ.1 → ℤ) → (Fin Ψ.1 → ℤ),
    Set.BijOn c (vecs Ψ.1 Ψ.2.1) (vecs Ψ.1 Ψ.2.2) ∧
    (∀ α ∈ vecs Ψ.1 Ψ.2.1, dotProduct α (c α) = 2) ∧
    (∀ α ∈ vecs Ψ.1 Ψ.2.1, ∀ β ∈ vecs Ψ.1 Ψ.2.1,
      β - (dotProduct β (c α)) • α ∈ vecs Ψ.1 Ψ.2.1) ∧
    (∀ α ∈ vecs Ψ.1 Ψ.2.1, ∀ β ∈ vecs Ψ.1 Ψ.2.1,
      c β - (dotProduct α (c β)) • c α ∈ vecs Ψ.1 Ψ.2.2)

/-- Isomorphism of root data as defined in the question. -/
def Iso (Ψ Ψ₁ : Code) : Prop :=
  Ψ.1 = Ψ₁.1 ∧
    ∃ φ ψ : (Fin Ψ.1 → ℤ) ≃ₗ[ℤ] (Fin Ψ.1 → ℤ),
      φ '' vecs Ψ.1 Ψ.2.1 = vecs Ψ.1 Ψ₁.2.1 ∧
      ψ '' vecs Ψ.1 Ψ.2.2 = vecs Ψ.1 Ψ₁.2.2 ∧
      ∀ v w : Fin Ψ.1 → ℤ, dotProduct v w = dotProduct (φ v) (ψ w)

theorem main :
    ∃ d : Code × Code → Bool, Computable d ∧
      ∀ Ψ Ψ₁ : Code, IsRootDatum Ψ → IsRootDatum Ψ₁ →
        (d (Ψ, Ψ₁) = true ↔ Iso Ψ Ψ₁) := by
  sorry

end OMA.S_mo_256508
