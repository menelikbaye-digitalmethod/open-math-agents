import OMAStatements.S_oeis_a124003
import Mathlib

/-!
# Reduction of OEIS A124003 (the Kelly–Ulam reconstruction conjecture)

If `G₁` and `G₂` are both `r`-regular and have the same deck, take any vertex `v` and an
isomorphism `φ : G₁ - v ≃ G₂ - σ v`. A vertex `u ≠ v` has degree `r - 1` in `G₁ - v` exactly when
it is adjacent to `v`, and the same holds in `G₂ - σ v`; `φ` preserves degrees, so it extends by
`v ↦ σ v` to an isomorphism `G₁ ≃ G₂` (Kelly's argument for regular graphs). `H1` is this case.

`H2` is the remaining case: hypomorphic pairs that are not both `r`-regular for a common `r`.
By Kelly's lemma the deck determines the degree sequence, so these are exactly the pairs with
`G₁` not regular; this is where the reconstruction conjecture lives, and it is open.
-/

namespace OMA.R_oeis_a124003_R1

/-- Regular hypomorphic graphs (of the same degree) are isomorphic. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G₁ G₂ : SimpleGraph (Fin n)) (r : ℕ),
    (∀ x, (G₁.neighborSet x).ncard = r) → (∀ x, (G₂.neighborSet x).ncard = r) →
    (∃ σ : Fin n ≃ Fin n, ∀ v : Fin n,
      Nonempty (G₁.induce {x : Fin n | x ≠ v} ≃g G₂.induce {x : Fin n | x ≠ σ v})) →
    Nonempty (G₁ ≃g G₂)

/-- The open case: hypomorphic pairs that are not both regular of a common degree. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G₁ G₂ : SimpleGraph (Fin n)),
    (¬ ∃ r : ℕ, (∀ x, (G₁.neighborSet x).ncard = r) ∧ (∀ x, (G₂.neighborSet x).ncard = r)) →
    (∃ σ : Fin n ≃ Fin n, ∀ v : Fin n,
      Nonempty (G₁.induce {x : Fin n | x ≠ v} ≃g G₂.induce {x : Fin n | x ≠ σ v})) →
    Nonempty (G₁ ≃g G₂)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a124003.main := by
  intro h1 h2 n hn G₁ G₂ hσ
  by_cases h : ∃ r : ℕ, (∀ x, (G₁.neighborSet x).ncard = r) ∧ (∀ x, (G₂.neighborSet x).ncard = r)
  · obtain ⟨r, hr1, hr2⟩ := h
    exact h1 n hn G₁ G₂ r hr1 hr2 hσ
  · exact h2 n hn G₁ G₂ h hσ

end OMA.R_oeis_a124003_R1
