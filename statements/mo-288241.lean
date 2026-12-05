import Mathlib

/-! Automorphisms of the modular product of graphs (MathOverflow 288241). -/

namespace OMA.S_mo_288241

/-- The modular product `X ◇ Y`: vertex set `V × W`, with `(x, y) ~ (x', y')` iff
(`xx' ∈ E(X)` and `yy' ∈ E(Y)`) or (`xx' ∈ E(X̄)` and `yy' ∈ E(Ȳ)`). -/
def modularProduct {V W : Type*} (X : SimpleGraph V) (Y : SimpleGraph W) : SimpleGraph (V × W) :=
  SimpleGraph.fromRel fun p q =>
    (X.Adj p.1 q.1 ∧ Y.Adj p.2 q.2) ∨ (Xᶜ.Adj p.1 q.1 ∧ Yᶜ.Adj p.2 q.2)

/-- The asker's proposed sufficient condition: if `X`, `Y`, `X̄`, `Ȳ` are all connected and
`X ≇ Y`, `X ≇ Ȳ`, then every automorphism of `X ◇ Y` comes from the "Simple Construction"
`(x, y) ↦ (σ₁ x, σ₂ y)` with `σ₁ ∈ Aut X`, `σ₂ ∈ Aut Y`.
See https://mathoverflow.net/questions/288241. -/
theorem main :
    ∀ (n m : ℕ) (X : SimpleGraph (Fin n)) (Y : SimpleGraph (Fin m)),
      X.Connected → Y.Connected → Xᶜ.Connected → Yᶜ.Connected →
      IsEmpty (X ≃g Y) → IsEmpty (X ≃g Yᶜ) →
      ∀ φ : modularProduct X Y ≃g modularProduct X Y,
        ∃ σ₁ : X ≃g X, ∃ σ₂ : Y ≃g Y, ∀ x y, φ (x, y) = (σ₁ x, σ₂ y) := by
  sorry

end OMA.S_mo_288241
