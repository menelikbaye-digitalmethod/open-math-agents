import FormalConjectures.GreensOpenProblems.«47»

/-!
# Green Problem 47 (finitely many exceptions): an integer core for the counting bound

The first alternative of the target is the real bound `|A ∩ [0, X]| ≪ √X / (log X)^{100}`. `H2`
replaces it by the integer core with the binary integer logarithm `L(X) = ⌊log₂ X⌋`: naturals
`C, N₀` with `|A ∩ [0, X]|² · L(X)^{200} ≤ C X` for all `X ≥ N₀` (the second alternative is
unchanged). `H1` is the bridge: `log X ≤ L(X) + 1 ≤ 2 L(X)` for `X ≥ 2`, so taking square roots
gives `|A ∩ [0, X]| ≤ √C · 2^{100} · √X / (log X)^{100}` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R2

open Filter

/-- Bridge: the integer counting bound gives the real `≪` bound; the other alternative is kept. -/
def H1 : Prop :=
  (∀ A : Set ℕ,
      (∀ᶠ p in atTop, Nat.Prime p → Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
      (∃ C N₀ : ℕ, ∀ X ≥ N₀, (A ∩ Set.Iic X).ncard ^ 2 * (Nat.log 2 X) ^ 200 ≤ C * X)
      ∨ (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)) →
    ∀ A : Set ℕ,
      (∀ᶠ p in atTop, Nat.Prime p → Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
      ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪ (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
      ∨ (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)

/-- Integer core: `|A ∩ [0, X]|² ⌊log₂ X⌋^{200} ≪ X`, or `A` is almost a quadratic progression. -/
def H2 : Prop :=
  ∀ A : Set ℕ,
    (∀ᶠ p in atTop, Nat.Prime p → Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∃ C N₀ : ℕ, ∀ X ≥ N₀, (A ∩ Set.Iic X).ncard ^ 2 * (Nat.log 2 X) ^ 200 ≤ C * X)
    ∨ (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)

theorem main : H1 → H2 → type_of% @Green47.green_47.variants.finite_exceptions :=
  fun h1 h2 => h1 h2

end OMA.R_Green47_green_47_variants_finite_exceptions_R2
