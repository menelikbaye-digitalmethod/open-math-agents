import Mathlib

/-! # What should I call a log scheme with free reduced monoids?
https://mathoverflow.net/questions/433204

In standard log-geometric terminology, a fine log structure whose geometric
characteristic monoids are free is called **locally free** (also: it has free
characteristic monoids).  The formal statement below records the intrinsic
pointwise meaning of that terminology.  `X` indexes geometric points and
`P x` is the sharp characteristic monoid at such a point; no smoothness or
uniform-rank assumption is imposed. -/
namespace OMA.S_mo_433204

def LocallyFree (X : Type*) (P : X → Type*) [∀ x, AddCommMonoid (P x)] : Prop :=
  ∀ x, ∃ n : ℕ, Nonempty (P x ≃+ (Fin n → ℕ))

theorem main : ∀ (X : Type*) (P : X → Type*) [∀ x, AddCommMonoid (P x)],
    LocallyFree X P ↔
    (∀ x, ∃ (k : ℕ) (b : Fin k → P x), ∀ a : P x,
      ∃! m : Fin k → ℕ, ∑ i, m i • b i = a) := by sorry

end OMA.S_mo_433204
