import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Ideal classes of binary quadratic forms after a transformation

Source: https://mathoverflow.net/questions/283201
Credit: @yhay81

Let `p` be a prime not dividing the discriminant, and let `g(x,y) = p x² + m x y + n y²` (a
form in the `SL₂(ℤ)`-class of the question's `f`, so `Δ(f) = Δ(g) = m² - 4pn`). Let `L` be the
lattice `{(x,y) ∈ ℤ² : m x + n y ≡ 0 (mod p)}`, let `(u₁,v₁), (u₂,v₂)` be a basis of `L`, and
write `g(u₁x + u₂y, v₁x + v₂y) = p (s₂x² + s₁xy + s₀y²)`. The question body states, without
proof, that `s₁² - 4 s₂ s₀ = Δ(f)`. That claim is formalized here, with `Δ(f)` written as
`m² - 4pn`. The basis hypothesis is used only in the form "the integer combinations of
`(u₁,v₁)` and `(u₂,v₂)` are exactly the points of `L`".

Not stated here: the question itself, which ideal class the form `s₂x² + s₁xy + s₀y²`
represents, and the well-known facts used to set up `g`.
-/

namespace OMA.S_mo_283201

/-- With `p ∤ m² - 4pn` prime, `(u₁,v₁), (u₂,v₂)` generating the lattice
`m x + n y ≡ 0 (mod p)`, and `g(u₁x + u₂y, v₁x + v₂y) = p (s₂x² + s₁xy + s₀y²)` where
`g(x,y) = p x² + m x y + n y²`, the form `s₂x² + s₁xy + s₀y²` has discriminant `m² - 4pn`. -/
theorem main :
    ∀ (p : ℕ) (m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ : ℤ), p.Prime → ¬ (p : ℤ) ∣ m ^ 2 - 4 * p * n →
      (∀ x y : ℤ, (p : ℤ) ∣ m * x + n * y ↔ ∃ a b : ℤ, x = a * u₁ + b * u₂ ∧ y = a * v₁ + b * v₂) →
      (∀ x y : ℤ, p * (u₁ * x + u₂ * y) ^ 2 + m * (u₁ * x + u₂ * y) * (v₁ * x + v₂ * y) +
          n * (v₁ * x + v₂ * y) ^ 2 = p * (s₂ * x ^ 2 + s₁ * x * y + s₀ * y ^ 2)) →
      s₁ ^ 2 - 4 * s₂ * s₀ = m ^ 2 - 4 * p * n := by
  sorry

end OMA.S_mo_283201
