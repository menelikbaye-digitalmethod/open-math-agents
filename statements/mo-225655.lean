import Mathlib

/-!
# Infinite distributivity for positive real numbers

Source: https://mathoverflow.net/questions/225655 (TheDistributer).

The question asks for an infinite product of row sums to equal the sum over
all choices of the corresponding products, either for countably many choices
per row or at least for every finite choice set. HasSum and HasProd express
ordinary unconditional limits; a product may have limit zero. Existence of
every limit on both sides is included in the proposed identity.
-/
namespace OMA.S_mo_225655

def distributes (K : Type) : Prop :=
  ∀ (a : ℕ → K → ℝ) (r : ℕ → ℝ) (w : (ℕ → K) → ℝ) (v z : ℝ),
    (∀ i k, 0 < a i k) → (∀ i, HasSum (a i) (r i)) →
    (∀ c, HasProd (fun i => a i (c i)) (w c)) →
    HasProd r v → HasSum w z → v = z

theorem main : distributes ℕ ∨ (∀ m : ℕ, distributes (Fin m)) := by
  sorry

end OMA.S_mo_225655
