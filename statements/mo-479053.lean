import Mathlib

/-! # Confusion about the Lefschetz standard conjectures for abelian varieties in the integral setting

Source: https://mathoverflow.net/questions/479053

Coefficient formulation. `G` is the additive group of integral codimension-two
correspondences, with its action `act` on integral cohomology. A rational Chow
class can be written `c/N` with `c : G` and positive common denominator `N`.
That this correspondence acts as an inverse on rational cohomology implies the
cleared-denominator identity below on integral inputs. We show that *each*
such presentation must have denominator divisible by `p`. Thus the rational
correspondence assertion does not give an integral correspondence.
-/
namespace OMA.S_mo_479053

abbrev Lat (p n : ℕ) [Fact p.Prime] := Fin n → ℤ_[p]
abbrev V (p n : ℕ) [Fact p.Prime] := Fin n → ℚ_[p]
def incl {p n : ℕ} [Fact p.Prime] (x : Lat p n) : V p n := fun i => (x i : ℚ_[p])

theorem main : ∀ (p d n : ℕ) [Fact p.Prime], 2 ≤ d → 0 < n → p ∣ d-1 →
  ∀ (F : Lat p n →ₗ[ℤ_[p]] Lat p n) (L : V p n ≃ₗ[ℚ_[p]] V p n)
    (θ m : Lat p n), (∀ x, L (incl x) = incl (F x)) →
    (¬ ∃ t : Lat p n, θ = p • t) → F θ = (d-1) • m →
    (¬ Function.Surjective F) ∧
    ∀ (G : Type*) [AddCommGroup G] (act : G →+ (Lat p n →ₗ[ℤ_[p]] Lat p n))
      (c : G) (N : ℕ), 0 < N →
      (∀ y, (d-2).factorial • L (incl (act c y)) = N • incl y) → p ∣ N := by sorry

end OMA.S_mo_479053
