import Mathlib

/-! # When does a Cartier divisor a pull-back of a Cartier divisor?

Source: https://mathoverflow.net/questions/291758

Divisor-theoretic formulation for a proper birational morphism of normal
varieties. `X₁` and `Y₁` index the prime divisors, so the Weil divisors are
finite integral combinations of these. `CX` and `CY` are their Cartier
subgroups. Pullback is only defined on the Cartier subgroup; `push` is
Weil pushforward. The identity `hleft` expresses the birational push-pull
formula on Cartier divisors.
-/
namespace OMA.S_mo_291758

theorem main :
    ∀ (X₁ Y₁ : Type) (CX : AddSubgroup (X₁ →₀ ℤ))
      (CY : AddSubgroup (Y₁ →₀ ℤ))
      (pull : CX →+ CY) (push : (Y₁ →₀ ℤ) →+ (X₁ →₀ ℤ)),
    (∀ E : CX, push (pull E : Y₁ →₀ ℤ) = (E : X₁ →₀ ℤ)) →
    ∀ (m : ℕ), 0 < m → ∀ (L : CY) (D : CX), m • L = pull D →
      ((∃ E : CX, pull E = L) ↔ push (L : Y₁ →₀ ℤ) ∈ CX) := by sorry

end OMA.S_mo_291758
