import Mathlib

/-! # The conductor of twists of GL(d) L-function
Source: https://mathoverflow.net/questions/479756

The quoted nonvanishing condition only detects prime support and does not
uniquely determine an integer: in the everywhere finite-unramified case the
same condition is satisfied by `q^d` and by `2*q^d`. -/
namespace OMA.S_mo_479756

def passes {d : ℕ} (b : ℕ → Fin d → ℂ) (N : ℕ) : Prop :=
  0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ i, b p i ≠ 0

theorem main :
    ∀ d q : ℕ, 0 < d → 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ a : ℕ → Fin d → ℂ,
        (∀ p : ℕ, p.Prime → ∀ i, a p i ≠ 0) →
        let b := fun p i => a p i * χ (p : ZMod q)
        (∀ N, passes b N ↔
            0 < N ∧ ∀ p : ℕ, p.Prime → p ∣ q → p ∣ N) ∧
          passes b (q^d) ∧ passes b (2*q^d) ∧ q^d ≠ 2*q^d := by
  sorry

end OMA.S_mo_479756
