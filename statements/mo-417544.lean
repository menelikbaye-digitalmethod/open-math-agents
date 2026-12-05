import Mathlib

/-!
# The Macaulay quartic as a set-theoretic complete intersection

Source: https://mathoverflow.net/questions/417544

This states the open assertion about the Macaulay curve cited in the question. Over an
algebraically closed field of characteristic zero, the projective curve parametrized by
`[s⁴ : s³t : st³ : t⁴]` cannot be cut out set-theoretically by two surfaces. A nonzero
vector represents a projective point, and the factor `c` allows any representative.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_417544

universe u

/-- Membership in the affine cone over the Macaulay quartic, away from its vertex. -/
def OnMacaulayQuartic {k : Type u} [Field k] (x : Fin 4 → k) : Prop :=
  ∃ s t c : k, (s ≠ 0 ∨ t ≠ 0) ∧ c ≠ 0 ∧
    x = c • ![s ^ 4, s ^ 3 * t, s * t ^ 3, t ^ 4]

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      ¬ ∃ (f g : MvPolynomial (Fin 4) k) (d e : ℕ),
        f ≠ 0 ∧ g ≠ 0 ∧ 0 < d ∧ 0 < e ∧ f.IsHomogeneous d ∧ g.IsHomogeneous e ∧
          ∀ x : Fin 4 → k, x ≠ 0 →
            ((MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0) ↔
              OnMacaulayQuartic x) := by
  sorry

end OMA.S_mo_417544
