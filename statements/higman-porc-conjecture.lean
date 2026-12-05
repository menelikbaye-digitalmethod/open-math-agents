import Mathlib

/-!
# Higman's PORC conjecture on the number of groups of order pⁿ

Source: https://doi.org/10.1112/plms/s3-10.1.566
Credit: @tushargupta-hy
-/

namespace OMA.S_higman_porc_conjecture

/-- Two group structures on the same finite carrier are identified exactly
when there is a group isomorphism between them. -/
def groupIso (m : ℕ) : Setoid (Group (Fin m)) where
  r G H := Nonempty (@MulEquiv (Fin m) (Fin m) G.toMul H.toMul)
  iseqv := {
    refl := fun G => ⟨@MulEquiv.refl (Fin m) G.toMul⟩
    symm := fun {G H} ⟨e⟩ => ⟨@MulEquiv.symm _ _ G.toMul H.toMul e⟩
    trans := fun {G H K} ⟨e⟩ ⟨f⟩ =>
      ⟨@MulEquiv.trans _ _ _ G.toMul H.toMul K.toMul e f⟩
  }

/-- Number of isomorphism classes of groups of order m. -/
noncomputable def groupCount (m : ℕ) : ℕ := Nat.card (Quotient (groupIso m))

theorem main : ∀ n : ℕ,
    ∃ (N : ℕ) (hN : 0 < N) (f : Fin N → Polynomial ℚ),
      ∀ p : ℕ, p.Prime →
        (groupCount (p ^ n) : ℚ) = (f ⟨p % N, Nat.mod_lt p hN⟩).eval (p : ℚ) := by
  sorry

end OMA.S_higman_porc_conjecture
