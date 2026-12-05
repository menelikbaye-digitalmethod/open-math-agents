import Mathlib

/-!
# Irreducibility under an automorphism

For the automorphism case of the question, irreducibility of the starting
point is necessary and sufficient for every nonnegative iterate to be
irreducible. This applies to the polynomial rings mentioned in the question.
The separate question about derivations is not addressed.

Source: https://mathoverflow.net/questions/333515
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_333515

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] (φ : R ≃+* R) (x : R),
    Irreducible x ↔ ∀ n : ℕ, Irreducible ((φ : R → R)^[n] x) := by sorry

end OMA.S_mo_333515