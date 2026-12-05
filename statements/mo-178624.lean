import Mathlib
/-! # Definition of 'Koszul Ring' (in BGS)
Source: https://mathoverflow.net/questions/178624
The degree-zero projection gives the quotient action. The grading on its target
is concentrated in zero. Semisimplicity for this action agrees with that of the
regular module over the degree-zero ring.
-/
namespace OMA.S_mo_178624
theorem main : ∀ (A : Type*) [Ring A] (G : ℕ → AddSubgroup A) [GradedRing G],
    ∃ p : A →+* G 0, Function.Surjective p ∧
      (∀ x : G 0, p x = x) ∧ (∀ n > 0, ∀ x ∈ G n, p x = 0) ∧
      (∀ x : A, p x = 0 ↔ DirectSum.decompose G x 0 = 0) ∧
      Nonempty (A ⧸ RingHom.ker p ≃+* G 0) ∧
      (letI := Module.compHom (G 0) p;
       (∀ a : A, ∀ x : G 0, a • x = p a * x) ∧
       (∀ n m : ℕ, ∀ a ∈ G n, ∀ x : G 0,
         (m ≠ 0 → x = 0) → (n + m ≠ 0 → a • x = 0)) ∧
       (IsSemisimpleModule A (G 0) ↔ IsSemisimpleRing (G 0))) := by sorry
end OMA.S_mo_178624
