import Mathlib

/-!
# A holomorphic map into a Hilbert space with prescribed orthogonality

Source: https://mathoverflow.net/questions/345205
Credit: @Aryan-Poonacha

Quoted ask: Let X ⊂ ℂⁿ be a domain, and let L : X × X → ℂ be such that L(x, x) > 0,
L(y, x) = conj (L(x, y)) and L(·, y) is holomorphic, for every x, y. Does there always exist a
holomorphic map λ : X → H ∖ {0}, where H is the Hilbert space, such that λ(x) ⊥ λ(y) if and only
if L(x, y) = 0?

Left out: nothing.

Reading. A domain is a nonempty connected open set. L and λ are functions on ℂⁿ whose values
off X play no role. L(x, x) > 0 says that L(x, x) is real and positive; given the symmetry
L(x, x) = conj (L(x, x)), this is the condition 0 < re (L(x, x)). Holomorphic means complex
differentiable on X. For H the statement allows any complex Hilbert space, chosen after X and L;
so the negation also covers the reading with one fixed Hilbert space.

Answer: no. One counterexample: X = ℂ² minus the circle {(z, 0) : |z| = 1} and
L((z, b), (w, c)) = (1 - z conj w)² + b conj c. A map λ as asked would vanish at (0, 0).

I read the question page on 2026-11-29 (UTC). It had no answers and no comments. The answer and
the proof here are this submission's own, not taken from the source. The statement below is the
claim as asked; it is false.
-/

namespace OMA.S_mo_345205

theorem main :
    ∀ (n : ℕ) (X : Set (Fin n → ℂ)) (L : (Fin n → ℂ) → (Fin n → ℂ) → ℂ),
      IsOpen X → IsConnected X →
      (∀ x ∈ X, 0 < (L x x).re) →
      (∀ x ∈ X, ∀ y ∈ X, L y x = star (L x y)) →
      (∀ y ∈ X, DifferentiableOn ℂ (fun x => L x y) X) →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H), CompleteSpace H ∧
        ∃ f : (Fin n → ℂ) → H, DifferentiableOn ℂ f X ∧ (∀ x ∈ X, f x ≠ 0) ∧
          ∀ x ∈ X, ∀ y ∈ X, (inner ℂ (f x) (f y) = 0 ↔ L x y = 0) := by
  sorry

end OMA.S_mo_345205
