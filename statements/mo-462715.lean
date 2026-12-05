import Mathlib

/-!
# Splitting of $\mathbb{Z}/p\to E\to (\mathbb{Z}/p)^n$ in cohomological terms

Source: https://mathoverflow.net/questions/462715
Credit: @marcusbuffett
-/

namespace OMA.S_mo_462715

open scoped BigOperators

/-- For an abelian extension of exponent dividing the odd prime p, the
factor set of any section is a coboundary with values in the central kernel. -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime], Odd p →
    ∀ {E : Type*} [AddCommGroup E]
      (i : ZMod p →+ E) (π : E →+ (Fin n → ZMod p)),
      Function.Injective i → i.range = π.ker →
      (∀ x : E, p • x = 0) →
      ∀ (s : (Fin n → ZMod p) → E)
        (γ : (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p),
        (∀ x, π (s x) = x) →
        (∀ x y, i (γ x y) = s x + s y - s (x + y)) →
        ∃ b : (Fin n → ZMod p) → ZMod p, ∀ x y, γ x y = b x + b y - b (x + y) := by
  sorry

end OMA.S_mo_462715
