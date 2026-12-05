import Mathlib

/-! Source: https://mathoverflow.net/questions/351785 -/

namespace OMA.S_mo_351785

def sign {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

noncomputable def cayley (n r : ℕ) (T : (Fin r → Fin n) → ℝ) : ℝ :=
  (∑ σ : Fin r → Equiv.Perm (Fin n),
    (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)) / n.factorial

/-- Cayley's alternating tensor determinant transforms by the product of
permutation signs under independent relabeling of its index slots.
In odd order it vanishes whenever the slots have at least two labels. -/
theorem main :
    (∀ (n r : ℕ) (T : (Fin r → Fin n) → ℝ) (τ : Fin r → Equiv.Perm (Fin n)),
      cayley n r (fun x => T (fun j => τ j (x j))) =
        (∏ j, sign (τ j)) * cayley n r T) ∧
    (∀ (n r : ℕ) (T : (Fin r → Fin n) → ℝ), 2 ≤ n → Odd r →
      cayley n r T = 0) := by sorry

end OMA.S_mo_351785
