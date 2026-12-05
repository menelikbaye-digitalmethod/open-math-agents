import Mathlib

/-!
# The generating series for the one-row growth path

If λₙ is the single row of n boxes, there is exactly one standard Young
tableau of shape λₙ: the entries increase from left to right. Accordingly,
the series in the question is 1/(1−q) for |q|<1. A one-row tableau is
represented by a strictly increasing map Fin n → Fin n; such a map is
necessarily the identity, so this representation also enforces the use of
all n labels exactly once.

Source: https://mathoverflow.net/questions/176222
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_176222

noncomputable def rowCount (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Fin n → Fin n // StrictMono f}

theorem main : (∀ n, rowCount n = 1) ∧ ∀ q : ℂ, ‖q‖ < 1 →
    (∑' n : ℕ, (rowCount n : ℂ)*q^n) = 1/(1-q) := by sorry

end OMA.S_mo_176222