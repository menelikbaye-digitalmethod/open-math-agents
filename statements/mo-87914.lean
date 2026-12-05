import Mathlib

/-!
# The sign in the squared Hilbert-transform equation

The equation f=g²+(Hg)² forces f≥g² and gives two possible signs for Hg
when rewritten using a square root. This pointwise algebra applies to any
solution; it does not establish existence or compute a Hilbert transform.

Source: https://mathoverflow.net/questions/87914
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_87914

theorem main : ∀ f g h : ℝ, f = g^2+h^2 →
  0 ≤ f ∧ g^2 ≤ f ∧ (h = Real.sqrt (f-g^2) ∨ h = -Real.sqrt (f-g^2)) := by sorry

end OMA.S_mo_87914