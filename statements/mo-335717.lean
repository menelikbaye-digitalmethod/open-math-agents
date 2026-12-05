import Mathlib

/-! # Visualizing a normalized hyper-elliptic curve as a honey-flow on a multi-doughnut
Source: https://mathoverflow.net/questions/335717
-/
namespace OMA.S_mo_335717

def Curve (f : ℂ → ℂ) := {p : ℂ × ℂ // p.2 ^ 2 = f p.1}

noncomputable def visual {f : ℂ → ℂ} (p : Curve f) : ℂ × ℝ := (p.1.1, ‖p.1.2‖)

/-- The proposed image in ℂ × ℝ is a graph. Every nonzero value has two distinct
lifts with the same image, whereas over a zero there is only one lift. -/
theorem main : ∀ f : ℂ → ℂ,
    Set.range (@visual f) = {q | q.2 = Real.sqrt ‖f q.1‖} ∧
    (∀ x, f x ≠ 0 → ∃ p q : Curve f, p.1.1 = x ∧ q.1.1 = x ∧ p ≠ q ∧ visual p = visual q ∧
      ∀ r : Curve f, r.1.1 = x → r = p ∨ r = q) ∧
    (∀ x, f x = 0 → ∃! p : Curve f, p.1.1 = x) := by sorry

end OMA.S_mo_335717
