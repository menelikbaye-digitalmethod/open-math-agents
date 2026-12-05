import Mathlib

/-!
# A limit shape for diagrams maximizing the number of semistandard tableaux

Source: Richard Stanley, https://mathoverflow.net/questions/198984
Credit: @romechenko

The hook-content formula in the question indicates that the bound (p)
on the tableaux is a bound on the entries. We use zero-based entries, so
the allowed entries are (0,ldots,p-1). We interpret the limiting curve
as the common limit in area of the rescaled row profiles of maximizing
diagrams at any sequence of sizes with limiting area density (alpha).
-/

namespace OMA.S_mo_198984

open Filter Set
open scoped Topology

def fitsSquare (p : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ c ∈ μ, c.1 < p ∧ c.2 < p

noncomputable def tableauCount (p : ℕ) (μ : YoungDiagram) : ℕ :=
  Nat.card {T : SemistandardYoungTableau μ // ∀ c : ℕ × ℕ, c ∈ μ → T c.1 c.2 < p}

def maximizes (p : ℕ) (μ : YoungDiagram) : Prop :=
  fitsSquare p μ ∧ ∀ ν : YoungDiagram, fitsSquare p ν →
    ν.cells.card = μ.cells.card → tableauCount p ν ≤ tableauCount p μ

noncomputable def rowProfile (p : ℕ) (μ : YoungDiagram) (x : ℝ) : ℝ :=
  (μ.rowLen ⌊(p : ℝ) * x⌋₊ : ℝ) / (p : ℝ)

theorem main :
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ f : ℝ → ℝ,
        AntitoneOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
        ∀ μ : ℕ → YoungDiagram,
          (∀ p : ℕ, 0 < p → maximizes p (μ p)) →
          Tendsto (fun p : ℕ => ((μ p).cells.card : ℝ) / (p : ℝ) ^ 2) atTop (𝓝 α) →
          Tendsto (fun p : ℕ => ∫ x in (0 : ℝ)..1, |rowProfile p (μ p) x - f x|)
            atTop (𝓝 0) := by
  sorry

end OMA.S_mo_198984
