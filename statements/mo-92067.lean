import Mathlib
/-! # Numerical method for finding characteristics of a square wave
Source: https://mathoverflow.net/questions/92067 -/
namespace OMA.S_mo_92067
abbrev Shape := ℝ × ℝ × ℝ
def admissible (lo hi wl wh : ℝ) (x : Shape) : Prop := lo ≤ x.1 ∧ x.1 ≤ hi ∧ wl ≤ x.2.1 ∧ x.2.1 ≤ wh ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ x.1 ∧ -x.1 < x.2.2 ∧ x.2.2 ≤ 0
def high (x : Shape) (t : ℝ) : Prop := ∃ k : ℕ, x.2.2 + k * x.1 ≤ t ∧ t < x.2.2 + k * x.1 + x.2.1
structure Row (n N : ℕ) where
  cycle : Fin n → Fin N
  label : Fin n → Bool
  deriving Fintype
def feasible {n N : ℕ} (lo hi wl wh : ℝ) (t : Fin n → ℝ) (r : Row n N) (x : Shape) : Prop :=
  admissible lo hi wl wh x ∧ ∀ i,
    let start := x.2.2 + (r.cycle i).val * x.1
    start ≤ t i ∧ t i < start + x.1 ∧ (if r.label i then t i < start + x.2.1 else start + x.2.1 ≤ t i)
noncomputable def mean {n : ℕ} (y : Fin n → ℝ) (b : Fin n → Bool) (c : Bool) : ℝ :=
  let s := Finset.univ.filter (fun i => b i = c)
  (∑ i ∈ s, y i) / s.card
def loss {n : ℕ} (y : Fin n → ℝ) (b : Fin n → Bool) (a d : ℝ) : ℝ := ∑ i, (y i - (if b i then a else d))^2
noncomputable def waveLoss {n : ℕ} (t y : Fin n → ℝ) (x : Shape) (a d : ℝ) : ℝ := by
  classical
  exact loss y (fun i => decide (high x (t i))) a d
/-- Search the finite table of cycle indices and binary labels. `solve` is a feasibility solver for the mixed strict/weak affine inequalities. The sleep gap is period minus width. -/
theorem main : ∀ (n N : ℕ) (t y : Fin n → ℝ) (lo hi wl wh : ℝ), 0 < lo → (∀ i, 0 ≤ t i ∧ t i + hi < (N : ℝ) * lo) → (∃ x, admissible lo hi wl wh x) → ∀ (solve : Row n N → Option Shape), (∀ r x, solve r = some x → feasible lo hi wl wh t r x) → (∀ r, solve r = none → ¬ ∃ x, feasible lo hi wl wh t r x) → ∃ r x, solve r = some x ∧ (∀ i, high x (t i) ↔ r.label i = true) ∧ ∀ z, admissible lo hi wl wh z → ∀ a d, waveLoss t y x (mean y r.label true) (mean y r.label false) ≤ waveLoss t y z a d := by sorry
end OMA.S_mo_92067
