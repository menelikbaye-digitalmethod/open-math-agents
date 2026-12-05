import Mathlib

/-! # Iterative renormalizations of a rotation
https://mathoverflow.net/questions/227180

Use the coordinate measured from the left at odd stages and from the right at even
stages. Thus `s` is always the smaller step. Ties at partition endpoints are
resolved by comparison in this oriented coordinate. -/
namespace OMA.S_mo_227180

noncomputable def a (s : ℝ) : ℕ := ⌊1 / s⌋₊ - 1
noncomputable def width (s : ℝ) : ℝ := 1 - a s * s
noncomputable def step (s : ℝ) : ℝ := 1 - s / width s
noncomputable def label (s u : ℝ) : ℕ :=
  if u < a s * s then ⌊u / s⌋₊ + 1 else if u < 1 - s then a s + 1 else 0
noncomputable def rep (s u : ℝ) : ℝ :=
  if u < a s * s then u - ⌊u / s⌋₊ * s + (1 - s) else u
noncomputable def orbit (t x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (t,x)
  | n+1 => let p := orbit t x n; (step p.1, (1 - rep p.1 p.2) / width p.1)
noncomputable def code (t x : ℝ) (n : ℕ) : ℕ :=
  label (orbit t x n).1 (orbit t x n).2

theorem main : ∀ t : ℝ, Irrational t → 0 < t → t < 1/2 →
  Set.InjOn (code t) (Set.Ioo 0 1) := by sorry
end OMA.S_mo_227180
