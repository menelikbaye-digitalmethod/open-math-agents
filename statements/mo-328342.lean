import Mathlib

/-! # How to draw tropical curves?
https://mathoverflow.stackexchange.com/questions/328342 -/
namespace OMA.S_mo_328342

/-- A planar tropical monomial, with rational coefficient and integer exponents. -/
structure Term where
  u : ℤ
  v : ℤ
  c : ℚ

def value (m : Term) (p : ℝ × ℝ) : ℝ :=
  (m.u : ℝ) * p.1 + (m.v : ℝ) * p.2 + (m.c : ℝ)

def chart (a b d : ℚ) (t : ℝ) : ℝ × ℝ :=
  if a = 0 then (t, (d / b : ℚ))
  else ((d / a : ℚ) - (b / a : ℚ) * t, t)

def constraints {n : ℕ} (m : Fin n → Term) (i j : Fin n) : List (ℚ × ℚ) :=
  let a : ℚ := (m i).u - (m j).u
  let b : ℚ := (m i).v - (m j).v
  let d := (m j).c - (m i).c
  (List.finRange n).map fun k =>
    let u : ℚ := (m k).u - (m i).u
    let v : ℚ := (m k).v - (m i).v
    let w := (m i).c - (m k).c
    if a = 0 then (u, w - v * (d / b))
    else (v - u * (b / a), w - u * (d / a))

def lower (cs : List (ℚ × ℚ)) : List ℚ :=
  cs.filterMap fun (s,r) => if s < 0 then some (r/s) else none

def upper (cs : List (ℚ × ℚ)) : List ℚ :=
  cs.filterMap fun (s,r) => if 0 < s then some (r/s) else none

def feasible (cs : List (ℚ × ℚ)) : Bool :=
  cs.all fun (s,r) => decide (s ≠ 0 ∨ 0 ≤ r)

/-- Each pair yields a clipped equality line. -/
theorem main : ∀ {n : ℕ} (m : Fin n → Term),
    Function.Injective (fun i => ((m i).u, (m i).v)) →
    ∀ p : ℝ × ℝ,
      (∃ i j : Fin n, i ≠ j ∧ value (m i) p = value (m j) p ∧
        ∀ k : Fin n, value (m k) p ≤ value (m i) p) ↔
      ∃ i j : Fin n, i ≠ j ∧
        let cs := constraints m i j
        feasible cs = true ∧ ∃ t : ℝ,
          (∀ l ∈ lower cs, (l : ℝ) ≤ t) ∧ (∀ h ∈ upper cs, t ≤ (h : ℝ)) ∧
          p = chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t := by sorry
end OMA.S_mo_328342
