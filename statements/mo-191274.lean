import Mathlib

/-! Source: https://mathoverflow.net/questions/191274 -/

namespace OMA.S_mo_191274

open Filter Finset
open scoped Topology

/-- Prime indices in the formalization start at zero. -/
noncomputable def p (i : ℕ) : ℝ := Nat.nth Nat.Prime i

def b : ℕ → ℕ
  | 0 => 9
  | 1 => 5
  | 2 | 3 => 3
  | 4 | 5 => 2
  | _ => 1

noncomputable def a (m : ℕ) : ℝ := ∏ i ∈ range m, p i ^ b i

noncomputable def product (m : ℕ) (increase : Option ℕ) : ℝ :=
  ∏ i ∈ range m, (p i ^ (b i + 1 + if increase = some i then 1 else 0) - 1)

/-- The positive factors' product to the power 1/m equals the product of their 1/m powers. -/
noncomputable def rhs (m : ℕ) (increase : Option ℕ) : ℝ :=
  let P := product m increase
  (1 + P ^ (1 / (m : ℝ))) ^ m / P

theorem main : ∀ (c : ℝ) (m : ℕ → ℕ), Tendsto m atTop atTop →
    Tendsto (fun n => Real.log (a (m n)) / p (m n - 1)) atTop (𝓝 1) →
    (∀ᶠ n in atTop, Real.log (a (m n)) < p (m n)) →
    ∀ᶠ n in atTop, ∀ q < m n - 1,
      c / Real.log (Real.log (a (m n))) < rhs (m n) none →
      c / Real.log (Real.log (a (m n)) + Real.log (p q)) < rhs (m n) (some q) ∧
      (p (m n) / (p (m n) - 1)) * c /
        Real.log (Real.log (a (m n)) + Real.log (p (m n))) < rhs (m n + 1) none := by sorry

end OMA.S_mo_191274
