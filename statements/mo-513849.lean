import Mathlib

/-!
# Ramsey numbers when each color has small chromatic number

Source: https://mathoverflow.net/questions/513849
Credit: @max-otc

Let F(j,k) be the greatest n such that the edges of the complete graph on n vertices can be
k-colored so that each color class is triangle-free and has a proper vertex j-coloring.
The question asks whether there exists j with F(j,k) / j^k tending to 0 as k tends to infinity.
Conventions: j is required to be at least 1 (for j = 0 the ratio is trivially 0). The edge coloring is a
symmetric function on pairs of distinct vertices. Since every edge has a color, 'each color class
is triangle-free' is the same as 'no monochromatic triangle'.
The statement is the existential one, as asked.
-/

namespace OMA.S_mo_513849

/-- There is a k-coloring of the edges of the complete graph on `n` vertices such that every
color class is triangle-free and admits a proper vertex coloring with `j` colors. -/
def Good (j k n : ℕ) : Prop :=
  ∃ c : Fin n → Fin n → Fin k,
    (∀ a b, c a b = c b a) ∧
    (∀ i : Fin k, ∀ a b d : Fin n, a ≠ b → b ≠ d → a ≠ d →
        ¬ (c a b = i ∧ c b d = i ∧ c a d = i)) ∧
    (∀ i : Fin k, ∃ f : Fin n → Fin j, ∀ a b, a ≠ b → c a b = i → f a ≠ f b)

/-- `F j k` is the greatest `n` for which `Good j k n` holds. -/
noncomputable def F (j k : ℕ) : ℕ := sSup {n | Good j k n}

theorem main : ∃ j : ℕ, 1 ≤ j ∧
    Filter.Tendsto (fun k : ℕ => (F j k : ℝ) / (j : ℝ) ^ k) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_513849
