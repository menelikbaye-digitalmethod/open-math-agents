import Mathlib
/-!
# Alternating colors for interval 3-uniform hypergraphs
If each edge consists of three consecutive vertices in a given linear
ordering, alternating two colors yields no monochromatic edge. Thus this
class has an explicit linear-time coloring once the ordering is supplied.
Source: https://mathoverflow.net/questions/215895
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_215895

theorem main : ∀ edges : Finset (Finset ℕ),
  (∀ e ∈ edges, ∃ i : ℕ, e = {i, i+1, i+2}) →
  ∃ color : ℕ → ℕ, (∀ i, color i = 0 ∨ color i = 1) ∧
    (∀ e ∈ edges, ∃ a ∈ e, ∃ b ∈ e, color a ≠ color b) := by sorry
end OMA.S_mo_215895