import FormalConjectures.GreensOpenProblems.«76»

/-!
# Green's Problem 76 (weak ε-net): an integer core

The target asks for a real `C` such that for every `k > 0` and every finite `A ⊂ ℝ²` there is a
set `A'` with `|A'| ≤ C |A| / k` meeting every axis-parallel box that contains `k` points of `A`.
`H2` is the integer core: a natural `C` with `k |A'| ≤ C |A|`. `H1` is the bridge: for `k > 0`
the integer inequality is the real one after dividing by `k`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green76_green_76_variants_weak_net_R1

open scoped Finset

/-- Bridge: `k |A'| ≤ C |A|` with a natural `C` gives `|A'| ≤ C |A| / k`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ k : ℕ, 0 < k → ∀ A : Finset (ℝ × ℝ),
      ∃ A' : Finset (ℝ × ℝ), k * #A' ≤ C * #A ∧ Green76.HitsRichRectangles k A A') →
    ∃ C : ℝ, ∀ k : ℕ, 0 < k → ∀ A : Finset (ℝ × ℝ),
      ∃ A', #A' ≤ C * #A / k ∧ Green76.HitsRichRectangles k A A'

/-- Integer core: a natural `C` with nets `A'` satisfying `k |A'| ≤ C |A|`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∀ A : Finset (ℝ × ℝ),
    ∃ A' : Finset (ℝ × ℝ), k * #A' ≤ C * #A ∧ Green76.HitsRichRectangles k A A'

theorem main : H1 → H2 → type_of% @Green76.green_76.variants.weak_net :=
  fun h1 h2 => h1 h2

end OMA.R_Green76_green_76_variants_weak_net_R1
