import Mathlib

namespace OMA.S_mo_457890

private def balanced {k : ℕ} (top : List (Fin k)) (bottom : List Bool) : Prop :=
  ∀ c : Fin k, (top.zip bottom).count (c, true) = (top.zip bottom).count (c, false)

/-- King, MathOverflow 457890 (https://mathoverflow.net/questions/457890/).
For each length and number of colors there is a fixed permutation of
`k+1` pieces. The cuts may depend on both necklaces. Empty pieces
allow fewer than `k` cuts, and `true` and `false` denote the two colors
of the bottom necklace. -/
theorem main :
    ∀ n k : ℕ, 0 < n → 0 < k →
      ∃ perm : Equiv.Perm (Fin (k + 1)),
        ∀ (top : List (Fin k)) (bottom : List Bool),
          top.length = n → bottom.length = n →
          (∀ c : Fin k, 0 < top.count c ∧ Even (top.count c)) →
          bottom.count true = bottom.count false →
          ∃ pieces : Fin (k + 1) → List (Fin k),
            (List.ofFn pieces).flatten = top ∧
            balanced ((List.ofFn (pieces ∘ perm)).flatten) bottom := by
  sorry

end OMA.S_mo_457890
