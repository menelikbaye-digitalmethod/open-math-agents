import Mathlib

namespace OMA.S_mo_444454

/-!
MathOverflow 444454, "Simple proof that downward intersections of simply connected compact sets
are simply connected?" (https://mathoverflow.net/questions/444454).

Let `S₀ ⊇ S₁ ⊇ ⋯` be simply connected compact subsets of a space `X`. The asker asks for a simple
proof that `S = ⋂ₙ Sₙ` is simply connected, "for nice enough `X`", in particular for `X` the
plane. (His edit: "the statement is false as exhibited by the topologist's sine curve".)

`main` states the claim for `X = ℝ²` (as `ℝ × ℝ`), with each set carrying the subspace topology.
-/

theorem main :
    ∀ S : ℕ → Set (ℝ × ℝ), (∀ n, IsCompact (S n)) → (∀ n, SimplyConnectedSpace (S n)) →
      (∀ n, S (n + 1) ⊆ S n) → SimplyConnectedSpace (⋂ n, S n : Set (ℝ × ℝ)) := by
  sorry

end OMA.S_mo_444454
