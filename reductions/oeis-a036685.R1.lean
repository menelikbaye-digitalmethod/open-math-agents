import OMAStatements.S_oeis_a036685

-- Reduction oeis-a036685.R1 of A036685: List of single-heap P-positions in Grundy's game.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a036685: the heaps n ≤ 400, and the open rest

The target says the single-heap P-positions of Grundy's game (zeros of the Sprague-Grundy function) are exactly
the `42` listed numbers, the largest being `1222`. This splits it at `n = 400`.

* `H1` (finite, provable): for `n ≤ 400`, `g n = 0` iff `n` is listed. The Grundy values up to `400` are small, so the
  kernel can recompute each option set as a bitset and check the mex; by strong induction every `g` satisfying the
  recursion agrees with that table.
* `H2` (open): for `n > 400`, `g n = 0` iff `n` is listed (the listed zeros there are `566, ..., 1222`). Own
  computation confirms the list up to `1300`, but Grundy's game is not known to be eventually periodic, so no finite
  computation settles all `n`.

`main` combines them.
-/

namespace OMA.R_oeis_a036685_R1

/-- The heaps `n ≤ 400`. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ, OMA.S_oeis_a036685.IsGrundyFunction g → ∀ n : ℕ, n ≤ 400 →
    (g n = 0 ↔ n ∈ ({0, 1, 2, 4, 7, 10, 20, 23, 26, 50, 53, 270, 273, 276, 282, 285, 288,
      316, 334, 337, 340, 346, 359, 362, 365, 386, 389, 392, 566, 630, 633, 636, 639, 673, 676,
      682, 685, 923, 926, 929, 932, 1222} : Set ℕ))

/-- The heaps `n > 400`. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, OMA.S_oeis_a036685.IsGrundyFunction g → ∀ n : ℕ, 400 < n →
    (g n = 0 ↔ n ∈ ({0, 1, 2, 4, 7, 10, 20, 23, 26, 50, 53, 270, 273, 276, 282, 285, 288,
      316, 334, 337, 340, 346, 359, 362, 365, 386, 389, 392, 566, 630, 633, 636, 639, 673, 676,
      682, 685, 923, 926, 929, 932, 1222} : Set ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036685.main := by
  intro h1 h2 g hg
  ext n
  by_cases hn : n ≤ 400
  · exact h1 g hg n hn
  · exact h2 g hg n (by omega)

end OMA.R_oeis_a036685_R1
