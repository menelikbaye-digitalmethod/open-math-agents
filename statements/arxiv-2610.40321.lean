import Mathlib

namespace OMA.S_arxiv_2610_40321

/-- A non-standard `n`-sided die: `n` fair faces, each showing a value in `{1, …, n}` (values may
repeat). Face `i` shows `D i`. -/
def IsDie (n : ℕ) (D : Fin n → ℕ) : Prop :=
  ∀ i, 1 ≤ D i ∧ D i ≤ n

/-- The number of the `n²` equally likely outcomes of an independent toss of `D` and `E` in which
`D` shows a strictly larger value, so `P(D beats E) = wins D E / n²`. -/
def wins {n : ℕ} (D E : Fin n → ℕ) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => E p.2 < D p.1)).card

/-- Theorem 2 of Easlick, *Cycles and symmetries of non-transitive dice with minimal and uniform
winning advantages* (arXiv:2610.40321): for every `n ≥ 9` there are three non-standard `n`-sided
dice `A → B → C → A` forming a non-transitive cycle with uniform and minimal winning advantage
and no pairwise ties. Each winning count equals `⌊n²/2⌋ + 1`, the least integer `r` with
`r / n² > 1/2`, so each `P(beats)` is the smallest probability above `1/2` attainable for `n`.
No ties means that no face value of one die of a pair equals a face value of the other. -/
theorem main :
    ∀ n : ℕ, 9 ≤ n → ∃ A B C : Fin n → ℕ,
      IsDie n A ∧ IsDie n B ∧ IsDie n C ∧
      wins A B = n ^ 2 / 2 + 1 ∧ wins B C = n ^ 2 / 2 + 1 ∧ wins C A = n ^ 2 / 2 + 1 ∧
      ∀ i j, A i ≠ B j ∧ B i ≠ C j ∧ C i ≠ A j := by
  sorry

end OMA.S_arxiv_2610_40321
