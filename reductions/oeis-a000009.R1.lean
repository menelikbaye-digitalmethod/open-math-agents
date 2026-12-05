import OMAStatements.S_oeis_a000009

-- Reduction oeis-a000009.R1 of A000009 (Sun's two conjectures on strict partition counts).
-- Credit: @ammartc
-- H1 is the growth engine (strictPartitionCount accelerates; in particular it is strictly
-- increasing for n >= 9). H2 and H3 are the two conjectures, split so they can be attacked
-- independently. Proving all three closes the problem.

namespace OMA.R_oeis_a000009_R1

/-- Growth of the strict partition count: `6k+9 ≤ n` forces `q n + k ≤ q (n+1)`. -/
def H1 : Prop :=
    ∀ k n : ℕ, 6 * k + 9 ≤ n →
      OMA.S_oeis_a000009.strictPartitionCount n + k ≤
        OMA.S_oeis_a000009.strictPartitionCount (n + 1)

/-- Sun's first conjecture: every positive `n` is a sum of strict partition counts,
no one dividing another. -/
def H2 : Prop :=
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, ∃ terms : Fin k → ℕ,
      (∀ i, ∃ m : ℕ, 0 < m ∧ terms i = OMA.S_oeis_a000009.strictPartitionCount m) ∧
      (∑ i, terms i) = n ∧
      (∀ i j, i ≠ j → ¬ terms i ∣ terms j)

/-- Sun's second conjecture: for `n > 7`, `q n` divides none of `p n`, `p n - 1`, `p n + 1`. -/
def H3 : Prop :=
    ∀ n : ℕ, 7 < n →
      (¬ OMA.S_oeis_a000009.strictPartitionCount n ∣ OMA.S_oeis_a000009.partitionCount n) ∧
      (¬ OMA.S_oeis_a000009.strictPartitionCount n ∣ OMA.S_oeis_a000009.partitionCount n - 1) ∧
      (¬ OMA.S_oeis_a000009.strictPartitionCount n ∣ OMA.S_oeis_a000009.partitionCount n + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000009.main :=
  fun _h1 h2 h3 => ⟨h2, h3⟩

end OMA.R_oeis_a000009_R1
