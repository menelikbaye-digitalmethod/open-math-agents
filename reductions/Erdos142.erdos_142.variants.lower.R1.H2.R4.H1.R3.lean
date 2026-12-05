import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R4.H1
-- Credit: @JamesSlash

/-!
Finitary block form of the logarithmic-moment step.

The target says: a set `A` supported on the blocks `(4 * 4 ^ j, 5 * 4 ^ j]` whose
logarithmic moment (the sum of `(log_4 n) / n` over `A`) diverges contains a `k`-term
progression for every `k ≥ 4`.  This reduction separates the two kinds of work.

* `H1` is the combinatorial input, stated block by block, with no `Erdos142.r`, no filter
  and no real analysis: a set inside one block with no `k`-term progression has at most
  `C * 4 ^ j / (j + 1) ^ 3` elements, with `C` depending only on `k`.  It follows from any
  bound `r_k(N) = O(N / (log N) ^ 3)`, hence from the bounds of Leng, Sah and Sawhney
  (k ≥ 5) and of Green and Tao with its later improvements (k = 4).  The cubic saving is
  what the first logarithmic moment needs: block `j` then contributes `O(1 / (j + 1) ^ 2)`.
* `H2` is the analytic half, with no progression in it: a set on the blocks whose block
  counts obey that cubic bound has a summable logarithmic moment.

`main` only intersects `A` with each block.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3

/-- Cubic logarithmic saving for sets without `k`-term progressions inside one block. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, ∀ j : ℕ, ∀ B : Set ℕ, B ⊆ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B) →
    ((j : ℝ) + 1) ^ 3 * (B.ncard : ℝ) ≤ C * (4 : ℝ) ^ j

/-- Block counts with a cubic logarithmic saving give a summable logarithmic moment. -/
def H2 : Prop :=
  ∀ A : Set ℕ, (∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) →
    ∀ C : ℝ, (∀ j : ℕ, ((j : ℝ) + 1) ^ 3 *
        ((A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)).ncard : ℝ) ≤ C * (4 : ℝ) ^ j) →
    Summable (A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4.H1 := by
  intro h1 h2 A hsupp hdiv k hk
  by_contra hno
  obtain ⟨C, hC⟩ := h1 k hk
  refine hdiv (h2 A hsupp C fun j ↦ hC j _ Set.inter_subset_right ?_)
  rintro ⟨a, d, hd, h⟩
  exact hno ⟨a, d, hd, fun i hi ↦ (h i hi).1⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3
