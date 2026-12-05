import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1

-- Reduction Erdos425.erdos_425.parts.ii.R1.H2.R1 of step Erdos425.erdos_425.parts.ii.R1.H2
-- Credit: @shunendo181-boop

/-!
# Erdős 425 (ii), distinct `r`-fold products: `r = 1` proved, `r = 2` (Erdős 1938), `r ≥ 3`

`H2` of `Erdos425.erdos_425.parts.ii.R1` asks, for every `r ≥ 1`, for `K, N` with
`(|A| - π(n)) ^ (2r) ≤ K n ^ (r + 1)` whenever `n ≥ N` and `A ⊆ [1, n]` has distinct products of
`r` distinct elements, i.e. `|A| ≤ π(n) + O(n ^ ((r + 1) / (2r)))`.

* `r = 1` is proved here (`r_one`): `|A| ≤ n`, so `(|A| - π(n)) ^ 2 ≤ n ^ 2` (`K = 1`).
* `H1` (`r = 2`, exponent `3/4`): Erdős's theorem (1938) on multiplicative Sidon sets,
  `|A| ≤ π(n) + O(n ^ (3/4))`.
* `H2` (`r ≥ 3`, exponents `(r + 1) / (2r) ≤ 2/3`): open.
-/

namespace OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1

/-- `r = 2`: Erdős's bound `|A| ≤ π(n) + O(n ^ (3/4))` for distinct pairwise products. -/
def H1 : Prop :=
  ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct 2 A →
      (A.card - Nat.primeCounting n) ^ (2 * 2) ≤ K * n ^ (2 + 1)

/-- `r ≥ 3`. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
      (A.card - Nat.primeCounting n) ^ (2 * r) ≤ K * n ^ (r + 1)

/-- `r = 1`: the trivial bound `|A| ≤ n`. -/
theorem r_one : ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct 1 A →
      (A.card - Nat.primeCounting n) ^ (2 * 1) ≤ K * n ^ (1 + 1) := by
  refine ⟨1, 0, fun n _ A hA _ => ?_⟩
  have hc : A.card ≤ n := by
    have := Finset.card_le_card hA
    simpa using this
  have h : A.card - Nat.primeCounting n ≤ n := by omega
  calc (A.card - Nat.primeCounting n) ^ (2 * 1) = (A.card - Nat.primeCounting n) ^ 2 := by norm_num
    _ ≤ n ^ 2 := Nat.pow_le_pow_left h 2
    _ = 1 * n ^ (1 + 1) := by ring

/-- Main: `r = 1` is proved, `r = 2` is `H1`, `r ≥ 3` is `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R1.H2 := by
  intro h1 h2 r hr
  rcases (show r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | h3
  · exact r_one
  · exact h1
  · exact h2 r h3

end OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R1
