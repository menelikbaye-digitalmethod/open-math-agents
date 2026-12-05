import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1

-- Credit: @Oceanswave

/-!
# Wilf's Conjecture (`c > 3m`): Multiplicity Bound, Maximal Embedding Dimension, and `m ≤ 3`

`WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2` asks for
`S.conductor ≤ S.embeddingDim * sporadicCount S` for every numerical semigroup `S` with
`3 * m < S.conductor`, where `m = sInf {x : ℕ | 0 < x ∧ x ∈ S}` is the multiplicity.

This reduction discharges all maximal-embedding-dimension semigroups (`m ≤ S.embeddingDim`)
and all multiplicities `m ≤ 3` unconditionally:
1. Counting multiples `0, m, 2*m, ... < c` proves the unconditional multiplicity bound
   `S.conductor ≤ m * sporadicCount S`, immediately closing every case with `m ≤ S.embeddingDim`.
2. Under `3 * m < c`, we prove `2 ≤ m` and `2 ≤ S.embeddingDim`, which immediately closes `m ≤ 2`.
3. For `m = 3` and `S.embeddingDim < 3` (hence `S.embeddingDim = 2`, so `S = ⟨3, y⟩` with
   `¬ 3 ∣ y`), Sylvester's conductor formula `c = 2 * y - 2` and an explicit residue-class
   count of sporadic elements prove exact equality `c ≤ 2 * sporadicCount S = e * n`.

* `H1`: Unconditional proof of `c ≤ m * n`, `2 ≤ m`, `2 ≤ e`, and Wilf's inequality when
  `m = 3 ∧ e < 3`.
* `H2`: Open core restricted to `4 ≤ m`, `2 ≤ S.embeddingDim < m`, and `3 * m < S.conductor`.
-/

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1

open AddSubmonoid WilfNumericalSemigroupConjecture

/-- Unconditional structural bounds under `3 * m < c`: multiplicity Wilf bound `c ≤ m * n`,
`2 ≤ m`, `2 ≤ e`, and full discharge of `m = 3, e < 3` via Sylvester's conductor formula. -/
def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    3 * m < S.conductor →
    S.conductor ≤ m * sporadicCount S ∧
    2 ≤ m ∧
    2 ≤ S.embeddingDim ∧
    (m = 3 → S.embeddingDim < 3 → S.conductor ≤ S.embeddingDim * sporadicCount S)

/-- Open core of Wilf's conjecture for `c > 3m`: multiplicity `m ≥ 4` and strictly non-maximal
embedding dimension `2 ≤ e < m`. -/
def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    3 * m < S.conductor →
    4 ≤ m →
    2 ≤ S.embeddingDim →
    S.embeddingDim < m →
    S.conductor ≤ S.embeddingDim * sporadicCount S

theorem main : H1 → H2 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1.H2 := by
  intro h1 h2 S hS h3m
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
  obtain ⟨hcmn, hm2, he2, hm3⟩ := h1 S hS h3m
  by_cases hme : m ≤ S.embeddingDim
  · exact hcmn.trans (Nat.mul_le_mul_right (sporadicCount S) hme)
  · have hem : S.embeddingDim < m := by omega
    by_cases hm3eq : m = 3
    · exact hm3 hm3eq (by omega)
    · exact h2 S hS h3m (by omega) he2 hem

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1
