import Mathlib

/-!
# Kanade--Russell A9^(2) Symmetric Partition Identities (Section 3.1, Identities 1--3)

Source: Shashank Kanade and Matthew C. Russell,
Staircases to analytic sum-sides for many new integer partition identities of
Rogers--Ramanujan type, arXiv:1803.02515, Section 3.1 (Identities 1, 2, and 3).

These three partition identities were conjectured in arXiv:1803.02515 Section 3.1
and proved analytically by Bringmann, Jennings-Shaffer, and Mahlburg
(arXiv:1809.02046) and Rosengren (arXiv:1912.03689).
-/

namespace OMA.S_arxiv_1803_02515

/-- Common sum-side admissibility conditions on a partition multiset `s` from
Kanade--Russell (arXiv:1803.02515, Section 3.1):
1. No consecutive integers appear as parts.
2. Odd parts do not repeat.
3. Even parts appear at most twice.
4. Whenever an even part `a` appears twice, none of `a - 3`, `a - 2`, `a + 2`,
   or `a + 3` appear as parts (stated additively on positive parts so `ℕ`
   subtraction cannot truncate at `a = 2`). -/
def hasSymmetricConditions (s : Multiset ℕ) : Prop :=
  (∀ a ∈ s, a + 1 ∉ s) ∧
  (∀ a ∈ s, Odd a → s.count a ≤ 1) ∧
  (∀ a ∈ s, Even a → s.count a ≤ 2) ∧
  (∀ a ∈ s, Even a → 2 ≤ s.count a →
    ∀ b ∈ s, b + 2 ≠ a ∧ b + 3 ≠ a ∧ a + 2 ≠ b ∧ a + 3 ≠ b)

/-- Sum-side condition for Identity 1: common conditions plus `2 + 2` forbidden. -/
def sumCond1 {n : ℕ} (p : Nat.Partition n) : Prop :=
  hasSymmetricConditions p.parts ∧ p.parts.count 2 ≤ 1

/-- Sum-side condition for Identity 2: common conditions plus `1` forbidden. -/
def sumCond2 {n : ℕ} (p : Nat.Partition n) : Prop :=
  hasSymmetricConditions p.parts ∧ 1 ∉ p.parts

/-- Sum-side condition for Identity 3: common conditions plus `1, 2, 3` forbidden. -/
def sumCond3 {n : ℕ} (p : Nat.Partition n) : Prop :=
  hasSymmetricConditions p.parts ∧ 1 ∉ p.parts ∧ 2 ∉ p.parts ∧ 3 ∉ p.parts

/-- Product-side condition for Identity 1: parts congruent to `1, 4, 6, 8, 11 (mod 12)`. -/
def prodCond1 {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, a % 12 ∈ ({1, 4, 6, 8, 11} : Finset ℕ)

/-- Product-side condition for Identity 2: parts congruent to `2, 3, 4 (mod 6)`,
with parts congruent to `3 (mod 6)` distinct. Equivalently, generating function
`(q^6; q^12)_∞ / (q^2, q^3, q^4, q^8, q^9, q^10; q^12)_∞`. -/
def prodCond2 {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, (a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4) ∧ (a % 6 = 3 → p.parts.count a ≤ 1)

/-- Product-side condition for Identity 3: parts congruent to `4, 5, 6, 7, 8 (mod 12)`. -/
def prodCond3 {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, a % 12 ∈ ({4, 5, 6, 7, 8} : Finset ℕ)

/-- Number of partitions of `n` satisfying `P`. -/
noncomputable def countPartitions (n : ℕ) (P : Nat.Partition n → Prop) : ℕ := by
  classical exact Fintype.card {p : Nat.Partition n // P p}

/-- Kanade--Russell A9^(2) Section 3.1 Identities 1, 2, and 3:
for every `n : ℕ`, the sum-side and product-side partition counts agree for all three
identities. -/
theorem main :
    ∀ n : ℕ,
      countPartitions n sumCond1 = countPartitions n prodCond1 ∧
      countPartitions n sumCond2 = countPartitions n prodCond2 ∧
      countPartitions n sumCond3 = countPartitions n prodCond3 := by
  sorry

end OMA.S_arxiv_1803_02515
