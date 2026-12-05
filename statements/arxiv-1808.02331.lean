import Mathlib

/-!
# Composites in finite group semirings

Mahatab, "Composites In Semirings of Boolean Groups",
https://arxiv.org/abs/1808.02331, Conjecture 1.

An element of `ℕ[G]` is represented by its coefficient function. The grade
is the augmentation, and factors of grade at least two are exactly the
nonzero nonunits. The limit is taken over integers with at most `k` prime
factors counted with multiplicity, as the least prime factor tends to infinity.
-/

namespace OMA.S_arxiv_1808_02331

open scoped BigOperators

def grade {G : Type} [Fintype G] (a : G → ℕ) : ℕ :=
  ∑ x, a x

def IsComposite {G : Type} [Group G] [Fintype G] (a : G → ℕ) : Prop :=
  ∃ b c : G → ℕ, 2 ≤ grade b ∧ 2 ≤ grade c ∧
    ∀ x, a x = ∑ y, b y * c (y⁻¹ * x)

noncomputable def compositeRatio (G : Type) [Group G] [Fintype G] (n : ℕ) : ℝ :=
  (Nat.card {a : G → ℕ // grade a = n ∧ IsComposite a} : ℝ) /
    (Nat.card {a : G → ℕ // grade a = n} : ℝ)

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (k : ℕ) (_ : 0 < k)
      (ε : ℝ), 0 < ε → ∃ B : ℕ, ∀ n : ℕ,
      2 ≤ n → n.primeFactorsList.length ≤ k → B ≤ n.minFac →
      compositeRatio G n < ε := by sorry

end OMA.S_arxiv_1808_02331
