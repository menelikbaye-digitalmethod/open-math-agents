import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1.H2

/-!
# Asymptotic Sub-`X^(1/6)` Power-Law Sparsity for Exceptional Collatz Targets

Reduces `CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1.H2` (existence of a target-dependent
scale `L` with fewer than `2 ^ L` zero-lower-density odd non-multiples-of-3 `m ≤ 64 ^ L * b`) to
a single target-free asymptotic power-law sparsity bound `B(X) ^ r ≤ C * X` with `r > 6`:

* `H1`: for any counting function `f : ℕ → ℕ`, exponent `r > 6`, constant `C`, threshold `X₀`, and
  positive base `b`, an eventual bound `∀ X ≥ X₀, (f X) ^ r ≤ C * X` forces `f (64 ^ L * b) < 2 ^ L`
  for some scale `L : ℕ`.
* `H2`: existence of `r > 6`, `C`, `X₀` such that the count of zero-lower-dyadic-density odd
  non-multiples-of-3 `m ≤ X` satisfies `B(X) ^ r ≤ C * X` for all `X ≥ X₀`, eliminating `b`, `L`,
  and `64 ^ L * b`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1_H2_R1

/-- Asymptotic power-law threshold crossing: any counting function satisfying `(f X) ^ r ≤ C * X`
eventually for some `r > 6` beats `2 ^ L` at scale `X = 64 ^ L * b` for every `b > 0`. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (r C X₀ b : ℕ), 6 < r → 0 < b →
    (∀ X : ℕ, X₀ ≤ X → (f X) ^ r ≤ C * X) →
    ∃ L : ℕ, f (64 ^ L * b) < 2 ^ L

/-- Target-free asymptotic sub-`X^(1/6)` sparsity of odd non-multiples-of-3 lacking positive
lower dyadic Collatz predecessor density. -/
def H2 : Prop :=
  ∃ r C X₀ : ℕ, 6 < r ∧ ∀ X : ℕ, X₀ ≤ X →
    (Set.ncard {m : ℕ | m ≤ X ∧ m % 2 = 1 ∧ ¬ 3 ∣ m ∧
      ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
        2 ^ k ≤ d * Set.ncard {n : ℕ | n < 2 ^ k ∧
          ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = m}}) ^ r ≤ C * X

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1.H2 := by
  intro hcross hsparse b hb5
  obtain ⟨r, C, X₀, hr, hbound⟩ := hsparse
  let f : ℕ → ℕ := fun X =>
    Set.ncard {m : ℕ | m ≤ X ∧ m % 2 = 1 ∧ ¬ 3 ∣ m ∧
      ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
        2 ^ k ≤ d * Set.ncard {n : ℕ | n < 2 ^ k ∧
          ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = m}}
  obtain ⟨L, hL⟩ := hcross f r C X₀ b hr (by omega) hbound
  have hinner (m k : ℕ) [DecidablePred fun n => ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = m] :
      ((Finset.range (2 ^ k)).filter (fun n =>
        ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = m)).card =
      Set.ncard {n : ℕ | n < 2 ^ k ∧
        ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = m} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
  refine ⟨L, lt_of_eq_of_lt ?_ hL⟩
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Set.mem_ofPred_eq, hinner]

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1_H2_R1
