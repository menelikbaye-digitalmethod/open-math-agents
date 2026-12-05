import Mathlib

/-!
# Tighter bounds on the Expectation of a Supremum over all Markov Kernels

Source: https://mathoverflow.net/questions/507023
Credit: @i-kacba

The source specifies a uniform marginal for each target word. We take the proposed
bound to hold for every joint law with those marginals. The alphabet has at least
two letters, since a singleton alphabet gives score one at every horizon.

The source asks for an upper bound exponential in the horizon and discusses
decay toward a plateau. We allow any plateau strictly below one. The plateau,
prefactor and rate can depend on the alphabet size. For each fixed horizon the
bound holds eventually in the memory length, up to any positive error.
-/

open scoped BigOperators

namespace OMA.S_mo_507023

abbrev Word (q k : ℕ) := Fin k → Fin q

abbrev Targets (q m n : ℕ) := Word q m → Word q n

/-- A transition row for each length-`m` context. -/
structure Kernel (q m : ℕ) where
  prob : Word q m → Fin q → ℝ
  nonneg : ∀ x a, 0 ≤ prob x a
  row_sum : ∀ x, ∑ a, prob x a = 1

/-- Append a letter and keep the last `m` letters. -/
def shift {q m : ℕ} (x : Word q m) (a : Fin q) : Word q m := fun i ↦
  if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else a

/-- The context before emission `i` along the specified target word. -/
def context {q m n : ℕ} (x : Word q m) (y : Word q n) : ℕ → Word q m
  | 0 => x
  | i + 1 => if h : i < n then shift (context x y i) (y ⟨i, h⟩) else context x y i

/-- The probability that the next `n` emissions from `x` are exactly `y`. -/
noncomputable def pathProb {q m n : ℕ} (P : Kernel q m) (x : Word q m) (y : Word q n) : ℝ :=
  ∏ i : Fin n, P.prob (context x y i) (y i)

/-- The average success probability over uniform starting contexts. -/
noncomputable def kernelScore {q m n : ℕ} (P : Kernel q m) (Y : Targets q m n) : ℝ :=
  (∑ x, pathProb P x (Y x)) / (Fintype.card (Word q m) : ℝ)

/-- The kernel can be selected after the entire target assignment is known. -/
noncomputable def optimalScore {q m n : ℕ} (Y : Targets q m n) : ℝ :=
  ⨆ P : Kernel q m, kernelScore P Y

/-- A law on target assignments with a uniform marginal at every starting context. -/
structure TargetLaw (q m n : ℕ) where
  weight : Targets q m n → ℝ
  nonneg : ∀ Y, 0 ≤ weight Y
  total : ∑ Y, weight Y = 1
  uniform : ∀ x : Word q m, ∀ y : Word q n,
    (∑ Y, if Y x = y then weight Y else 0) = (Fintype.card (Word q n) : ℝ)⁻¹

noncomputable def expectedScore {q m n : ℕ} (law : TargetLaw q m n) : ℝ :=
  ∑ Y, law.weight Y * optimalScore Y

theorem main :
    ∀ q : ℕ, 2 ≤ q → ∃ b C ρ : ℝ, 0 ≤ b ∧ b < 1 ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ law : TargetLaw q m n,
        expectedScore law ≤ b + C * ρ ^ n + ε := by
  sorry

end OMA.S_mo_507023
