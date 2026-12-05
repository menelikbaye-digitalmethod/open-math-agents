import Mathlib

/-!
# Deterministic and mean hitting times for torus rotations

Source: https://mathoverflow.net/questions/396229 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

Angles are measured in turns. Hit encodes distance modulo the integers in each
coordinate. To retain the intended dense-orbit setting, independence includes
the constant 1. The finite irrationality exponent is the supremum of the
exponents with infinitely many rational approximations in Mathlib's
LiouvilleWith predicate. The mean first hitting time is written as the sum of
its survival probabilities, allowing an infinite expectation. Both the
original deterministic prediction and the revised averaged prediction are
recorded. A disproof of their disjunction addresses both.
-/

namespace OMA.S_mo_396229
open Set MeasureTheory
open scoped ENNReal BigOperators

def Hit {n : ℕ} (α θ : Fin n → ℝ) (δ : ℝ) (m : ℕ) : Prop :=
  ∀ i, ∃ z : ℤ, |(m:ℝ) * α i - θ i - z| ≤ δ

def Independent {n : ℕ} (α : Fin n → ℝ) : Prop :=
  ∀ k : Fin n → ℤ, ∀ z : ℤ, (∑ i, (k i:ℝ) * α i) = z → ∀ i, k i = 0

noncomputable def exponent (x : ℝ) := sSup {p : ℝ | LiouvilleWith p x}

def Deterministic : Prop :=
  ∀ n : ℕ, 0 < n → ∀ α θ : Fin n → ℝ, Independent α →
    (∀ i, Irrational (α i) ∧ BddAbove {p : ℝ | LiouvilleWith p (α i)}) →
    ∀ ε > 0, ∃ C > 0, ∃ d > 0, ∀ δ : ℝ, 0 < δ → δ < d →
    ∃ m : ℕ, Hit α θ δ m ∧
      (m:ℝ) ≤ C * (1/δ) ^ ((∏ i, (1 + exponent (α i))) - 1 + ε)

abbrev Angles (n : ℕ) := Fin n → unitInterval

def survival (n : ℕ) (δ : ℝ) (k : ℕ) : Set (Angles n × Angles n) :=
  {a | ∀ m : ℕ, m ≤ k → ¬Hit (fun i => a.1 i) (fun i => a.2 i) δ m}

noncomputable def expectation (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∑' k, volume (survival n δ k)

def Averaged : Prop :=
  ∀ n : ℕ, 0 < n → ∃ c > 0, ∃ C > 0, ∃ d > 0, ∀ δ : ℝ, 0 < δ → δ < d →
    ENNReal.ofReal (c / δ^n) ≤ expectation n δ ∧ expectation n δ ≤ ENNReal.ofReal (C / δ^n)

theorem main : Deterministic ∨ Averaged := by
  sorry

end OMA.S_mo_396229
