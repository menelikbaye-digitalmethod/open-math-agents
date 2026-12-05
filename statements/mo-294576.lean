import Mathlib

/-!
# MathOverflow 294576: Goldbach and the subpolynomial primality radius

https://mathoverflow.net/questions/294576 asks whether Goldbach plus the
NFPR conjecture is equivalent to the Hardy–Littlewood prime k-tuples
conjecture in its infinitude form.
-/

namespace OMA.S_mo_294576

def primalityRadius (n r : ℕ) : Prop :=
  r ≤ n ∧ Nat.Prime (n - r) ∧ Nat.Prime (n + r)

def goldbach : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ r : ℕ, primalityRadius n r

noncomputable def leastRadius (n : ℕ) : ℕ :=
  sInf {r : ℕ | primalityRadius n r}

def nfpr : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 2 ≤ n → (leastRadius n : ℝ) ≤ C * (n : ℝ) ^ ε

def admissible (offsets : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ a : ℕ, a < p ∧
    ∀ h ∈ offsets, (a + h) % p ≠ 0

def primeTuples : Prop :=
  ∀ offsets : Finset ℕ, admissible offsets →
    Set.Infinite {a : ℕ | ∀ h ∈ offsets, Nat.Prime (a + h)}

theorem main : (goldbach ∧ nfpr) ↔ primeTuples := by
  sorry

end OMA.S_mo_294576
