import Mathlib.Data.Nat.Basic
import Mathlib.Logic.ExistsUnique

/-!
# OEIS A342158: the decimal remainder sequence

Source: https://oeis.org/A342158
Index zero here is the first term (OEIS index one). A one-digit next
term uses the first digit of the subsequent term as the remainder.
-/
namespace OMA.S_oeis_a342158

/-- Decimal prefix with arbitrarily many trailing digits. -/
def Prefix (q r x : ℕ) : Prop :=
  0 < q ∧ q < 10 ∧ r < 10 ∧
    ∃ e m : ℕ, m < 10 ^ e ∧ x = (10 * q + r) * 10 ^ e + m

/-- The two ways a candidate may follow the previous term. A one-digit
candidate creates a requirement on the first digit of the following term. -/
def Admissible (previous x : ℕ) : Prop :=
  (0 < x ∧ x < 10 ∧ 0 < previous % x) ∨
    ∃ d r, Prefix d r x ∧ previous % d = r

def Allowed (x : ℕ) : Prop :=
  (0 < x ∧ x < 10) ∨ ∃ d r, Prefix d r x ∧ r < d

/-- The first decimal digit, including for a one-digit number. -/
def Leading (d x : ℕ) : Prop :=
  0 < d ∧ d < 10 ∧
    ∃ e : ℕ, d * 10 ^ e ≤ x ∧ x < (d + 1) * 10 ^ e

def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ n,
    (a (n + 1) < 10 ∧ Leading (a n % a (n + 1)) (a (n + 2))) ∨
      ∃ q r, Prefix q r (a (n + 1)) ∧ a n % q = r

/-- Least in lexicographic order among all infinite valid sequences. -/
def Earliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ a' : ℕ → ℕ, Valid a' → ∀ n,
    (∀ i < n, a i = a' i) → a n ≤ a' n

theorem main : ∃! a : ℕ → ℕ, Earliest a ∧
    ∀ x : ℕ, (∃ n, a n = x) ↔ Allowed x := by
  sorry

end OMA.S_oeis_a342158
