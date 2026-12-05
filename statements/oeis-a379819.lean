import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.Fin
import Mathlib.NumberTheory.Padics.PadicVal.Defs

/-!
# OEIS A379819: the interpolated triangle from A379818

Source: https://oeis.org/A379819
The source indexes its coefficients from one. Indexing them by `Fin k` uses
exponents `j.val` in place of `j - 1`. The recursion for A379818 is adapted
from @agchua's Apache-2.0 formalization in lefttosolve2/open-math-agents,
commit a8f17fb0cc. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-/
namespace OMA.S_oeis_a379819

/-- A007814: the 2-adic valuation of n. -/
noncomputable def A007814 (n : ℕ) : ℕ := padicValNat 2 n

/-- A025480(n) = floor(n / 2^A001511(n+1)), with A001511(m) = A007814(m) + 1. -/
noncomputable def A025480 (n : ℕ) : ℕ := n / 2 ^ (A007814 (n + 1) + 1)

/-- A379818: a(0) = 1, a(2h+1) = a(h), and for h > 0
a(2h) = a(h) + a(h - 2^f(h)) + a(2h - 2^f(h)) + a(A025480(h-1)), f = A007814. -/
noncomputable def a (n : ℕ) : ℕ :=
  if _h0 : n = 0 then 1
  else if _h1 : n % 2 = 1 then a (n / 2)
  else a (n / 2) + a (n / 2 - 2 ^ A007814 (n / 2)) + a (n - 2 ^ A007814 (n / 2)) +
    a (A025480 (n / 2 - 1))
termination_by n
decreasing_by
  all_goals
    have h2 : 0 < 2 ^ A007814 (n / 2) := Nat.two_pow_pos _
    have h3 : A025480 (n / 2 - 1) ≤ n / 2 - 1 :=
      Nat.div_le_self (n / 2 - 1) (2 ^ (A007814 (n / 2 - 1 + 1) + 1))
    omega

noncomputable abbrev b (n : ℕ) : ℚ := a n

def Fits (k : ℕ) (r : Fin k → ℚ) : Prop :=
  ∀ i : Fin k, b (2 ^ k * (2 ^ (i.val + 1) - 1)) =
    ∑ j : Fin k, r j * b (2 ^ j.val * (2 ^ (i.val + 1) - 1))

noncomputable def residual (k : ℕ) (r : Fin k → ℚ) (n : ℕ) : ℚ :=
  b (2 ^ k * (2 * n + 1)) - ∑ j : Fin k, r j * b (2 ^ j.val * (2 * n + 1))

def weight (n : ℕ) : ℕ :=
  if n = 0 then 0 else weight (n / 2) + n % 2
termination_by n
decreasing_by omega

/-- A341392, using its even and odd recurrences. -/
def edge (n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n % 2 = 1 then edge (n / 2)
  else (weight (n / 2) + 1) * edge (n / 2)
termination_by n
decreasing_by all_goals omega

/-- The source recurrence, with its odd row substituted in the even case. -/
def c (n k : ℕ) : ℚ :=
  if n = 0 then if k = 0 then 1 else 0
  else if k = 0 then edge n
  else
    let h := n / 2
    let odd := c h k + ((weight h : ℚ) - k + 2) * c h (k - 1)
    if n % 2 = 1 then odd
    else ((weight h : ℚ) - k + 1) * odd + if k ≤ weight h then c h (k - 1) else 0
termination_by n
decreasing_by all_goals omega

/-- A130032(k+1) as the product of j²+j+1 over 1 ≤ j ≤ k. -/
def scale (k : ℕ) : ℕ := ∏ j ∈ Finset.range k, ((j + 1) * (j + 2) + 1)

theorem main :
    (∀ k : ℕ, ∃! r : Fin k → ℚ, Fits k r) ∧
    (∀ k (r : Fin k → ℚ), Fits k r →
      residual k r (2 ^ k - 1) = ((k : ℚ) + 1) * scale k) ∧
    (∀ n k (r : Fin k → ℚ), k ≤ n → Fits k r →
      residual k r (2 ^ n - 1) / residual k r (2 ^ k - 1) = Nat.stirlingSecond (n + 1) (k + 1)) ∧
    (∀ n k (r : Fin k → ℚ), k ≤ weight n → Fits k r →
      residual k r n / residual k r (2 ^ k - 1) = c n (weight n - k)) := by
  sorry

end OMA.S_oeis_a379819
