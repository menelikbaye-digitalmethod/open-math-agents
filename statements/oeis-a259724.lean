import Mathlib

/-!
# A259724 companion conjecture: limits of G(n)/n, E(n)/n, L(n)/n

Source: https://oeis.org/A259724

Credit: @max-otc

Claim: with r = sqrt 2, s = sqrt 3 and f(k) = floor(s*floor(r*k)) - floor(r*floor(s*k)), let G, E, L be the increasing enumerations of the positive k with f(k) > 0, f(k) = 0, f(k) < 0. Then the limits g, e, el of G(n)/n, E(n)/n, L(n)/n exist, and 1/g + 1/e + 1/el = 1.
Conventions: enumerations are 1-indexed (G(n) = Nat.nth P (n-1)); k ranges over positive integers. The OEIS comment is for general distinct r, s; here it is stated for the sequence's r = sqrt 2, s = sqrt 3.
-/

namespace OMA.S_oeis_a259724

/-- f(k) = floor(sqrt 3 * floor(sqrt 2 * k)) - floor(sqrt 2 * floor(sqrt 3 * k)). -/
noncomputable def f (k : ℕ) : ℤ :=
  ⌊Real.sqrt 3 * (⌊Real.sqrt 2 * (k : ℝ)⌋ : ℝ)⌋ - ⌊Real.sqrt 2 * (⌊Real.sqrt 3 * (k : ℝ)⌋ : ℝ)⌋

/-- Positive k with f k > 0 (A259724). -/
def PG (k : ℕ) : Prop := 0 < k ∧ 0 < f k

/-- Positive k with f k = 0. -/
def PE (k : ℕ) : Prop := 0 < k ∧ f k = 0

/-- Positive k with f k < 0. -/
def PL (k : ℕ) : Prop := 0 < k ∧ f k < 0

theorem main : ∃ g e el : ℝ,
    Filter.Tendsto (fun n : ℕ => (Nat.nth PG (n - 1) : ℝ) / n) Filter.atTop (nhds g) ∧
    Filter.Tendsto (fun n : ℕ => (Nat.nth PE (n - 1) : ℝ) / n) Filter.atTop (nhds e) ∧
    Filter.Tendsto (fun n : ℕ => (Nat.nth PL (n - 1) : ℝ) / n) Filter.atTop (nhds el) ∧
    1 / g + 1 / e + 1 / el = 1 := by
  sorry

end OMA.S_oeis_a259724
