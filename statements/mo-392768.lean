import Mathlib

/-!
# Dyadic distribution of 0/1 permanents

Source: https://mathoverflow.net/questions/392768

Credit: @max-otc

Claim: for all reals a, b with 1 < b < a < a*b < 2, there is a polynomial p (fixed, independent of n)
such that the fraction of n×n 0/1 matrices whose permanent lies in [b*2^m, a*2^m] for some
m ∈ {0,...,⌊log₂ n!⌋} is at least 1/p(n). The expected answer is yes.
Conventions: matrices are Fin n → Fin n → Bool (true = 1), the permanent is computed in ℕ and cast to ℝ,
and p is a real polynomial that may depend on a, b. The bound is stated for all sufficiently large n,
because for n = 1 the fraction is 0 (the permanent is 0 or 1, and the interval lies in (1,2)), so the bound cannot hold for every n.
Not stated here: nothing else is left out.
-/

namespace OMA.S_mo_392768

/-- Permanent of a 0/1 matrix, given as a Bool-valued matrix. -/
def perm (n : ℕ) (M : Fin n → Fin n → Bool) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, (if M i (σ i) then 1 else 0 : ℕ)

open Classical in
/-- Fraction of n×n 0/1 matrices whose permanent lies in `[b*2^m, a*2^m]` for some `m ≤ ⌊log₂ n!⌋`. -/
noncomputable def frac (a b : ℝ) (n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun M : Fin n → Fin n → Bool =>
    ∃ m ∈ Finset.range (Nat.log 2 n.factorial + 1),
      b * 2 ^ m ≤ (perm n M : ℝ) ∧ (perm n M : ℝ) ≤ a * 2 ^ m)).card : ℝ) / 2 ^ (n * n)

theorem main : ∀ a b : ℝ, 1 < b → b < a → a < a * b → a * b < 2 →
    ∃ p : Polynomial ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      0 < p.eval (n : ℝ) ∧ 1 / p.eval (n : ℝ) ≤ frac a b n := by
  sorry

end OMA.S_mo_392768
