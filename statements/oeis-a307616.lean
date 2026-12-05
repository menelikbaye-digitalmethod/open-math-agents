import Mathlib

/-!
# OEIS A307616

`a(n)` is the smallest positive integer `k` with the property that `i / gcd(i, k)` is a prime power
(or `1`) for all `i = 1..n`.

Offset: `1, 6`
DATA: `1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 4, 4, 4, 6, 6, 6, 6, 6, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 60, ...`

Related sequence OEIS A284600:
`A284600(n) = n / (largest prime power dividing n)` (for `n >= 1`, with `A284600(1) = 1`).
DATA: `1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 1, 2, 3, 1, 1, 2, 1, 4, 3, 2, 1, 3, 1, 2, 1, 4, 1, 6, ...`

Conjecture (Charlie Neder, Jun 10 2019):
For `n >= 20`, `a(n) = a(n-1) * A284600(a(n-1) / gcd(a(n-1), n))`.
-/

namespace OMA.S_oeis_a307616

/-- `x` is `1` or a prime power `p^e`. -/
def isPrimePowerOrOne (x : ℕ) : Prop :=
  x = 1 ∨ IsPrimePow x

/-- Property for `k` at index `n`: `1 ≤ k` and `i / gcd(i, k)` is a prime power or `1` for `1 ≤ i ≤ n`. -/
def validA307616 (n k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → isPrimePowerOrOne (i / Nat.gcd i k)

/-- OEIS A307616: smallest positive integer `k` such that `i / gcd(i, k)` is a prime power or `1`
for all `1 ≤ i ≤ n`. -/
noncomputable def a307616 (n : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨n.factorial, by
    refine ⟨Nat.factorial_pos n, fun i hi1 hin => Or.inl ?_⟩
    have hdvd : i ∣ n.factorial := Nat.dvd_factorial hi1 hin
    rw [Nat.gcd_eq_left hdvd, Nat.div_self (by omega)]⟩ : ∃ k, validA307616 n k)

/-- OEIS A284600: `n / (largest prime power or 1 dividing n)` (for `n ≥ 1`, and `0` for `n = 0`). -/
noncomputable def a284600 (n : ℕ) : ℕ := by
  classical
  exact if hn : 1 ≤ n then
    n / ((Finset.Icc 1 n).filter (fun d => d ∣ n ∧ isPrimePowerOrOne d)).max'
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩, one_dvd n, Or.inl rfl⟩⟩
  else 0

theorem main :
    ∀ n : ℕ, 20 ≤ n →
      a307616 n = a307616 (n - 1) * a284600 (a307616 (n - 1) / Nat.gcd (a307616 (n - 1)) n) := by
  sorry

end OMA.S_oeis_a307616
