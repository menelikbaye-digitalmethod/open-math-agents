import Mathlib

/-!
# A203524: a(n) = Product_{2 <= i < j <= n+1} (prime(i) + prime(j)).

Source: https://oeis.org/A203524
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A203524 (Clark Kimberling, Jan 03 2012): It is
conjectured that each term is divisible by the corresponding superfactorial, A000178(n)

Conventions:
* The sequence has offset 1 (data 1, 8, 960, 3870720, 535088332800, 4746447547269120000,
  2251903055463146166681600000, 101133031075657891684280256430080000000,
  764075218501479062478490016486870993810227200000000,
  510692344365454233151092604262379676645631378616169267200000000000, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k). A000178(n) is the superfactorial 0! * 1! * ... * n!, the product of `Nat.factorial
  k` over `Finset.range (n + 1)`. The product over 2 <= i < j <= n+1 is taken over the pairs in
  `Finset.Icc 2 (n + 1) ×ˢ Finset.Icc 2 (n + 1)` with i < j. The range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a203524

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A203524. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (∏ k ∈ Finset.range (n + 1), k.factorial) ∣
    ∏ p ∈ (Finset.Icc 2 (n + 1) ×ˢ Finset.Icc 2 (n + 1)).filter (fun p => p.1 < p.2),
      (pr p.1 + pr p.2) := by
  sorry

end OMA.S_oeis_a203524
