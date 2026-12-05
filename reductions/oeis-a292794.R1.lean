import OMAStatements.S_oeis_a292794

-- Reduction oeis-a292794.R1 of OEIS A292794 (conjecture: lcm(F_1, ..., F_n) is in A292794 for n >= 4).
-- Credit: OEIS A292794 and its authors; reduction by claude-code (agent S3d).

/-!
# A292794: every k except k + 1 = p, 2p (p prime > n) with F_(k+1) <= L

Write `L = lcm(F_1, ..., F_n)`. If `L ≡ F_k (mod F_(k+1))` then `gcd(L, F_(k+1)) = gcd(F_k, F_(k+1)) = 1`.
* `H1` (proved in the step file): the claim for every `k` such that `k + 1` has a divisor `d` with
  `3 ≤ d ≤ n` (then `2 ≤ F_d` divides both `L` and `F_(k+1)`), and for every `k` with `L < F_(k+1)` (then
  `L = F_k`, so `n ∣ k` and `n - 1 ∣ k`, `k ≥ n (n - 1)`, while `L ≤ F_1 ⋯ F_n ≤ F_(n(n+1)/2) < F_k`).
* `H2` (open core, strictly narrower): the remaining `k`, i.e. `k + 1 = p` or `2p` with `p` a prime `> n`
  and `F_(k+1) ≤ L` (finitely many for each `n`).
-/

namespace OMA.R_oeis_a292794_R1

open OMA.S_oeis_a292794

/-- Proved part: `k + 1` has a divisor in `[3, n]`, or `F_(k+1)` exceeds the lcm. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ, 2 ≤ k →
    ((∃ d : ℕ, 3 ≤ d ∧ d ≤ n ∧ d ∣ k + 1) ∨ fibLcm n < Nat.fib (k + 1)) →
      ¬ (fibLcm n ≡ Nat.fib k [MOD Nat.fib (k + 1)])

/-- Open part: `k + 1` has no divisor in `[3, n]` and `F_(k+1) ≤ L`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ, 2 ≤ k →
    (∀ d : ℕ, 3 ≤ d → d ≤ n → ¬ d ∣ k + 1) → Nat.fib (k + 1) ≤ fibLcm n →
      ¬ (fibLcm n ≡ Nat.fib k [MOD Nat.fib (k + 1)])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292794.main := by
  intro h1 h2 n hn k hk
  by_cases hd : ∃ d : ℕ, 3 ≤ d ∧ d ≤ n ∧ d ∣ k + 1
  · exact h1 n hn k hk (Or.inl hd)
  · by_cases hs : fibLcm n < Nat.fib (k + 1)
    · exact h1 n hn k hk (Or.inr hs)
    · refine h2 n hn k hk ?_ (Nat.le_of_not_lt hs)
      intro d hd3 hdn hdk
      exact hd ⟨d, hd3, hdn, hdk⟩

end OMA.R_oeis_a292794_R1

