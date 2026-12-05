import Mathlib

/-!
# OEIS A113703: retrograde trajectory of 10 under k -> A111273(k)

Source: https://oeis.org/A113703
Credit: @max-otc

A111273(n) (n ≥ 1) is the smallest divisor of the triangular number n(n+1)/2 not already among A111273(1..n-1).
The trajectory t starts at t 0 = 10 (offset 0), and t (k+1) is the index m ≥ 1 with A111273(m) = t k (retrograde step).
Claim (conjecture): the sequence t is not periodic, stated as: there is no p > 0 with t (n+p) = t n for all n.
Since the map is injective, purely periodic and eventually periodic coincide.
-/

namespace OMA.S_oeis_a113703

/-- One step of building the list of terms of A111273: append the smallest divisor of T(len+1) not yet in the list. -/
noncomputable def step (l : List ℕ) : List ℕ :=
  l ++ [sInf {d : ℕ | 0 < d ∧ d ∣ (l.length + 1) * (l.length + 2) / 2 ∧ d ∉ l}]

/-- The list of the first n terms A111273(1), ..., A111273(n). -/
noncomputable def L (n : ℕ) : List ℕ := step^[n] []

/-- A111273(n) for n ≥ 1. -/
noncomputable def A (n : ℕ) : ℕ := (L n).getD (n - 1) 0

/-- Retrograde trajectory of 10: t 0 = 10, t (k+1) is the least m ≥ 1 with A m = t k. -/
noncomputable def t : ℕ → ℕ
  | 0 => 10
  | k + 1 => sInf {m : ℕ | 0 < m ∧ A m = t k}

/-- The trajectory is not periodic. -/
theorem main : ¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, t (n + p) = t n := by
  sorry

end OMA.S_oeis_a113703
