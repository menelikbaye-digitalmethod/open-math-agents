import Mathlib

/-!
# OEIS A380414: a(n) = phi(2 + phi(3 + phi(4 + ... + phi(A246655(n)))))

Source: https://oeis.org/A380414
Credit: Sudharsan Rajendiran

A380414(n) is `phi(2 + phi(3 + phi(4 + ... + phi(A246655(n)))))`, where `phi` is Euler's totient
function and A246655 lists the prime powers `2, 3, 4, 5, 7, 8, 9, ...` (offset 1). The entry states
two conjectures: (1) `a(n)` can be only 1, 2, 4, 6 or 8; (2) for `n ≥ 1110`, `a(n) = 4`. We state
both as a conjunction.

Conventions: as in the Mathematica program of the entry (and matching the data), the nesting runs
over the prime powers `q_1 = 2, q_2 = 3, q_3 = 4, q_4 = 5, q_5 = 7, ...` only, i.e.
`a(n) = phi(q_1 + phi(q_2 + ... + phi(q_n)))` with `q_k = A246655(k)`. Here
`q k = Nat.nth IsPrimePow k` is the `(k+1)`-st prime power (0-indexed), and `inner n j` is the
value of the innermost `j` levels, `inner n 0 = 0` and
`inner n (j+1) = phi(q (n - (j+1)) + inner n j)`, so `a n = inner n n`.
-/

namespace OMA.S_oeis_a380414

/-- `q k`: the `(k+1)`-st prime power, so `q k = A246655(k+1)` (`q 0 = 2`). -/
noncomputable def q (k : ℕ) : ℕ := Nat.nth IsPrimePow k

/-- `inner n j = phi(q(n-j) + phi(q(n-j+1) + ... + phi(q(n-1))))`, the innermost `j` levels. -/
noncomputable def inner (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.totient (q (n - (j + 1)) + inner n j)

/-- A380414(n) for `n ≥ 1`: `phi(q_1 + phi(q_2 + ... + phi(q_n)))` over the prime powers. -/
noncomputable def a (n : ℕ) : ℕ := inner n n

/-- Conjectures 1 and 2 of the entry. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ∈ ({1, 2, 4, 6, 8} : Finset ℕ)) ∧
    (∀ n : ℕ, 1110 ≤ n → a n = 4) := by
  sorry

end OMA.S_oeis_a380414
