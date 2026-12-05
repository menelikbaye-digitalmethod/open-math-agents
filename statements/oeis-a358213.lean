import Mathlib

/-!
# OEIS A358213: first occurrence of the n-th primorial in A356309

Source: https://oeis.org/A358213
Credit: Sudharsan Rajendiran

A276086 is the primorial base exp-function: if `n = Sum_i d_i * (p_1 ... p_i)` in primorial base
(digits `0 ≤ d_i < p_(i+1)`), then `A276086(n) = Prod_i p_(i+1)^(d_i)`. A356309(n) is the least
`j ≥ n` such that `n` and `A276086(j)` are coprime, and A356302(n) = A356309(n) - n (the least
`k ≥ 0` with `n` and `A276086(n+k)` coprime). A358213(n) (offset 0) is the index of the first
occurrence of the primorial A002110(n) = `p_1 ... p_n` in A356309. The entry conjectures that from
`a(2) = 3` onward these are the positions of the records in A356302 after its initial zero.
We state: listing the record positions of A356302 among the indices `m ≥ 1` (the first one is
`m = 1`, with value 0), the `n`-th record position (1-based) equals `a(n)` for every `n ≥ 2`.

Conventions: `p_(i+1) = Nat.nth Nat.Prime i`. The primorial base expansion is computed digit by
digit with fuel `n + 1` (more than enough steps, since every step divides by at least 2). A record
position of `f` among the indices `≥ 1` is an `m ≥ 1` with `f j < f m` for all `1 ≤ j < m`.
-/

namespace OMA.S_oeis_a358213

/-- Helper for A276086: the contribution of the primorial base digits of `n`, starting with the
`k`-th prime (0-based), using at most `fuel` digits. -/
noncomputable def expAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, k, n =>
    Nat.nth Nat.Prime k ^ (n % Nat.nth Nat.Prime k) * expAux fuel (k + 1) (n / Nat.nth Nat.Prime k)

/-- A276086(n), the primorial base exp-function. -/
noncomputable def A276086 (n : ℕ) : ℕ :=
  expAux (n + 1) 0 n

/-- A356309(n): the least `j ≥ n` such that `n` and `A276086(j)` are coprime. -/
noncomputable def A356309 (n : ℕ) : ℕ :=
  sInf {j : ℕ | n ≤ j ∧ Nat.Coprime n (A276086 j)}

/-- A356302(n) = A356309(n) - n. -/
noncomputable def A356302 (n : ℕ) : ℕ :=
  A356309 n - n

/-- A002110(n): the product of the first `n` primes. -/
noncomputable def primorial (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A358213(n): the index of the first occurrence of A002110(n) in A356309. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {i : ℕ | A356309 i = primorial n}

/-- `m ≥ 1` is a record position of A356302 among the indices `≥ 1`. -/
def IsRecord (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ j : ℕ, 1 ≤ j → j < m → A356302 j < A356302 m

theorem main : ∀ n : ℕ, 2 ≤ n → Nat.nth IsRecord (n - 1) = a n := by
  sorry

end OMA.S_oeis_a358213
