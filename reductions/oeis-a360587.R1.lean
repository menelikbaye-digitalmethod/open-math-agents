import OMAStatements.S_oeis_a360587
import Mathlib

-- Reduction oeis-a360587.R1 of OEIS A360587 (least k whose n consecutive factors avoid digit 2)
-- Credit: open-math-agents bot

/-!
# A360587: splitting the conjecture into a finite check and a large-case remainder

The OEIS entry conjectures that `a(n) = -1` for `n = 31` and all `n >= 33`, i.e. that every
product of `n` consecutive positive integers contains the digit `2` for those `n`
(the value `a(32) = 13` shows that `n = 32` is genuinely exceptional).

The statement is a universally quantified digit condition on the products
`prod_{i < n} (k + i)`.  The reduction splits it into

* `H1`: the finite part, `n = 31` and `1 <= k <= 40`.  These are 40 concrete products, each
  a product of 31 consecutive integers, all of which visibly contain a `2`
  (for instance `k = 1` gives `31! = 8222838654177922817725562880000000`).
* `H2`: the four remaining cases, namely `n = 33` (all `k`), `n = 34` (all `k`),
  `n = 31` with `k > 40`, and `n >= 35` with arbitrary `k`.

`main` only performs the case analysis on `n` and on `k <= 40`; no digit computation is
needed for it.  Proving `H1` is pure finite verification (see the staged step file).
-/

namespace OMA.R_oeis_a360587_R1

open OMA.S_oeis_a360587

/-- Finite part: for `n = 31` and `1 <= k <= 40` the product of the 31 consecutive integers
`k, k+1, ..., k+30` contains the digit `2`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 40 →
    2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 31, (k + i))

/-- Remaining cases: the lengths `n = 33` and `n = 34` for every `k`, the length `n = 31` for
`k > 40`, and every length `n >= 35`. -/
def H2 : Prop :=
  (∀ k : ℕ, 1 ≤ k → 2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 33, (k + i))) ∧
  (∀ k : ℕ, 1 ≤ k → 2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 34, (k + i))) ∧
  (∀ k : ℕ, 1 ≤ k → 40 < k → 2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 31, (k + i))) ∧
  (∀ n : ℕ, 35 ≤ n → ∀ k : ℕ, 1 ≤ k →
    2 ∈ Nat.digits 10 (∏ i ∈ Finset.range n, (k + i)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360587.main := by
  intro h1 h2 n hn k hk
  rcases h2 with ⟨ha, hb, hc, hd⟩
  by_cases h31 : n = 31
  · subst h31
    by_cases hk40 : k ≤ 40
    · exact h1 k hk hk40
    · exact hc k hk (by omega)
  · have h33 : 33 ≤ n := hn.resolve_left h31
    by_cases h33e : n = 33
    · subst h33e
      exact ha k hk
    · by_cases h34e : n = 34
      · subst h34e
        exact hb k hk
      · exact hd n (by omega) k hk

end OMA.R_oeis_a360587_R1
