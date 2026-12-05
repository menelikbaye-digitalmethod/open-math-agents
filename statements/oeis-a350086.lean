import Mathlib

/-!
# OEIS A350086: Smallest totient k > 1 with A005277(n)*k a nontotient

Source: https://oeis.org/A350086
Credit: Sudharsan Rajendiran

A350086(n) (offset 1) is the smallest totient number `k > 1` such that `A005277(n)*k` is a
nontotient number, or `0` if no such number exists; A005277 lists the nontotients, the even numbers
`r` such that `phi(m) = r` has no solution. The entry (Jianing Song) conjectures:
(1) `a(n) ≠ 0` for all `n`;
(2) every totient number `> 1` which is not of the form `m*m'`, where `m > 1` is a totient and
`m' > 1` is in A301587, appears in this sequence. Here A301587 lists the positive integers `m` such
that whenever `n` is in the range of the Euler totient function, so is `m*n`.
We state both as a conjunction.

Conventions: `Tot k` means `k` is a value of `Nat.totient`; a nontotient is an even positive `r`
with `¬ Tot r`. Conjecture (1) says that for every nontotient `r` the set `S r` of totients
`k > 1` with `¬ Tot (r * k)` is nonempty; in (2), `N` appears in the sequence when `N` is the least
element of `S r` for some nontotient `r`.
-/

namespace OMA.S_oeis_a350086

/-- `k` is a totient number (a value of Euler's totient function). -/
def Tot (k : ℕ) : Prop := ∃ x : ℕ, Nat.totient x = k

/-- `r` is a nontotient (a term of A005277). -/
def NonTot (r : ℕ) : Prop := 0 < r ∧ Even r ∧ ¬ Tot r

/-- The totients `k > 1` such that `r * k` is not a totient. -/
def S (r : ℕ) : Set ℕ := {k | 1 < k ∧ Tot k ∧ ¬ Tot (r * k)}

/-- A301587: positive `m` such that `m * n` is a totient whenever `n` is. -/
def A301587 (m : ℕ) : Prop := 0 < m ∧ ∀ n : ℕ, Tot n → Tot (m * n)

theorem main : (∀ r : ℕ, NonTot r → (S r).Nonempty) ∧
    ∀ N : ℕ, 1 < N → Tot N →
      ¬ (∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ N = m * m') →
      ∃ r : ℕ, NonTot r ∧ IsLeast (S r) N := by
  sorry

end OMA.S_oeis_a350086
