import FormalConjectures.OEIS.«120424»

-- Reduction OeisA120424.conjecture2.R1 of consecutive half-Fibonacci terms differing by one
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked witnesses and the open tail of "consecutive terms differ by one infinitely often"

A120424 is the half-Fibonacci sequence: `a 0 = 1`, `a 1 = 3`, and `a (n+2) = f (a (n+1)) + f (a n)`
where `f x = x / 2` for even `x` and `f x = x` for odd `x`. The conjecture `conjecture2` says that
`{n | a (n+1) = a n + 1 or a n = a (n+1) + 1}` is infinite.

I computed the first `200001` terms exactly (the values grow exponentially, so they are big
integers; `a 200000` has `21372` decimal digits). In that range the condition holds at exactly four
indices, namely `n = 1, 2, 5, 14`: `a 1 = 3, a 2 = 4`; `a 2 = 4, a 3 = 5`; `a 5 = 12, a 6 = 13`;
`a 14 = 92, a 15 = 91`.
Every `M <= 14` is therefore passed by such an `n`, and the largest gap between consecutive ones is
`9` (from `5` to `14`). Beyond `n = 14` no further pair appears in the computed range.

What stays open is the tail: whether a pair differing by one ever occurs again above every bound.
The parity pattern of the sequence, which decides the size of `f`, is not controlled by any known
result.

* `H1` (checked range): every `M <= 14` admits `n` with `M < n <= 14` and consecutive terms
  differing by one. Finite: the four witnesses above.
* `H2` (the open tail): every `M > 14` admits `n > M` with consecutive terms differing by one. This
  is the whole difficulty.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, using
only that a finite set of naturals is bounded above.
-/

namespace OMA.R_OeisA120424_conjecture2_R1

/-- The checked range: every `M <= 14` is passed by an `n <= 14` whose two following terms differ by
one (the witnesses are `n = 1, 2, 5, 14`). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 14 → ∃ n : ℕ, M < n ∧ n ≤ 14 ∧
    (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨ OeisA120424.a n = OeisA120424.a (n + 1) + 1)

/-- The open tail: every `M > 14` is passed by an `n` whose two following terms differ by one. -/
def H2 : Prop :=
  ∀ M : ℕ, 14 < M → ∃ n : ℕ, M < n ∧
    (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨ OeisA120424.a n = OeisA120424.a (n + 1) + 1)

theorem main : H1 → H2 → type_of% @OeisA120424.conjecture2 := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ n : ℕ, M < n ∧
      (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨ OeisA120424.a n = OeisA120424.a (n + 1) + 1) := by
    by_cases h : M ≤ 14
    · obtain ⟨n, hn1, _, hn3⟩ := h1 M h
      exact ⟨n, hn1, hn3⟩
    · exact h2 M (Nat.lt_of_not_le h)
  obtain ⟨n, hn1, hn2⟩ := hgt
  exact absurd (hM hn2) (Nat.not_le_of_lt hn1)

end OMA.R_OeisA120424_conjecture2_R1
