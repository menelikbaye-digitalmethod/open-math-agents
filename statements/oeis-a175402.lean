import Mathlib

/-!
# OEIS A175402: iterating the left-nested power tower of decimal digits

Source: https://oeis.org/A175402
Credit: Sudharsan Rajendiran

A175402(n) is the number of iterations of the map
`r -> (((D_1^D_2)^D_3)^...)^D_k`, where `D_1, ..., D_k` are the decimal digits of `r` from the most
significant one, needed to reach a one-digit number, starting at `r = n`. The OEIS entry
conjectures that `max(a(n)) = 4`. We state this as: every `n` reaches a one-digit number after at
most `4` iterations, and some `n` needs exactly `4` iterations (i.e. its first four iterates,
including `n` itself, all have at least two digits).

Conventions: the digits of `r` from the most significant one are `(Nat.digits 10 r).reverse`, and
the map folds `(·^·)` from the left over this list (so `0^0 = 1`, which never arises since the
leading digit of a number at least `10` is nonzero); `0` is sent to `0`. A number is one-digit when
it is less than `10`; one-digit numbers are fixed by the map.
-/

namespace OMA.S_oeis_a175402

/-- The map `r -> (((D_1^D_2)^D_3)^...)^D_k` on the decimal digits `D_1 ... D_k` of `r`
(most significant first). -/
def step (r : ℕ) : ℕ :=
  match (Nat.digits 10 r).reverse with
  | [] => 0
  | d :: ds => ds.foldl (· ^ ·) d

theorem main :
    (∀ n : ℕ, ∃ k ≤ 4, step^[k] n < 10) ∧
      (∃ n : ℕ, ∀ k < 4, 10 ≤ step^[k] n) := by
  sorry

end OMA.S_oeis_a175402
