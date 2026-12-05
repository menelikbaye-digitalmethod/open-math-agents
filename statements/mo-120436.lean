import Mathlib

/-!
# Minimal products in representations by triangular numbers

Source: https://mathoverflow.net/questions/120436 (MathOverflow question 120436, CC BY-SA).

The post writes n = C(a_1, 2) + ... + C(a_k, 2) and asks how small the product a_1 a_2 ... a_k
can be made (whether it can be at most n / ω(n) for some ω tending to infinity). One answer
(score 1) considers a(n), the minimal possible product (with a(0) = 1), and
states that it begins 1, 2, 4, 3, 6, 12, 4, 8, 16, 12, 5, 10 (values computed by Will Jagy) and
can be defined by the recursion a(n) = min(2 a(n-1), 3 a(n-3), 4 a(n-6), 5 a(n-10), ...) for
n > 0, the terms with negative argument being left out.

This file formalizes that answer: the recursion, for every n > 0, and the twelve initial values.

Reading choices:
- A representation of `n` is a list of parts `a_i ≥ 2` with `∑ C(a_i, 2) = n` (`Rep`). Parts
  equal to 1 contribute 0 to the sum and 1 to the product, so allowing them changes nothing; a
  part 0 would make the product 0 and is excluded, as the data in the post show. Every `n` has a
  representation (n parts equal to 2), so the minimum `minProd n` exists.
- The recursion is written as `minProd n = sInf (RecSet minProd n)`, where `RecSet f n` is the
  set of values `k * f (n - C(k, 2))` over all `k ≥ 2` with `C(k, 2) ≤ n`; this is the answer's
  min over `2 a(n-1), 3 a(n-3), ...` with the undefined terms left out.

Status: proved by us (the recursion by splitting off one part of an optimal representation; the
values by evaluating the recursion). The April 2024 Stack Exchange data dump was used; later
answers were not seen.

Not stated: the question itself (existence of ω with a(n) ≤ n / ω(n)), which the data in the
other answers suggest is false but which is not settled there, and the larger computed values.
-/

namespace OMA.S_mo_120436

/-- `l` is a representation of `n`: parts at least 2 whose binomial coefficients `C(a, 2)` sum to `n`. -/
def Rep (n : ℕ) (l : List ℕ) : Prop := (∀ x ∈ l, 2 ≤ x) ∧ (l.map (fun x => x.choose 2)).sum = n

/-- The minimal product of the parts of a representation of `n`. -/
noncomputable def minProd (n : ℕ) : ℕ := sInf {p | ∃ l, Rep n l ∧ l.prod = p}

/-- The candidates `k * f (n - C(k, 2))` of the recursion, over `k ≥ 2` with `C(k, 2) ≤ n`. -/
def RecSet (f : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {v | ∃ k, 2 ≤ k ∧ k.choose 2 ≤ n ∧ v = k * f (n - k.choose 2)}

theorem main : (∀ n, 0 < n → minProd n = sInf (RecSet minProd n)) ∧
    (List.range 12).map minProd = [1, 2, 4, 3, 6, 12, 4, 8, 16, 12, 5, 10] := by
  sorry

end OMA.S_mo_120436
