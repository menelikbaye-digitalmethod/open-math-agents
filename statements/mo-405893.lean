import Mathlib

/-!
# Norm-one elements of `ℤ[√n] / p^k` versus the global units

Source: https://mathoverflow.net/questions/405893

Question (MathOverflow 405893, 2021). Let `n` be a squarefree positive integer, `K = ℤ[√n]`, and
`ε` its fundamental unit, so that the units of `K` are `±ε^j`. For a prime `p` and `k ≥ 1`, let
`I_{p^k}` be the group of elements `a + b√n` of `(K / p^k K)^×` of norm `a^2 - n b^2 ≡ 1`
modulo `p^k`. Can `I_{p^k}` be described as `{±1} × ⟨ε_{p^k}⟩`, where `ε_{p^k}` is the
reduction of `ε` modulo `p^k`?

`main` states that this fails in general. For `n = 3`, `p = 19`, `k = 1` there is an element
of `ℤ[√3]` whose norm is `1` modulo `19` but which is not congruent modulo `19` to any unit of
`ℤ[√3]`; since the units of `ℤ[√3]` are exactly `±ε^j`, the reductions `±ε^j` do not exhaust
`I_{19}`.

Conventions:
* `ℤ√3` is Mathlib's `Zsqrtd 3` with norm `Zsqrtd.norm (a + b√3) = a^2 - 3 b^2`.
* Congruence modulo `19` in `ℤ√3` is divisibility of the difference by `19`.
-/

namespace OMA.S_mo_405893

/-- Not every element of `ℤ[√3]` of norm `1` modulo `19` is congruent modulo `19` to a unit of
`ℤ[√3]`. -/
theorem main :
    ¬ ∀ x : ℤ√3, x.norm ≡ 1 [ZMOD 19] → ∃ u : (ℤ√3)ˣ, (19 : ℤ√3) ∣ x - (u : ℤ√3) := by
  sorry

end OMA.S_mo_405893
