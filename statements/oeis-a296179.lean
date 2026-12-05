import Mathlib

/-!
# A296179: Number of points of the inner discrete Theodorus spiral on sheet S_n, n >= 1. First differences of A295339.

Source: https://oeis.org/A296179
Credit: @trnorga

A296179 is defined by the entry as `a(n) = b(n) - b(n-1)` for `n >= 1`, with `b(n) = A295339(n)`
and `b(0) = 0`, where `b(n)` is the least `k` for the inner discrete Theodorus spiral to complete
`n` revolutions. The conjecture of the entry is

*Conjecture: a(n) = A295338(n), for n >= 2*

where A295338 (https://oeis.org/A295338) counts the points of the *outer* discrete Theodorus
spiral on sheet `S_n`, i.e. `A295338(n) = b'(n) - b'(n-1)` with `b'(n) = A072895(n)`.

Readings taken from the source entries (the entry gives two different formulas for the inner
argument, and they do not agree; only one of them reproduces the entry's own data):

* Outer spiral (A072895): `phi(1) = 0` and `phi(k) = phi(k-1) + arctan(1/sqrt(k-1))`, hence
  `phi(k) = sum_{j=1}^{k-1} arctan(1/sqrt j)`; `A072895(n)` is the least `k` with
  `sum_{i=1}^{k} arctan(1/sqrt i) > 2 Pi n`, i.e. with `phi(k+1) > 2 Pi n`.
* Inner spiral (A295339 comment, with the Waldvogel link): the inner point `zhat(k)` is the mirror
  image of the outer point `z(k)` in the line through `0` and `z(k+1)`, whence
  `phihat(k) = 2 phi(k+1) - phi(k)`. This is the reading used here. The alternative the same
  comment states, `phihat(k) = phi(k) + arctan(1/sqrt k)`, produces `17, 54, 110, 186, ...`, i.e. the
  OUTER values, and not A295339's data `15, 52, 108, 184, ...`; the mirror reading reproduces all
  39 terms of the A295339 b-file.
* A295339 (the entry's own formula): `a(n) = -1 + first position of n in
  Khat = {floor(phihat(k) / (2 Pi))}_{k >= 1}`.
* A295338: the entry writes `a(n) = b(n+1) - b(n)` together with the explicit exception
  `a(1) = 17`; its data begins `17, 37, 56, 76, ...`, which is `b'(n) - b'(n-1)` with `b'(0) = 0`.
  That is the reading used here, and it is what makes the entry's `a(1) = 17` hold without a
  special case.
* `n >= 2` is the range of the conjecture; at `n = 1` the two sides differ (`15` against `17`).

The conjecture is equivalent to the conjecture stated in A295339, namely `b(n) + 2 = b'(n)` for
`n >= 1`; the difference form is what A296179 states, so that is what is formalised.
-/

namespace OMA.S_oeis_a296179

/-- `alpha j = arctan(1/sqrt j)`, the angle added at the `j`-th step of the Theodorus spiral. -/
noncomputable def alpha (j : ℕ) : ℝ := Real.arctan (1 / Real.sqrt j)

/-- `phi k = sum_{j=1}^{k-1} alpha j`: the argument of the `k`-th point of the outer discrete
Theodorus spiral, with `phi 1 = 0`. -/
noncomputable def phi (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 (k - 1), alpha j

/-- The argument of the `k`-th point of the inner discrete Theodorus spiral: the mirror image of
the outer point `z(k)` in the line through `0` and `z(k+1)`, so `phiHat k = 2 * phi (k+1) - phi k`. -/
noncomputable def phiHat (k : ℕ) : ℝ := 2 * phi (k + 1) - phi k

/-- `b n = A295339(n)`: the least `k` for the inner discrete Theodorus spiral to complete `n`
revolutions, written as `-1` plus the first `k >= 1` with `floor (phiHat k / (2 Pi)) = n`, which is
the formula the entry states. -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ⌊phiHat k / (2 * Real.pi)⌋ = (n : ℤ)} - 1

/-- `bp n = A072895(n)`: the least `k` for the outer Theodorus spiral to complete `n` revolutions,
with `bp 0 = 0` by convention. -/
noncomputable def bp : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {k : ℕ | 0 < k ∧ 2 * Real.pi * (n + 1) < phi (k + 1)}

/-- A296179: the number of points of the inner discrete Theodorus spiral on sheet `S_n`, that is
`a n = b n - b (n-1)` with `b 0 = 0`. -/
noncomputable def a (n : ℕ) : ℕ := b n - b (n - 1)

/-- A295338: the number of points of the outer discrete Theodorus spiral on sheet `S_n`, that is
`aOuter n = bp n - bp (n-1)` with `bp 0 = 0`. -/
noncomputable def aOuter (n : ℕ) : ℕ := bp n - bp (n - 1)

/-- Conjecture of A296179 (Wolfdieter Lang): the inner and the outer discrete Theodorus spiral have
the same number of points on every sheet `S_n` with `n >= 2`. Equivalently `b n + 2 = bp n` for
`n >= 1`, the conjecture stated in A295339.

Nothing is simplified here; this is `a(n) = A295338(n)` for `n >= 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → a n = aOuter n := by
  sorry

end OMA.S_oeis_a296179
