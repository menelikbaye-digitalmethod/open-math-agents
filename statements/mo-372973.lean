import Mathlib

/-!
# Occurrence of binary words in divisibility patterns

Source: https://mathoverflow.net/questions/372973
Credit: @yhay81

For `n ≥ 1` let `d_n` colour a positive integer `x` with `1` when `x ∣ n` and with `0`
otherwise. A binary word `w = w(0) ⋯ w(m-1)` occurs in `d_n` when there is `k ≥ 1` with
`d_n(k + i) = w(i)` for all `0 ≤ i < m`, and `N(w)` is the least `n ≥ 1` for which `w` occurs
in `d_n`. The question asks for the growth rate of `max {N(w) | w ∈ {0,1}^m}` in `m`.

In the comments two values of the start of this sequence were proposed:
`1, 3, 6, 20, 168, 990, 3960, …` and `1, 3, 20, 168, 660, 3960, …`. The second one is stated
here: for `m = 1, …, 6` the maximum of `N(w)` over the words of length `m` is
`1, 3, 20, 168, 660, 3960`.

Not stated here: the asymptotic growth rate of the maximum and of the average of `N(w)`, which
the question asks for and leaves open. Words are written as functions `Fin m → Bool`, with
`true` for the colour `1`.
-/

namespace OMA.S_mo_372973

/-- The word `w` occurs in `d_n`: some `k ≥ 1` has `k + i ∣ n ↔ w i = 1` for all `i < m`. -/
def Occurs {m : ℕ} (w : Fin m → Bool) (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ i : Fin m, (k + (i : ℕ) ∣ n ↔ w i = true)

/-- `N(w)`: the least `n ≥ 1` such that `w` occurs in `d_n`. -/
noncomputable def N {m : ℕ} (w : Fin m → Bool) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ Occurs w n}

/-- `max {N(w) | w ∈ {0,1}^m}`. -/
noncomputable def maxN (m : ℕ) : ℕ :=
  Finset.univ.sup fun w : Fin m → Bool => N w

/-- The sequence `max_{|w| = m} N(w)` starts `1, 3, 20, 168, 660, 3960`. -/
theorem main :
    maxN 1 = 1 ∧ maxN 2 = 3 ∧ maxN 3 = 20 ∧ maxN 4 = 168 ∧ maxN 5 = 660 ∧ maxN 6 = 3960 := by
  sorry

end OMA.S_mo_372973
