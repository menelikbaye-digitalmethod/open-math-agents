import Mathlib

/-!
# Generalization of Pompeiu's theorem

Source: https://mathoverflow.net/questions/408119
Credit: @yhay81

The question states the following generalization of Pompeiu's theorem (the case `n = 3`,
`k = 1`). Let `n` be odd and let `A_1 A_2 … A_n` be a regular polygon inscribed in a circle `ω`.
Let `X` be any point of the arc `A_1 A_n` of `ω` (the arc that contains no other vertex). Then
for each odd `k = 1, 3, …, n - 2`
`|XA_1|^k - |XA_2|^k + |XA_3|^k - … + |XA_n|^k = 0`.

The plane is `ℂ`. The circle has center `c` and radius `r > 0`, and the vertices are
`A_j = c + r e^{i (α + ε 2πj/n)}` for `j = 1, …, n`; the angle `α` is arbitrary and the sign
`ε = ±1` allows either orientation of the labelling, so this is every regular (convex) `n`-gon
inscribed in a circle with its vertices labelled in order around the circle. The vertex `A_n`
is at the angle `α` and `A_1` at `α + ε 2π/n`, so the points of the arc `A_1 A_n` are
`X = c + r e^{i (α + ε t)}` with `0 ≤ t ≤ 2π/n`.

Not stated here: Remark 2 of the source (the even case), which the source attributes to a
published result, and the request for references.
-/

namespace OMA.S_mo_408119

open Complex

/-- The vertex `A_j` of the regular `n`-gon with center `c`, radius `r`, starting angle `α` and
orientation `ε`. -/
noncomputable def vertex (n : ℕ) (c : ℂ) (r α ε : ℝ) (j : ℕ) : ℂ :=
  c + r * exp (I * (α + ε * (2 * Real.pi * j / n)))

/-- For odd `n`, odd `k ≤ n - 2` and `X` on the arc `A_1 A_n`, the alternating sum of the `k`-th
powers of the distances from `X` to the vertices vanishes. -/
theorem main :
    ∀ (n : ℕ), Odd n → ∀ (c : ℂ) (r α ε : ℝ), 0 < r → (ε = 1 ∨ ε = -1) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 2 * Real.pi / n →
        ∀ k : ℕ, Odd k → k ≤ n - 2 →
          ∑ j ∈ Finset.Icc 1 n,
              (-1 : ℝ) ^ (j + 1) * dist (c + r * exp (I * (α + ε * t))) (vertex n c r α ε j) ^ k
            = 0 := by
  sorry

end OMA.S_mo_408119
