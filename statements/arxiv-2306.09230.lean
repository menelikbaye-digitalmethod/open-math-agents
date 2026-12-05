import Mathlib

/-!
# Vanishing of the dual Deligne dimension formulas Y_k^* in the exceptional series

Source: https://arxiv.org/abs/2306.09230 (Kimyeong Lee, Kaiwen Sun, Haowu Wang,
*On intermediate Lie algebra E_{7+1/2}*, Section 5.2, the remark after the dimension formula
for nθ + w_6, about the Landsberg–Manivel formula for dim Y_k)

> The dimension of Y_k = kθ representations for the Deligne-Cvitanović exceptional series
> including E_{7+1/2} was given by Landsberg-Manivel in [LM02] (up to a negative sign) as
> dim Y_k = − ((2k−1)λ−6) / (k! λ^k (λ+6)) ∏_{i=1}^k ((i−1)λ−4)((i−2)λ−5)((i−2)λ−6) /
> ((iλ−1)((i−1)λ−2)),
> where λ = −6/h^∨. It was noticed in [Cohen] that the map λ^* = 1−λ always induce another
> Deligne dimension formula. Denote the representation induced from Y_k by such map as Y_k^*.
> Then for e.g. g = F_4, E_6, E_7, E_{7+1/2}, E_8, we compute the Y_5^* representation as
> 0, 1, 0, −57, −248. In the same spirit, the Y_6^* representation are 0, 0, 0, 0, −1. Even
> higher Y_k^* representations always vanish. In comparison, Y_3^* of G_2 is its fundamental
> representation 7 and Y_4^* of F_4 is its fundamental representation 26.

What is stated: the computational claims of this passage, for the displayed formula. Writing
Y(λ, k) for the right-hand side of the display (an element of ℚ) and Y_k^*(g) := Y(1 − λ, k)
with λ = −6/h^∨(g): the values of Y_5^* and Y_6^* for F_4, E_6, E_7, E_{7+1/2}, E_8 are as listed,
Y_k^* = 0 for every k ≥ 7 for each of these five algebras ("even higher Y_k^* always vanish"),
Y_3^*(G_2) = 7 and Y_4^*(F_4) = 26. Representation-theoretic interpretation is not formalized;
only the values of the displayed rational expression are.

Conventions: the dual Coxeter numbers are the standard ones h^∨(G_2) = 4, h^∨(F_4) = 9,
h^∨(E_6) = 12, h^∨(E_7) = 18, h^∨(E_8) = 30, and h^∨(E_{7+1/2}) = 24 as in the paper. The product
∏_{i=1}^k is over `Finset.Icc 1 k` (empty for k = 0); all arithmetic is in ℚ (no denominator
vanishes for the parameters used; Lean's x / 0 = 0 plays no role).
-/

namespace OMA.S_arxiv_2306_09230

open Finset

/-- The displayed Landsberg–Manivel expression `dim Y_k` as a function of `λ` and `k`. -/
def dimY (l : ℚ) (k : ℕ) : ℚ :=
  -((2 * (k : ℚ) - 1) * l - 6) / ((k.factorial : ℚ) * l ^ k * (l + 6)) *
    ∏ i ∈ Icc 1 k,
      (((i : ℚ) - 1) * l - 4) * (((i : ℚ) - 2) * l - 5) * (((i : ℚ) - 2) * l - 6) /
        (((i : ℚ) * l - 1) * (((i : ℚ) - 1) * l - 2))

/-- `Y_k^*` for the algebra with dual Coxeter number `h`: the formula at `λ^* = 1 − λ`,
`λ = −6/h`. -/
def dimYstar (h : ℚ) (k : ℕ) : ℚ := dimY (1 - (-6 / h)) k

theorem main :
    (dimYstar 9 5 = 0 ∧ dimYstar 12 5 = 1 ∧ dimYstar 18 5 = 0 ∧ dimYstar 24 5 = -57 ∧
      dimYstar 30 5 = -248) ∧
    (dimYstar 9 6 = 0 ∧ dimYstar 12 6 = 0 ∧ dimYstar 18 6 = 0 ∧ dimYstar 24 6 = 0 ∧
      dimYstar 30 6 = -1) ∧
    (∀ k : ℕ, 7 ≤ k →
      dimYstar 9 k = 0 ∧ dimYstar 12 k = 0 ∧ dimYstar 18 k = 0 ∧ dimYstar 24 k = 0 ∧
        dimYstar 30 k = 0) ∧
    dimYstar 4 3 = 7 ∧ dimYstar 9 4 = 26 := by
  sorry

end OMA.S_arxiv_2306_09230
