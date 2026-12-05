import Mathlib

/-!
# A transformation of Ramanujan/Chudnovsky-type series

Source: https://mathoverflow.net/questions/338826

Credit: Sudharsan Rajendiran

The asker (Part 1 of a question generalizing Ramanujan's and the Chudnovskys' `1/π` formulas)
asks whether, for any `A, B, C` and any `r` with `C (C + 4r) > 0`, whenever the series
converge,
`C^(-3/2) ∑ₖ C(2k,k) C(pk,k) C(2pk,pk) (pA k + B) / C^(pk)
  = (C + 4r)^(-3/2) ∑ₖ C(2k,k) (∑ⱼ r^(k-pj) C(k,pj) C(2j,j) C(pj,j)) (A k + B - D r) / (C + 4r)^k`
with `D = (2A - 4B)/C`. The examples given are `p = 2` (Ramanujan) and `p = 3` (Chudnovsky);
the asker asks whether the answer is yes. We state the affirmative answer for every positive
integer `p`.

Formalization conventions.
* All quantities are real. Since `C` and `C + 4r` have the same sign, the identity is
  equivalent to `L · ((C + 4r)/C)^(3/2) = R`, where `L` and `R` are the sums of the two series
  without the prefactors (for `C < 0` both principal powers `C^(3/2)` and `(C+4r)^(3/2)` carry
  the same factor `-i`). This form avoids complex powers.
* Convergence of a series means convergence of its partial sums `∑_{k < n}`; the inner sum runs
  over `j ≤ k` (terms with `pj > k` vanish since `C(k, pj) = 0`).
-/

namespace OMA.S_mo_338826

open Filter Topology

/-- The `k`-th term of the left-hand series (without the prefactor `C^(-3/2)`). -/
noncomputable def lhsTerm (p : ℕ) (A B C : ℝ) (k : ℕ) : ℝ :=
  ((Nat.choose (2 * k) k * Nat.choose (p * k) k * Nat.choose (2 * p * k) (p * k) : ℕ) : ℝ) *
    (p * A * k + B) / C ^ (p * k)

/-- The `k`-th term of the right-hand series (without the prefactor `(C + 4r)^(-3/2)`). -/
noncomputable def rhsTerm (p : ℕ) (A B C r : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) *
    (∑ j ∈ Finset.range (k + 1),
      r ^ (k - p * j) * ((Nat.choose k (p * j) * Nat.choose (2 * j) j * Nat.choose (p * j) j : ℕ) : ℝ)) *
    (A * k + B - (2 * A - 4 * B) / C * r) / (C + 4 * r) ^ k

theorem main : ∀ (p : ℕ), 1 ≤ p → ∀ (A B C r : ℝ), 0 < C * (C + 4 * r) →
    ∀ L R : ℝ,
      Tendsto (fun n => ∑ k ∈ Finset.range n, lhsTerm p A B C k) atTop (𝓝 L) →
      Tendsto (fun n => ∑ k ∈ Finset.range n, rhsTerm p A B C r k) atTop (𝓝 R) →
      L * ((C + 4 * r) / C) ^ ((3 : ℝ) / 2) = R := by
  sorry

end OMA.S_mo_338826
