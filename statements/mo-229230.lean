import Mathlib

/-!
# Generalization of the Bollobas theorem in extremal set theory

Source: https://mathoverflow.net/questions/229230

Let `A_0, ..., A_{n-1}` and `B_0, ..., B_{n-1}` be sequences of subsets of `{0, ..., r - 1}`
such that for each `i`, setting `J_i = {i, i + 1, ..., i + t} (mod n)` with `|J_i| = t + 1`
(i.e. `t + 1 ≤ n`), we have `A_i ∩ B_j = ∅ ↔ j ∈ J_i`. Then

`∑_{i=0}^{n-1} binom(|A_i| + |B_i|, |A_i|)^{-1} ≤ t + 1`.
-/

namespace OMA.S_mo_229230

/-- **MathOverflow #229230**: Cyclic `t`-interval generalization of Bollobas's two-families
theorem. If `A_0, ..., A_{n-1}` and `B_0, ..., B_{n-1}` are subsets of `Fin r` with `t + 1 ≤ n`
and `Disjoint (A i) (B j) ↔ ∃ k ≤ t, j.1 = (i.1 + k) % n`, then
`∑ i : Fin n, (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)⁻¹ ≤ (t + 1 : ℝ)`. -/
theorem main :
    ∀ (r n t : ℕ), t + 1 ≤ n →
      ∀ (A B : Fin n → Finset (Fin r)),
        (∀ i j : Fin n, Disjoint (A i) (B j) ↔
          ∃ k : ℕ, k ≤ t ∧ j.1 = (i.1 + k) % n) →
        ∑ i : Fin n, ((Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)⁻¹) ≤
          (t + 1 : ℝ) := by
  sorry

end OMA.S_mo_229230
