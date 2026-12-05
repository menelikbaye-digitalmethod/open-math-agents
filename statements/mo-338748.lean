import Mathlib

/-!
# The crossing number of the inversion permutation mod p

Source: https://mathoverflow.net/questions/338748
Credit: @jarrettbranch

For a permutation `σ ∈ S_n`, `cr(σ)` is the number of pairs `{i, j}` with `i < j ≤ σ(i) < σ(j)` or
`σ(i) < σ(j) < i < j`. The conjecture: *Let p > 5 be a prime. ... For the permutation
σ_p ∈ S_{p-1} with σ_p(k) = k̄ (k = 1, …, p-1), we have cr(σ_p) ≢ 0 (mod p).* (Here `k̄` is the
inverse of `k` mod `p` in `{1, …, p-1}`; verified for `5 < p < 4000`.)

Conventions:
* The permutation acts on `{1, …, p-1}`; `σ_p(k)` is `((k : ZMod p)⁻¹).val`.
* Each pair `{i, j}` is counted once, as `i < j`.
-/

namespace OMA.S_mo_338748

/-- `σ_p(k)`: the inverse of `k` modulo `p`, as a number in `{1, …, p-1}` when `p ∤ k`. -/
def inv (p k : ℕ) : ℕ := ((k : ZMod p)⁻¹).val

/-- The crossing number `cr(σ_p)`. -/
def cr (p : ℕ) : ℕ :=
  ((Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter fun ij =>
    ij.1 < ij.2 ∧ ((ij.2 ≤ inv p ij.1 ∧ inv p ij.1 < inv p ij.2) ∨
      (inv p ij.1 < inv p ij.2 ∧ inv p ij.2 < ij.1))).card

/-- The conjecture of mo-338748. -/
theorem main : ∀ p : ℕ, p.Prime → 5 < p → ¬ p ∣ cr p := by
  sorry

end OMA.S_mo_338748
