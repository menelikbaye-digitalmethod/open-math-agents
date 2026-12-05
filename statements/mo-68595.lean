import Mathlib

/-!
# MathOverflow 68595: Generalization of Tamarkin's ARO 1993, final round, problem 10/8: part II

Source: https://mathoverflow.net/questions/68595
Credit: @YevhenDiachenko0

For a prime `p`, `F_p` sends a sequence `g` indexed by the integers to the sequence of arithmetic
means of its `p`-windows, `(F_p g)(n) = (g(n) + g(n+1) + ... + g(n+p-1)) / p`. For `l` in `{0, ..., p}`
an integer sequence `f` is `l`-average-integral if `F_p^k f` is integer valued for every `k` in
`{0, ..., l}`. The question states the conjecture that then the pointwise `p`-th power `f^p` is also
`l`-average-integral, and asks whether there are counterexamples (with `l = p` or smaller `l`).
`main` is the conjecture, for all primes `p` and all `l ≤ p`. Conventions: the averages are computed
in the rationals (the question uses real sequences, which gives the same integrality condition);
`F_p^k` is the `k`-fold iterate `(avg p)^[k]`; integer valued at `n` means equal to the cast of an integer.
-/

namespace OMA.S_mo_68595

/-- The operator `F_p`: the sequence of arithmetic means of the `p`-windows. -/
noncomputable def avg (p : ℕ) (g : ℤ → ℚ) : ℤ → ℚ :=
  fun n => (∑ i ∈ Finset.range p, g (n + i)) / p

/-- `f` is `l`-average-integral: `F_p^k f` is integer valued for all `k ≤ l`. -/
def AvgIntegral (p l : ℕ) (f : ℤ → ℤ) : Prop :=
  ∀ k ≤ l, ∀ n : ℤ, ∃ z : ℤ, (avg p)^[k] (fun m => (f m : ℚ)) n = z

theorem main : ∀ p : ℕ, p.Prime → ∀ l ≤ p, ∀ f : ℤ → ℤ,
    AvgIntegral p l f → AvgIntegral p l (fun n => f n ^ p) := by
  sorry

end OMA.S_mo_68595
