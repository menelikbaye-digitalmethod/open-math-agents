import Mathlib

/-!
# About the operator $(x\mathrm{I})^n$ where $\mathrm{I}$ is integration

Source: https://mathoverflow.net/questions/488458
Credit: @bry789123-star

The post starts from Scherk's formula (1823), its formula (1):
`(x D)^n = ∑_{k=0}^{n} S(n,k) x^k D^k`, where `S(n,k)` are the Stirling numbers of the
second kind and `D = d/dx` is the derivative operator.  This is that formula, as an
identity of operators applied to an arbitrary smooth function `f : ℝ → ℝ`: the `n`-fold
iterate of `g ↦ (t ↦ t * g'(t))` applied to `f` equals `∑ S(n,k) x^k f^{(k)}(x)`.
The post's own question (the analogue with integration in place of differentiation,
its formula (2)) is not what is stated here.
-/

namespace OMA.S_mo_488458

theorem main : ∀ (f : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → ∀ (n : ℕ) (x : ℝ),
    ((fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f) x =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x := by
  sorry

end OMA.S_mo_488458
