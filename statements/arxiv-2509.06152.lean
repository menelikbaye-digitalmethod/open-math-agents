import Mathlib

/-!
# Two Gamma function identities used for cubic Hecke L-functions

Source: https://arxiv.org/abs/2509.06152 (Mohammad H. Hamdar, Hecke L-functions Away From The
Central Line, Remark 2.5, and the computation of the constants C′_{1/3} and D′_z in Section 4,
proof of Theorem 4.9 (Constants))

> Note that in Proposition 2.3 and Lemma 2.4 we are using the fact that the gamma factor γ(s, χ_q)
> of L(s, χ_q) is given by (see section 5.10 in [IwK])
>   γ(s, χ_q) = π^{−s} Γ(s/2) Γ((s+1)/2) = 2√π (2π)^{−s} Γ(s),
> where the last equality follows from the duplication formula for Γ(s).

> In addition using the reflection formula Γ(2/3)Γ(1/3) = 2π/√3, we get that the constant equals [...]

What is stated: (1) the identity π^{−s} Γ(s/2) Γ((s+1)/2) = 2√π (2π)^{−s} Γ(s) of Remark 2.5, for
every complex s; (2) the value Γ(2/3)Γ(1/3) = 2π/√3 used in Section 4.

Conventions: Γ is `Complex.Gamma` in (1) and `Real.Gamma` in (2); complex powers are `cpow` with
the principal branch (the bases π and 2π are positive reals). Mathlib sets Γ(−n) = 0 at the poles
n = 0, 1, 2, …; at s = −n both sides of (1) are 0 (one of Γ(s/2), Γ((s+1)/2) has a pole), so (1)
for all s is the identity of meromorphic functions of the source.
-/

namespace OMA.S_arxiv_2509_06152

theorem main :
    (∀ s : ℂ, (Real.pi : ℂ) ^ (-s) * Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2) =
      2 * (Real.sqrt Real.pi : ℂ) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s) ∧
    Real.Gamma (2 / 3) * Real.Gamma (1 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  sorry

end OMA.S_arxiv_2509_06152
