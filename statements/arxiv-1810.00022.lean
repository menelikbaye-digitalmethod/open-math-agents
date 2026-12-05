import Mathlib

/-!
# No subgroup strictly between Γ₀(ℓ) and SL₂(ℤ)

Source: https://arxiv.org/abs/1810.00022 (Salim Ali Altuğ, Yilei Chen, Hard isogeny problems over
RSA moduli and groups with infeasible inversion, Lemma 5.2 in Section 5, Cryptanalysis; numbering
as in the arXiv TeX source)

> Let $\ell$ be a prime. If $H\leq \Gamma$ is such that $\Gamma_0(\ell)\leq H\leq \Gamma$, then
> either $H=\Gamma_0(\ell)$ or $H=\Gamma$.

Here the paper sets $\Gamma := \mathrm{SL}_2(\mathbb{Z})$ and $\Gamma_0(\ell)$ is the congruence
subgroup of matrices $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$
with $c \equiv 0 \pmod{\ell}$.

What is stated: the lemma exactly, i.e. for every prime `ℓ` the congruence subgroup `Γ₀(ℓ)` is a
maximal subgroup of `SL₂(ℤ)` (every subgroup containing it is `Γ₀(ℓ)` or all of `SL₂(ℤ)`).

Conventions: `Γ = Matrix.SpecialLinearGroup (Fin 2) ℤ`; `Γ₀(ℓ)` is Mathlib's
`CongruenceSubgroup.Gamma0 ℓ`, the subgroup of `g` with `(g 1 0 : ZMod ℓ) = 0` (lower-left entry
divisible by `ℓ`); `H = Γ` is written `H = ⊤`; `ℓ.Prime` is `Nat.Prime ℓ`.
-/

namespace OMA.S_arxiv_1810_00022

theorem main :
    ∀ ℓ : ℕ, ℓ.Prime → ∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ),
      CongruenceSubgroup.Gamma0 ℓ ≤ H → H = CongruenceSubgroup.Gamma0 ℓ ∨ H = ⊤ := by
  sorry

end OMA.S_arxiv_1810_00022
