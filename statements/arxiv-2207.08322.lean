import Mathlib

/-!
# Number of matrices in GL₂(ℤ/ℓℤ) with a given trace

Source: https://arxiv.org/abs/2207.08322 (Alina Carmen Cojocaru, McKinley Meyer, *Non-CM elliptic
curves with infinitely many almost prime Frobenius traces*, Lemma class-tr-0-sizes, formula
matrix-count-mod-ell-without-hat; the set C(m, α) is defined just before Proposition cheb-LaOd-Jm)

> $\cal{C}(m_2, \alpha) := \left\{ M_2 \in \GL_2(\Z/m_2 \Z): \tr M_2 = \alpha \: (\mod m_2) \right\}.$
>
> Lemma. Let $\ell$ be an odd prime and let $\alpha \in \Z$. Then
> $\#\cal{C}(\ell,\alpha) = \ell^3 - \ell^2 - \ell$ if $\alpha \not\equiv 0 \: (\mod \ell)$, and
> $\#\cal{C}(\ell,\alpha) = \ell^3 - \ell^2$ if $\alpha \equiv 0 \: (\mod \ell)$; [...]

What is stated: the first formula of the lemma (the count of `C(ℓ, α)`, both cases), for every
odd prime `ℓ` and every integer `α`. The other three formulas of the lemma (for `C(ℓ², α)` and
for the projective classes) are not stated here.

Conventions: `GL₂(ℤ/ℓℤ)` is `Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)`; the trace of `M` is
`Matrix.trace` of the underlying matrix; `tr M = α (mod ℓ)` is equality in `ZMod ℓ` with the cast
of `α`; `α ≡ 0 (mod ℓ)` is `(ℓ : ℤ) ∣ α`. The cardinality is `Nat.card` of the subtype, cast to
`ℤ` so that the right-hand sides are ordinary integer expressions. Odd prime: `ℓ.Prime` and
`ℓ ≠ 2`.
-/

namespace OMA.S_arxiv_2207_08322

theorem main : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ∀ α : ℤ,
    (¬ (ℓ : ℤ) ∣ α →
      (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (α : ZMod ℓ)} : ℤ)
        = (ℓ : ℤ) ^ 3 - (ℓ : ℤ) ^ 2 - ℓ) ∧
    ((ℓ : ℤ) ∣ α →
      (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (α : ZMod ℓ)} : ℤ)
        = (ℓ : ℤ) ^ 3 - (ℓ : ℤ) ^ 2) := by
  sorry

end OMA.S_arxiv_2207_08322
