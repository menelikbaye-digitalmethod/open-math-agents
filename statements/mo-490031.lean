import Mathlib

/-!
# Number of generators of an ideal with an embedded maximal prime

Source: https://mathoverflow.net/questions/490031

Let `A = ℂ⟦t₁, …, t_d⟧` with maximal ideal `𝔪`, and let `I` be an ideal of `A` such that
`Spec(A/I) - {𝔪}` is an integral scheme and `𝔪` is an associated prime of `I`.
Question: does this imply `dim_ℂ I/𝔪I ≥ d`, that is, that `I` needs at least `d`
generators?

Encoding of the hypotheses, with `P = √I`:
* `Spec(A/I) - {𝔪}` is nonempty and irreducible, with generic point `P`: `P` is prime and
  `P ≠ 𝔪`;
* `Spec(A/I) - {𝔪}` is reduced: for every prime `Q ⊇ I` with `Q ≠ 𝔪`, the local ring
  `(A/I)_Q` is reduced. Equivalently, `I_Q = P_Q`, i.e. every `x ∈ P` satisfies `s * x ∈ I`
  for some `s ∉ Q`;
* `𝔪` is an associated prime of `A/I`.

By Nakayama's lemma, `dim_ℂ I/𝔪I` is the minimal number of generators of `I`, which is
`Submodule.spanFinrank I`. The statement asserts the affirmative answer.
-/

namespace OMA.S_mo_490031

theorem main : ∀ (d : ℕ) (I : Ideal (MvPowerSeries (Fin d) ℂ)),
    I.radical.IsPrime →
    I.radical ≠ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) ℂ) →
    (∀ Q : Ideal (MvPowerSeries (Fin d) ℂ), Q.IsPrime → I ≤ Q →
      Q ≠ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) ℂ) →
      ∀ x ∈ I.radical, ∃ s ∉ Q, s * x ∈ I) →
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) ℂ) ∈
      associatedPrimes (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ ⧸ I) →
    d ≤ I.spanFinrank := by
  sorry

end OMA.S_mo_490031
