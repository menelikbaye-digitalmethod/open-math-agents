import Mathlib

/-!
# Residues of `ℓ r^n` modulo `2^k` (Lemma 2)

Source: arXiv:2607.06773, Verónica Becher and Simón Lew Deveali, "Normal numbers in sparse Cantor
sets", Lemma 2.

This file formalizes a PROVEN result of the paper (Lemma 2), not the catalogue's open question.
The catalogue sentence is: "This work supports our broader conjecture that given determinism in
one base, normality in all multiplicatively independent bases is prevalent."

Lemma 2 (verbatim). "Let integers k ≥ 1, r ≥ 3 odd and ℓ odd. Among the 2^k numbers
ℓ, ℓr, ℓr^2, ..., ℓr^{2^k − 1} at most δ_2 lie in the same residue class modulo 2^k, where
δ_2 = 2^{ν_2(r^2 − 1) − 1}."

Translation choices:
* `ν_2` is `padicValNat 2`. The hypothesis `r ≥ 3` makes `r` a positive integer, so `r : ℕ`;
  `ℓ` is any odd integer (`ℓ : ℤ`), and the residue class is that of an arbitrary `A : ℤ`.
* "The 2^k numbers ℓ r^n" are indexed by `n ∈ {0, ..., 2^k − 1}` (`Finset.range (2^k)`), and we
  count the exponents `n` with `ℓ r^n ≡ A (mod 2^k)`.
* No truncation occurs in `ν_2(r^2 − 1) − 1`: for odd `r ≥ 3`, `8 ∣ r^2 − 1 ≠ 0`, so
  `ν_2(r^2 − 1) ≥ 3`.
-/

namespace OMA.S_arxiv_2607_06773

/-- Lemma 2 of arXiv:2607.06773. -/
theorem main : ∀ (k r : ℕ) (ℓ A : ℤ), 1 ≤ k → 3 ≤ r → Odd r → Odd ℓ →
    ((Finset.range (2 ^ k)).filter fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k]).card ≤
      2 ^ (padicValNat 2 (r ^ 2 - 1) - 1) := by
  sorry

end OMA.S_arxiv_2607_06773
