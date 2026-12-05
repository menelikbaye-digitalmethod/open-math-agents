import Mathlib

/-!
# A question on vector space over finite field

Source: https://mathoverflow.net/questions/219608
Credit: @faddat

The question: let `F_{2^σ}` be the finite field of `σ`-bit elements and `F_{2^σ}^ℓ` the
`ℓ`-dimensional vector space over it. Let `V` be a set of vectors in `F_{2^σ}^ℓ` such that any `ℓ`
vectors in `V` are linearly independent. The first question asked is:

  Is it possible that `|V| > ℓ`?

The answer is yes, and this is the statement below.

Formalisation choices.
* `F_{2^σ}` is Mathlib's `GaloisField 2 σ` (with `1 ≤ σ`), and `F_{2^σ}^ℓ` is `Fin ℓ → GaloisField 2 σ`.
* `V` is a finite set (`Finset`) of vectors; `any ℓ vectors in V are linearly independent` means
  that every subset `S ⊆ V` with exactly `ℓ` elements is a linearly independent family.
* We assume `2 ≤ ℓ`. The case `ℓ = 1` is degenerate (`any 1 vector is linearly independent` only
  says that the vectors are nonzero, and for `σ = 1`, `ℓ = 1` there is a single nonzero vector, so
  there the answer would be no).
-/

namespace OMA.S_mo_219608

/-- For `ℓ ≥ 2` there is a set of more than `ℓ` vectors of `F_{2^σ}^ℓ`, any `ℓ` of which are
linearly independent. -/
theorem main : ∀ (σ ℓ : ℕ), 1 ≤ σ → 2 ≤ ℓ →
    ∃ V : Finset (Fin ℓ → GaloisField 2 σ), ℓ < V.card ∧
      ∀ S : Finset (Fin ℓ → GaloisField 2 σ), S ⊆ V → S.card = ℓ →
        LinearIndependent (GaloisField 2 σ) (fun v : S => (v : Fin ℓ → GaloisField 2 σ)) := by
  sorry

end OMA.S_mo_219608
