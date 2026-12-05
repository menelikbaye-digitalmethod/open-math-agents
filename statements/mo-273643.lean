import Mathlib

/-!
# A zero submatrix from sparse rows

For the binary matrices in the question, any chosen set of m rows has at
least N - md common zero columns if each row contains at most d ones. This
provides a general lower bound for the number of zero columns available for
any prescribed set of rows.

Source: https://mathoverflow.net/questions/273643
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_273643

theorem main : ∀ M N d : ℕ, ∀ A : Fin M → Fin N → Bool,
    (∀ i, ((Finset.univ : Finset (Fin N)).filter (fun j => A i j = true)).card ≤ d) →
    ∀ rows : Finset (Fin M), ∃ cols : Finset (Fin N),
      N - rows.card * d ≤ cols.card ∧
      ∀ i ∈ rows, ∀ j ∈ cols, A i j = false := by sorry

end OMA.S_mo_273643