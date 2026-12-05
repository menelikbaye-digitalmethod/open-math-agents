import Mathlib

/-!
# For a nilpotent matrix A, are the cardinalities of sets: 1) B: commute with A, 2) B: anticommute with A, 3) B: q-commute with A — the same?

Source: https://mathoverflow.net/questions/405126
Credit: @faddat

The question (Question 1, which is also the question of the title): Let us work over finite
fields `F_{p^k}`. Consider a nilpotent matrix `A`, consider the set of all matrices `B`, such that
`AB - qBA = 0`, then cardinality of that set does not depend on `q ∈ F`, `q ≠ 0`, is it true?
So in particular for `A` being a nilpotent, commute with `A` and anticommute with `A` both have
the same cardinality.

Formalisation choices.

* `F` is an arbitrary finite field (`[Field F] [Finite F]`), `n` is an arbitrary natural number
  and `A` is an `n × n` matrix over `F` which is nilpotent (`IsNilpotent A`, i.e. `A ^ k = 0` for
  some `k`).
* For `q : F` the set in question is `{B | A * B = q • (B * A)}`, the `n × n` matrices `B` over
  `F` with `AB - qBA = 0`; its cardinality is `Nat.card` of the corresponding subtype (a finite
  set, since `F` is finite).
* Independence of `q ≠ 0` is stated as: for any two nonzero `q, q' : F` the two cardinalities
  agree.  Taking `q = 1`, `q' = -1` gives the commuting versus anticommuting case of the title.

Questions 2 and 3 of the post (the same with `B` restricted to nilpotent matrices, or to
`B ^ k = 0`) are separate follow-up questions and are not formalised here.
-/

namespace OMA.S_mo_405126

/-- For a nilpotent square matrix `A` over a finite field, the number of matrices `B` with
`AB = qBA` is the same for all nonzero `q`. -/
theorem main : ∀ (F : Type) [Field F] [Finite F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    IsNilpotent A → ∀ q q' : F, q ≠ 0 → q' ≠ 0 →
      Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = q • (B * A)} =
        Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = q' • (B * A)} := by
  sorry

end OMA.S_mo_405126
