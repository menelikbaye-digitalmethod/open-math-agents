import Mathlib

/-!
# Maps of an n-element set that are m-th powers (OEIS A102709)
Question: for `X_n` a set with `n` elements, how many maps `X_n → X_n` are `m`-th powers of
other maps (the size of the image of `f ↦ f^m` on `F(X_n, X_n)`)? Is there a nice formula?
(The question notes this is OEIS A102709.)

Formalized here: the number `|{f^[m] : f : Fin n → Fin n}|` is defined as in the question and the
small values are stated (not the general formula): for `m = 2` it is `1, 3, 12, 100` for
`n = 1, 2, 3, 4`; for `m = 3` it is `1, 4, 19, 116` for `n = 1, 2, 3, 4`.

Source: https://mathoverflow.net/questions/66478
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_66478

/-- The set of `m`-th powers (under composition) of self-maps of an `n`-element set. -/
def powers (n m : ℕ) : Finset (Fin n → Fin n) :=
  (Finset.univ : Finset (Fin n → Fin n)).image (fun f => f^[m])

theorem main : (powers 1 2).card = 1 ∧ (powers 2 2).card = 3 ∧ (powers 3 2).card = 12 ∧
    (powers 4 2).card = 100 ∧
    (powers 1 3).card = 1 ∧ (powers 2 3).card = 4 ∧ (powers 3 3).card = 19 ∧
    (powers 4 3).card = 116 := by sorry

end OMA.S_mo_66478
