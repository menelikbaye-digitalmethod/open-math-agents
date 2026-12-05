import Mathlib

/-!
# Roots of `3x² + 1` in a finite field of odd order

Source: https://arxiv.org/abs/2209.04910, the Lemma labelled `lem1:equation` (Alexander A.
Davydov, Stefano Marcugini and Fernanda Pambianco, "Orbits of the class O6 of lines external
with respect to the twisted cubic in PG(3,q)")

In `F_q`, `q` odd, the equation `3x² + 1 = 0` has no roots if `q ≡ -1 (mod 3)`, and exactly
2 distinct roots if `q ≡ 1 (mod 3)`.

Conventions: `F_q` is any finite field `F` with `q = Fintype.card F`; "2 distinct roots" is
that the set of roots has exactly 2 elements.

Credit: @yhay81

Not stated: the case `q ≡ 0 (mod 3)`, which the lemma leaves out, and the paper's
classification of the orbits of the class O6.
-/

namespace OMA.S_arxiv_2209_04910

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F % 2 = 1 →
      (Fintype.card F % 3 = 2 → ∀ x : F, 3 * x ^ 2 + 1 ≠ 0) ∧
      (Fintype.card F % 3 = 1 →
        (Finset.univ.filter (fun x : F => 3 * x ^ 2 + 1 = 0)).card = 2) := by
  sorry

end OMA.S_arxiv_2209_04910
