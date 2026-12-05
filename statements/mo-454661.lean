import Mathlib

/-!
# Subgroups of the symmetric group and binary relations

Source: https://mathoverflow.net/questions/454661
Credit: @yhay81

The motivation of the question asks: for a subgroup `H` of the symmetric group `S_n`, is there
a binary relation `∼` on `{1, ..., n}` such that a permutation `f` lies in `H` exactly when it
preserves `∼` (that is, `x ∼ y` implies `f x ∼ f y` for all `x, y`)? The question states that
this has a negative answer, by a direct argument: any relation on `{1, 2, 3, 4}` preserved by the
two permutations `(1 2 3)` and `(1 2)(3 4)` is preserved by every element of `S_4`, so the
subgroup `⟨(1 2 3), (1 2)(3 4)⟩ < S_4` is not the set of permutations preserving a relation.

Both claims are stated here, with `{1, 2, 3, 4}` written as `Fin 4 = {0, 1, 2, 3}`, so `(1 2 3)`
is `Equiv.swap 0 2 * Equiv.swap 0 1` (sending `0 ↦ 1 ↦ 2 ↦ 0`) and `(1 2)(3 4)` is
`Equiv.swap 0 1 * Equiv.swap 2 3`:

1. every relation on `Fin 4` preserved by these two permutations is preserved by every
   permutation of `Fin 4`;
2. it is not true that for every `n` and every subgroup `H` of `Equiv.Perm (Fin n)` there is a
   relation whose preserving permutations are exactly the elements of `H`.

Not stated here: the side remark that there are no counterexamples among the subgroups of `S_2`
and `S_3`, and the question actually asked after the motivation (information on the number of
subgroups of `S_n` for small `n`).
-/

namespace OMA.S_mo_454661

theorem main :
    (∀ R : Fin 4 → Fin 4 → Prop,
      (∀ x y, R x y →
        R ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) x)
          ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) y)) →
      (∀ x y, R x y →
        R ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x)
          ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) y)) →
      ∀ f : Equiv.Perm (Fin 4), ∀ x y, R x y → R (f x) (f y)) ∧
    ¬ ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))),
      ∃ R : Fin n → Fin n → Prop,
        ∀ f : Equiv.Perm (Fin n), f ∈ H ↔ ∀ x y, R x y → R (f x) (f y) := by
  sorry

end OMA.S_mo_454661
