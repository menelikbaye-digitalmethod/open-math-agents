import Mathlib

/-!
# On automorphism group

Source: MathOverflow question 356122, "On automorphism group"
(https://mathoverflow.net/questions/356122), not formalized upstream.
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

## The question

Quoted from the source:

> Let `p` be a prime number, and let `F_p` be a finite field of order `p`. Let `U_n` denote the
> unitriangular group of `n × n` upper triangular matrices with ones on the diagonal, over `F_p`.
> Are there groups such as their automorphism group is `U_n`? Any example or reference will be
> helpful.

So the question asks whether there is a group `G` with `Aut(G) ≅ U_n(F_p)`. The thread has no
answer; a comment records `U_3(F_2) ≅ D_8 ≅ Aut(D_8)`.

## How it is read here

The question fixes `p` and `n`, so the answer depends on the pair. The statement below settles
the case `n = 2` for every prime `p`, which shows that the answer is "yes for some pairs, no for
others", and that the universal reading ("every `U_n(F_p)` is an automorphism group") is false:

* `p = 2`: there IS a group `G` with `Aut(G) ≅ U_2(F_2)` (for example `G = Z/3`);
* `p` odd: there is NO group `G`, finite or infinite, with `Aut(G) ≅ U_2(F_p)`.

The cases `n ≥ 3` (for example `U_3(F_2) ≅ Aut(D_8)`, and whether `U_n(F_p)` occurs for odd `p`
and `n ≥ 3`) are NOT covered by this statement.

## How every notion is read

* `F_p` is `ZMod p`, with `p` a prime (`p.Prime`).
* `U n p` is the set of `n × n` matrices over `ZMod p` whose entries on and below the diagonal
  agree with the identity matrix (zeros below the diagonal, ones on it), with matrix
  multiplication. It is given as a `Submonoid` of the matrix monoid; it is a group, but only its
  multiplication is needed to state an isomorphism.
* `Aut(G)` is `MulAut G`, the group of multiplicative automorphisms of `G` under composition.
* "`Aut(G) ≅ U_n(F_p)`" is `Nonempty (MulAut G ≃* U n p)`, a multiplicative isomorphism.
* "Some group `G`" ranges over all groups `G : Type` (no finiteness assumption), so the negative
  half excludes infinite groups as well.
-/

namespace OMA.S_mo_356122

/-- The unitriangular group `U_n(F_p)`: the `n × n` matrices over `ZMod p` that agree with the
identity matrix on and below the diagonal (zeros below the diagonal, ones on it), under matrix
multiplication. It is presented as a `Submonoid` of the matrix monoid. -/
def U (n p : ℕ) : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)) where
  carrier := {M | ∀ i j, j ≤ i → M i j = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := by
    intro M N hM hN i j hij
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hM i i le_rfl, hN i j hij]
      simp
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hM i k h.le]
        simp [hk.symm]
      · rw [hN k j (hij.trans h.le)]
        simp [(hij.trans_lt h).ne']
    · simp

/-- `U_2(F_2)` is the automorphism group of some group, and for every odd prime `p` the group
`U_2(F_p)` is not the automorphism group of any group. -/
theorem main : (∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* U 2 2)) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ ∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* U 2 p) := by
  sorry

end OMA.S_mo_356122
