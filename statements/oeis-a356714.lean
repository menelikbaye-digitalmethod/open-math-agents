import Mathlib

/-!
# OEIS A356714: Sums of 4 terms from an interval with pairwise distinct squares

Source: https://oeis.org/A356714
Credit: Sudharsan Rajendiran

A356714(n) is the cardinality of `{a_1+a_2+a_3+a_4 : -floor((n-1)/2) <= a_i <= floor(n/2), a_1^2, ...,
a_4^2 pairwise distinct}`; offset 1. Zhi-Wei Sun (Sep 2022) made two conjectures:
1. Let `A_1, ..., A_n` (`n > 3`) be finite subsets of a field `F` with `|A_i| > 2n` for all `i`.
   Then `{a_1 + ... + a_n : a_i in A_i, a_1^2, ..., a_n^2 pairwise distinct}` has at least
   `min{p(F), |A_1| + ... + |A_n| - n^2 + 1}` elements, where `p(F)` is `+infinity` if `F` has
   characteristic zero and `p` if `F` has prime characteristic `p`.
2. Let `G` be a group with `|G| > 1` and `p(G)` the minimum of the orders of the nonzero elements of
   `G` (`+infinity` if all nonzero elements have infinite order). If `A_1, ..., A_n` (`n > 3`) are
   finite subsets of `G` with `|A_i| > 2n`, then `{a_1 + ... + a_n : a_i in A_i, and there are no
   i < j with a_i = a_j or a_i = -a_j}` has at least `min{p(G), |A_1| + ... + |A_n| - n^2 + 1}`
   elements (the entry writes `p(F)` here, evidently meaning `p(G)`).
Both are stated, as a conjunction.

Conventions: the sets are a family `A : Fin n → Finset _`; choices are `a ∈ Fintype.piFinset A`;
the sizes are compared in `ℕ∞` (with `⊤` for `+infinity`); `|A_1| + ... + |A_n| - n^2 + 1` is
computed in `ℕ`, where no truncation occurs since each `|A_i| > 2n`. In Conjecture 2 the group is
written additively, as in the entry, so we take `G` to be an additive commutative group (the sums
`a_1 + ... + a_n` are order-independent there); the order of `g` is `addOrderOf g`, which is `0` for
elements of infinite order.
-/

namespace OMA.S_oeis_a356714

/-- A356714(n), for reference: the number of sums `a_1+...+a_4` with `a_i` in
`[-floor((n-1)/2), floor(n/2)]` and `a_1^2, ..., a_4^2` pairwise distinct. -/
noncomputable def a (n : ℕ) : ℕ :=
  (((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)).filter
    fun v => ∀ i j : Fin 4, i ≠ j → v i ^ 2 ≠ v j ^ 2).image fun v => ∑ i, v i).card

/-- `p(F)`: `⊤` in characteristic zero, else the characteristic. -/
noncomputable def pF (F : Type) [Field F] : ℕ∞ :=
  if ringChar F = 0 then ⊤ else (ringChar F : ℕ∞)

/-- `p(G)`: the minimum order of a nonzero element (`⊤` for infinite order). -/
noncomputable def pG (G : Type) [AddCommGroup G] : ℕ∞ :=
  ⨅ g : {g : G // g ≠ 0}, if addOrderOf g.1 = 0 then ⊤ else (addOrderOf g.1 : ℕ∞)

theorem main :
    (∀ (F : Type) [Field F] [DecidableEq F] (n : ℕ) (A : Fin n → Finset F), 3 < n →
      (∀ i, 2 * n < (A i).card) →
      min (pF F) ((∑ i, (A i).card - n ^ 2 + 1 : ℕ) : ℕ∞) ≤
        ((((Fintype.piFinset A).filter fun v => ∀ i j : Fin n, i ≠ j → v i ^ 2 ≠ v j ^ 2).image
          fun v => ∑ i, v i).card : ℕ∞)) ∧
    (∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Nontrivial G] (n : ℕ)
      (A : Fin n → Finset G), 3 < n → (∀ i, 2 * n < (A i).card) →
      min (pG G) ((∑ i, (A i).card - n ^ 2 + 1 : ℕ) : ℕ∞) ≤
        ((((Fintype.piFinset A).filter fun v => ∀ i j : Fin n, i ≠ j → v i ≠ v j ∧ v i ≠ -v j).image
          fun v => ∑ i, v i).card : ℕ∞)) := by
  sorry

end OMA.S_oeis_a356714
