import OMAReductions.R_Kaplansky_idempotent_conjecture_R2

-- Credit: @Oceanswave

/-!
# Kaplansky Idempotent Conjecture (Prime Characteristic): Zalesskii's Trace Theorem (1972)

`Kaplansky.idempotent_conjecture.R2.H2` asks that for every prime `p`, countable field `K` of
characteristic `p`, and finitely generated torsion-free non-abelian group `G` (without unique
products and with zero divisors in `MonoidAlgebra K G`), every idempotent `a : MonoidAlgebra K G`
satisfies `a = 0 ∨ a = 1`.

This reduction separates out **Zalesskii's Trace Theorem (1972)** in prime characteristic
together with the discharge of 0- and 1-term idempotents:
1. **Zalesskii's Trace Theorem**: for any field `K` of prime characteristic `p`, any torsion-free
   group `G`, and any idempotent `a : MonoidAlgebra K G`, the Kaplansky trace `a.coeff 1` lies in
   the prime subfield `𝔽_p`, i.e. `(a.coeff 1) ^ p = a.coeff 1`. (Proved by expanding
   `a.coeff 1 = (a ^ p).coeff 1` as a sum over `p`-tuples in `a.coeff.support`: non-constant words
   partition into cyclic-rotation orbits of exact size `p` with equal trace contribution, summing
   to `0` in characteristic `p`, while torsion-freeness forces the unique contributing constant
   word to be `(1, ..., 1)`.)
2. **Small-support discharge**: any idempotent `a` with `a.coeff.support.card ≤ 1` satisfies
   `a = 0 ∨ a = 1`.

* `H1`: Bridge proving Zalesskii's characteristic-`p` trace identity `(a.coeff 1) ^ p = a.coeff 1`
  for all torsion-free groups `G` and all idempotents `a ∈ K[G]`, together with the `support ≤ 1`
  discharge.
* `H2`: Open core enriched with the Zalesskii trace constraint `(a.coeff 1) ^ p = a.coeff 1` and
  nontrivial support `2 ≤ a.coeff.support.card`.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1

/-- Zalesskii's characteristic-`p` trace theorem (`(a.coeff 1) ^ p = a.coeff 1`) for torsion-free
group rings, together with the discharge of idempotents of support size at most `1`. -/
def H1 : Prop :=
  (∀ (p : ℕ) (K : Type) [Field K] [CharP K p] (G : Type) [Group G],
    p.Prime → Monoid.IsTorsionFree G →
    ∀ a : MonoidAlgebra K G, IsIdempotentElem a → (a.coeff 1) ^ p = a.coeff 1) ∧
  (∀ (K : Type) [Field K] (G : Type) [Group G],
    ∀ a : MonoidAlgebra K G, IsIdempotentElem a → a.coeff.support.card ≤ 1 → a = 0 ∨ a = 1)

/-- Open prime-characteristic core restricted to idempotents satisfying Zalesskii's trace equation
`(a.coeff 1) ^ p = a.coeff 1` and having support cardinality at least `2`. -/
def H2 : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [Countable K] [CharP K p] (G : Type) [Group G] [Group.FG G],
    p.Prime → Monoid.IsTorsionFree G → (∃ x y : G, x * y ≠ y * x) → ¬ UniqueProds G →
    ¬ NoZeroDivisors (MonoidAlgebra K G) →
    ∀ a : MonoidAlgebra K G, IsIdempotentElem a →
      (a.coeff 1) ^ p = a.coeff 1 → 2 ≤ a.coeff.support.card → a = 0 ∨ a = 1

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R2.H2 := by
  intro h1 h2 p K _ _ _ G _ _ hp htf hnc hnu hzd a ha
  by_cases hcard : a.coeff.support.card ≤ 1
  · exact h1.2 K G a ha hcard
  · exact h2 p K G hp htf hnc hnu hzd a ha (h1.1 p K G hp htf a ha) (by omega)

end OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1
