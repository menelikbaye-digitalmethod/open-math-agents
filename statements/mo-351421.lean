import Mathlib

/-!
# Presentation of $H^2(\overline{M}_{0,n},\mathbb{Z})$ as an $S_n$-module?

Source: https://mathoverflow.net/questions/351421
Credit: @bry789123-star

The post defines `I = {{S, S^c} | S ⊂ {1,…,n}, |S| ≥ 2, |S^c| ≥ 2}`, the set of partitions of
`{1,…,n}` into two subsets each with at least two elements, and states in passing that
`#I = 2^(n-1) - n - 1`. This counting fact is what is stated here (with `{1,…,n}` modelled as
`Fin n`, and `I n` the set of unordered pairs `{S, Sᶜ}`). The moduli space `M̄_{0,n}` of the
post only makes sense for `n ≥ 3`, which is the range assumed here. The post's actual question
(a good presentation of the relation module `K` and the group cohomology
`H^1(S_n, H^2(M̄_{0,n}, ℤ))`) is not what is stated.
-/

namespace OMA.S_mo_351421

/-- The set `I` of unordered partitions `{S, Sᶜ}` of an `n`-element set into two parts,
each with at least two elements. -/
def I (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  (Finset.univ.filter fun S : Finset (Fin n) => 2 ≤ S.card ∧ 2 ≤ Sᶜ.card).image
    fun S => ({S, Sᶜ} : Finset (Finset (Fin n)))

theorem main : ∀ n : ℕ, 3 ≤ n → (I n).card = 2 ^ (n - 1) - n - 1 := by
  sorry

end OMA.S_mo_351421
