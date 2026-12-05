import Mathlib

/-!
# Weighted inclusion-exclusion principle

Source: https://mathoverflow.net/questions/475667
Credit: @faddat

The question states: Let A := {A_1, ..., A_n} be a collection of finite sets, and for
J ⊆ [n] let A_J := ⋂_{j ∈ J} A_j. [...] It can further be shown that the number of elements
belonging to exactly one set from A can be expressed as ∑_{J ⊆ [n]} (-1)^{|J|-1} |A_J| |J|.
More generally, the number of elements belonging to exactly k sets from A is given by

  ∑_{J ⊆ [n]} (-1)^{|J|-k} |A_J| * binom(|J|, k).

We formalise this last assertion (the case k = 1 is the preceding one, since binom(|J|,1) = |J|).

Interpretation choices.
* The sets are a family `A : Fin n → Finset α` of finite subsets of an arbitrary type `α`
  with decidable equality.
* The elements under consideration are those of the union `Finset.univ.biUnion A`; an element
  `x` belongs to exactly `k` sets when the number of indices `i : Fin n` with `x ∈ A i` is `k`.
* `A_J` is the set of elements of the union lying in `A j` for every `j ∈ J`. For nonempty `J`
  this is literally the intersection ⋂_{j ∈ J} A_j. For `J = ∅` the intersection is not defined
  inside the question; this is irrelevant because we assume `1 ≤ k` (the question speaks of
  exactly one, more generally exactly k, sets), and then the `J = ∅` term carries the
  factor binom(0, k) = 0.
* The sum is over all subsets `J` of `Fin n`, with values in the integers. The exponent
  `|J| - k` is written with truncated subtraction of natural numbers; whenever `|J| < k` the
  term vanishes anyway because binom(|J|, k) = 0, so no meaning is changed.
-/

namespace OMA.S_mo_475667

/-- The number of elements lying in exactly `k ≥ 1` of the finite sets `A 0, …, A (n-1)` equals
`∑_J (-1)^(|J|-k) |A_J| binom(|J|, k)`, the sum being over all `J ⊆ Fin n`. -/
theorem main : ∀ (n : ℕ) (α : Type) [DecidableEq α] (A : Fin n → Finset α) (k : ℕ), 1 ≤ k →
    ((((Finset.univ.biUnion A).filter
        (fun x => (Finset.univ.filter (fun i => x ∈ A i)).card = k)).card : ℕ) : ℤ) =
      ∑ J : Finset (Fin n), (-1 : ℤ) ^ (J.card - k) *
        ((((Finset.univ.biUnion A).filter (fun x => ∀ j ∈ J, x ∈ A j)).card : ℕ) : ℤ) *
        ((J.card.choose k : ℕ) : ℤ) := by
  sorry

end OMA.S_mo_475667
