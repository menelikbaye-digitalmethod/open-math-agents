import Mathlib

/-!
# Subgroups of the direct product intersecting trivially with the direct sum

Source: https://mathoverflow.net/questions/53505
Credit: @JeremyDevs

Question (MathOverflow 53505). Consider subgroups of an infinite direct power `∏ G` that are
maximal subject to having trivial intersection with the direct sum `⊕ G`. One way to build
subgroups meeting `⊕ G` trivially: take a family of partitions of the index set into infinite
parts (for instance congruence classes modulo `n`) and take the elements that are constant on
the parts of some partition. Are the groups so described ever maximal?

The answer shows that they need not be maximal: in `∏_{n ∈ ℕ} ℤ/2ℤ` the subgroup `H` of periodic
elements (the congruence-class example) meets the direct sum trivially but is not maximal with
this property, since adding one more element keeps the intersection trivial. `main` states
exactly this.

Conventions:
* `∏_{n ∈ ℕ} ℤ/2ℤ` is the additive group `ℕ → ZMod 2`; the direct sum `⊕` is the set
  `finSupp` of sequences that are eventually zero.
* `periodic` is the set of sequences `f` with some period `m ≥ 1`, that is `f (n + m) = f n`
  for all `n`; these are exactly the elements constant on the classes modulo some `m`.
* `H` is not maximal: there is a subgroup `K` containing `H` and an element outside `H`, whose
  intersection with `finSupp` is still trivial.
-/

namespace OMA.S_mo_53505

/-- The direct sum inside `ℕ → ZMod 2`: the eventually zero sequences. -/
def finSupp : Set (ℕ → ZMod 2) := {f | ∃ N, ∀ n, N ≤ n → f n = 0}

/-- The periodic sequences. -/
def periodic : Set (ℕ → ZMod 2) := {f | ∃ m, 1 ≤ m ∧ ∀ n, f (n + m) = f n}

/-- The periodic subgroup meets the direct sum trivially, but it is not maximal with this
property. -/
theorem main : (∀ f ∈ periodic, f ∈ finSupp → f = 0) ∧
    ∃ K : AddSubgroup (ℕ → ZMod 2), periodic ⊆ (K : Set (ℕ → ZMod 2)) ∧
      (∃ h ∈ K, h ∉ periodic) ∧ ∀ f ∈ K, f ∈ finSupp → f = 0 := by
  sorry

end OMA.S_mo_53505
