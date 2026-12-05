import Mathlib

/-!
# How do we see the rank of the braid group?

Source: https://mathoverflow.net/questions/203326

The question recalls the Artin presentation of the braid group
`B_n = ⟨σ_1, …, σ_{n-1} | σ_i σ_j = σ_j σ_i (|i - j| > 1), σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}⟩`
and asks how one can see its rank, the minimal number of generators.  The first version of the
text asserts that the rank is `n - 1`; the asker's own edit then corrects this, saying that the
rank is in fact two (and that the rest of the question is irrelevant).  The only precise
mathematical claim of the question in its final form is therefore: the rank of `B_n` is `2`; this
is what `main` states.  (The first claim, rank `n - 1`, is false for `n ≥ 4`, was withdrawn
by the asker, and is not what is formalized.)

## Conventions

* `n : ℕ` is the number of strands.  The claim is made for every `n ≥ 3`.  For `n = 1, 2` the
  group `B_n` is trivial resp. infinite cyclic, of rank `0` resp. `1`; the question itself uses
  that `B_n` is non-cyclic, which holds exactly when `n ≥ 3`.
* `B_n` is the group `PresentedGroup (artinRelators n)` given by the Artin presentation.  The
  generators are indexed by `Fin (n - 1)`: the generator `σ_{i+1}` of the question is `of i`
  (0-based index `i = 0, …, n - 2`).  Both families of relations are exactly those of the question:
  `σ_i σ_j = σ_j σ_i` whenever `|i - j| > 1` (the difference is the same in both indexings), and
  `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}` (the second index is the successor of the first).
  A relation `a = b` is recorded as the relator `a * b⁻¹` of the free group.
* The rank of a group is Mathlib's `Group.rank`: the minimum cardinality of a finite generating
  set.  It is only defined for finitely generated groups (it takes a `Group.FG` instance), so
  `main` asserts that `B_n` is finitely generated and that its rank is `2`.
-/

namespace OMA.S_mo_203326

open FreeGroup

/-- The relators of the Artin presentation of the braid group on `n` strands, as elements of the free
group on `Fin (n - 1)`; the generator `σ_{i+1}` is `of i`.  A relator `a * b⁻¹` stands for the
relation `a = b`.  First kind: `σ_i σ_j = σ_j σ_i` for `|i - j| > 1`.  Second kind:
`σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}`. -/
def artinRelators (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | (∃ i j : Fin (n - 1), 1 < |(i : ℤ) - (j : ℤ)| ∧ r = of i * of j * (of j * of i)⁻¹) ∨
       (∃ i j : Fin (n - 1), (j : ℕ) = (i : ℕ) + 1 ∧
          r = of i * of j * of i * (of j * of i * of j)⁻¹)}

/-- The braid group `B_n` on `n` strands, defined by the Artin presentation. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup (artinRelators n)

/-- For every `n ≥ 3`, the braid group `B_n` is finitely generated and its rank (the minimal number
of generators) is `2`. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ∃ h : Group.FG (BraidGroup n), @Group.rank (BraidGroup n) _ h = 2 := by
  sorry

end OMA.S_mo_203326
