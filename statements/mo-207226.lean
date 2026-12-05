import Mathlib

/-!
# Primitive elements in a free group

Source: https://mathoverflow.net/questions/207226
Credit: @MBMMurad

The question: "Let F be a free group of rank ℵ₀ and let H be a subgroup for which there exists
some a ∈ F such that ⟨H ∪ {a}⟩ = F. Must there be some free basis B for F and a subset B₀ ⊆ B for
which ⟨H ∪ B₀⟩ = F and |B₀| is bounded by some absolute finite constant K? Can we take K = 1?"
In the comments the asker confirms that K is meant to be finite (with no bound one could take
B₀ = B). No answer has been posted.

Formalization notes:
* The free group of rank ℵ₀ is `FreeGroup ℕ`. Every free basis of it is indexed by a countably
  infinite set, so the bases are taken as `FreeGroupBasis ℕ (FreeGroup ℕ)`; `B i` is the `i`-th
  basis element and `B '' B₀` is the subset `B₀ ⊆ B`.
* "Bounded by some absolute finite constant K" is read with `K` chosen first: one `K` works for
  every subgroup `H` with the property. `main` is this first question; the follow-up `K = 1` is
  the same statement with `K` replaced by `1`.
-/

namespace OMA.S_mo_207226

/-- There is a finite `K` such that whenever `⟨H ∪ {a}⟩ = F` for some `a`, also `⟨H ∪ B₀⟩ = F`
for some free basis `B` of `F` and some set `B₀` of at most `K` of its elements. -/
theorem main :
    ∃ K : ℕ, ∀ H : Subgroup (FreeGroup ℕ),
      (∃ a : FreeGroup ℕ, Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤) →
        ∃ (B : FreeGroupBasis ℕ (FreeGroup ℕ)) (B₀ : Finset ℕ),
          B₀.card ≤ K ∧ Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ B '' (B₀ : Set ℕ)) = ⊤ := by
  sorry

end OMA.S_mo_207226
