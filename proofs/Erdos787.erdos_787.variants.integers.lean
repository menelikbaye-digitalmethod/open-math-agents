import FormalConjectures.ErdosProblems.«787»

/-! The sets of admissible `m` for `ℤ` and for `ℝ` are equal, so their suprema agree; no boundedness or attainment
facts are needed. A finite set `A` is carried to the other group by a map `F` that is injective on `A` and satisfies
`F (x + y) = F x + F y` whenever `x`, `y`, `x + y ∈ A`; a good subset `F '' B` of `F '' A` then gives the good subset
`B`. From `ℤ` to `ℝ`, `F` is the cast; from `ℝ` to `ℤ`, `F` is a `ℚ`-linear functional that is nonzero on the
differences of `A`, multiplied by a common denominator.

Reused from the previous (incumbent) proof: the integer model of a finite real set given by a functional from
`Module.exists_dual_forall_apply_ne_zero` with denominators cleared (there as `⌊d * f a⌋`), the cast for the other
direction, the transfer of good subsets along such maps, `disjoint_restrictedSumset_iff`, and the use of
`card_image_of_injOn`-type cardinality facts. Changed: the suprema are compared as sets (so the lemmas `Bd`, `Att` and
`le_g` are not used), only the forward implication `a + b = c → F a + F b = F c` is needed, the functional only has to
separate points, denominators come from `IsLocalization.exist_integer_multiples`, the subset `B` comes from
`subset_image_iff`, and both directions share one tactic block. -/

open Finset Erdos787

theorem OMA.solution : type_of% @Erdos787.erdos_787.variants.integers := fun n => by
  unfold g
  congr 1
  ext
  constructor <;> intro k A e <;> [(
    let ⟨f, h⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun v : A.offDiag => v.1.1 - v.1.2) (by grind)
    let ⟨d, r⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) A f
    choose! F r using r
    have z : (d.1 : ℚ) ≠ 0 := by simp
    simp at h r);
    let F (x : ℤ) : ℝ := x] <;> (
    have i : ∀ x ∈ A, ∀ y ∈ A, (F x = F y → x = y) ∧ (x + y ∈ A → F (x + y) = F x + F y) := by
      qify
      grind [Int.cast_inj]
    let ⟨C, s, l, d⟩ := k (A.image F) (by grind [card_image_iff, Set.InjOn])
    obtain ⟨B, b, rfl⟩ := subset_image_iff.1 s
    exact ⟨B, b, l.trans card_image_le, by
      simp [disjoint_restrictedSumset_iff] at d ⊢
      grind⟩)
