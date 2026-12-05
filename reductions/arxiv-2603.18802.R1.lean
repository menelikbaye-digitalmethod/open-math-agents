import OMAStatements.S_arxiv_2603_18802

namespace OMA.R_arxiv_2603_18802_R1

open OMA.S_arxiv_2603_18802 Polynomial NumberField NumberField.InfinitePlace Module Nat
open scoped NumberField nonZeroDivisors Real

def H1 : Prop := ∀ parameter ∈ ({-1, 0, 1, 2, 4, 7, 8, 10, 39, 93, 286, 397, 911,
    1283, 1598, 7837, 12745, 263135, 506370} : Finset ℤ),
  ∀ ideal : (Ideal (𝓞 (L parameter)))⁰, (ideal : Ideal (𝓞 (L parameter))).IsPrime →
    (Ideal.absNorm (ideal : Ideal (𝓞 (L parameter))) : ℝ) ≤
      (4 / Real.pi) ^ nrComplexPlaces (L parameter) *
        ((finrank ℚ (L parameter))! / (finrank ℚ (L parameter)) ^ (finrank ℚ (L parameter)) *
          √|discr (L parameter)|) → Submodule.IsPrincipal (ideal : Ideal (𝓞 (L parameter)))

def H2 : Prop := ∀ parameter : ℤ, -1 ≤ parameter → parameter ≤ 10000000 →
  parameter ∉ ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911,
    1259, 1283, 1598, 2389, 7837, 12745, 263135, 506370} : Finset ℤ) →
  ∃ ideal : Ideal (𝓞 (L parameter)), ¬ Submodule.IsPrincipal ideal

def H3 : Prop := ∀ parameter : ℤ, 10000000 < parameter →
  ∃ ideal : Ideal (𝓞 (L parameter)), ¬ Submodule.IsPrincipal ideal

section FieldChanges

private theorem mapped (parameter : ℤ) (field : Type*) [Field field] [Algebra ℚ field] :
    (shanksPoly parameter).map (algebraMap ℚ field) =
      X ^ 3 - C (parameter : field) * X ^ 2 - C ((parameter : field) + 3) * X - 1 := by
  simp [shanksPoly]

private theorem has_root (parameter : ℤ) : ∃ root : L parameter,
    root ^ 3 - (parameter : L parameter) * root ^ 2 - ((parameter : L parameter) + 3) * root - 1 = 0 := by
  have degreeThree : (shanksPoly parameter).natDegree = 3 := by
    have form : shanksPoly parameter = (⟨1, -(parameter : ℚ), -((parameter : ℚ) + 3), -1⟩ : Cubic ℚ).toPoly := by
      simp [Cubic.toPoly, shanksPoly, sub_eq_add_neg]; ring
    rw [form]
    exact Cubic.natDegree_of_a_ne_zero' (one_ne_zero : (1 : ℚ) ≠ 0)
  have nonconstant : ((shanksPoly parameter).map (algebraMap ℚ (L parameter))).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ (L parameter)).injective, degreeThree]
    decide
  obtain ⟨root, found⟩ := (SplittingField.splits (shanksPoly parameter)).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne nonconstant)
  rw [mapped] at found
  exact ⟨root, by simpa only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] using found⟩

private theorem splits_from_root {field : Type*} [Field field] [Algebra ℚ field]
    (parameter : ℤ) (root : field)
    (relation : root ^ 3 - (parameter : field) * root ^ 2 - ((parameter : field) + 3) * root - 1 = 0) :
    ((shanksPoly parameter).map (algebraMap ℚ field)).Splits := by
  let next := -root ^ 2 + (parameter : field) * root + (parameter : field) + 2
  let last := root ^ 2 - ((parameter : field) + 1) * root - 2
  have trace : root + next + last = (parameter : field) := by dsimp [next, last]; ring
  have pairs : root * next + root * last + next * last = -((parameter : field) + 3) := by
    dsimp [next, last]; linear_combination ((parameter : field) + 1 - root) * relation
  have prod : root * next * last = 1 := by
    dsimp [next, last]; linear_combination (root * ((parameter : field) + 1 - root) + 1) * relation
  have factors : (shanksPoly parameter).map (algebraMap ℚ field) =
      (X - C root) * (X - C next) * (X - C last) := by
    calc
      _ = X ^ 3 - C (root + next + last) * X ^ 2 +
          C (root * next + root * last + next * last) * X - C (root * next * last) := by
            rw [trace, pairs, prod, mapped]; simp [sub_eq_add_neg]; ring
      _ = _ := by simp only [map_add, map_mul]; ring
  rw [factors]
  exact ((Splits.X_sub_C root).mul (Splits.X_sub_C next)).mul (Splits.X_sub_C last)

private theorem embeds (source target : ℤ) (top offset bottom shift scale : L source)
    (regular : top * shift - offset * bottom ≠ 0)
    (certificate : ∀ root : L source,
      let numerator := top * root + offset
      let denominator := bottom * root + shift
      numerator ^ 3 - (target : L source) * numerator ^ 2 * denominator -
        ((target : L source) + 3) * numerator * denominator ^ 2 - denominator ^ 3 =
      scale * (root ^ 3 - (source : L source) * root ^ 2 - ((source : L source) + 3) * root - 1)) :
    Nonempty (L target →ₐ[ℚ] L source) := by
  obtain ⟨root, relation⟩ := has_root source
  let numerator := top * root + offset
  let denominator := bottom * root + shift
  have homogeneous : numerator ^ 3 - (target : L source) * numerator ^ 2 * denominator -
      ((target : L source) + 3) * numerator * denominator ^ 2 - denominator ^ 3 = 0 := by
    simpa only [numerator, denominator, relation, mul_zero] using certificate root
  have unit : denominator ≠ 0 := by
    intro zero
    have vanishes : numerator = 0 := by simpa [zero] using homogeneous
    apply regular
    calc
      _ = top * denominator - bottom * numerator := by dsimp [numerator, denominator]; ring
      _ = 0 := by rw [zero, vanishes]; ring
  refine ⟨SplittingField.lift (shanksPoly target) (splits_from_root target (numerator / denominator) ?_)⟩
  field_simp [unit]
  linear_combination homogeneous

private theorem transfer {source target : ℤ} (top offset bottom shift scale invScale : ℤ)
    (regular : top * shift - offset * bottom ≠ 0)
    (forward : ∀ root : L source,
      let numerator := (top : L source) * root + offset
      let denominator := (bottom : L source) * root + shift
      numerator ^ 3 - (target : L source) * numerator ^ 2 * denominator -
        ((target : L source) + 3) * numerator * denominator ^ 2 - denominator ^ 3 =
      (scale : L source) * (root ^ 3 - (source : L source) * root ^ 2 - ((source : L source) + 3) * root - 1))
    (back : ∀ root : L target,
      let numerator := (shift : L target) * root - offset
      let denominator := -(bottom : L target) * root + top
      numerator ^ 3 - (source : L target) * numerator ^ 2 * denominator -
        ((source : L target) + 3) * numerator * denominator ^ 2 - denominator ^ 3 =
      (invScale : L target) * (root ^ 3 - (target : L target) * root ^ 2 - ((target : L target) + 3) * root - 1))
    (one : classNumber (L source) = 1) : classNumber (L target) = 1 := by
  obtain ⟨intoSource⟩ := embeds source target top offset bottom shift scale (by exact_mod_cast regular) forward
  obtain ⟨intoTarget⟩ := embeds target source shift (-(offset : L target)) (-(bottom : L target)) top invScale
    (by rw [neg_mul_neg, mul_comm (shift : L target)]; exact_mod_cast regular) (by simpa [sub_eq_add_neg] using back)
  have onto : Function.Surjective intoTarget := by
    intro value
    obtain ⟨preimage, equal⟩ := LinearMap.surjective_of_injective (f := (intoTarget.comp intoSource).toLinearMap)
      (intoTarget.comp intoSource).injective value
    exact ⟨intoSource preimage, equal⟩
  let equivalent := AlgEquiv.ofBijective intoTarget ⟨intoTarget.injective, onto⟩
  let integral := NumberField.RingOfIntegers.mapRingEquiv equivalent.toRingEquiv
  let principal : IsPrincipalIdealRing (𝓞 (L source)) := classNumber_eq_one_iff.mp one
  exact classNumber_eq_one_iff.mpr (IsPrincipalIdealRing.of_surjective integral integral.surjective)

private theorem repeat_cases {source target : ℤ}
    (listed : (source, target) ∈ ({(-1, 5), (-1, 12), (-1, 1259), (0, 3), (0, 54),
      (1, 66), (2, 2389)} : Finset (ℤ × ℤ))) : classNumber (L source) = 1 → classNumber (L target) = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at listed
  rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply transfer 1 (-2) 2 3 (-49) (-7) <;> first | (norm_num; done) | (intro root; dsimp; push_cast; ring)
  · apply transfer (-2) (-1) 1 2 (-27) 1 <;> first | (norm_num; done) | (intro root; dsimp; push_cast; ring)
  · apply transfer 4 (-5) 5 9 (-226981) (-1) <;> first | (norm_num; done) | (intro root; dsimp; push_cast; ring)
  · apply transfer (-2) (-1) 1 2 (-9) 3 <;> first | (norm_num; done) | (intro root; dsimp; push_cast; ring)
  · apply transfer 1 (-2) 2 3 (-343) (-1) <;> first | (norm_num; done) | (intro root; dsimp; push_cast; ring)
  · apply transfer (-7) (-2) 5 7 (-4563) 13 <;> first | (norm_num; done) | (intro root; dsimp; push_cast; ring)
  · apply transfer (-9) (-2) 7 9 (-300763) 1 <;> first | (norm_num; done) | (intro root; dsimp; push_cast; ring)

end FieldChanges

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2603_18802.main := by
  intro small finiteRange unbounded parameter lower
  let representatives : Finset ℤ := {-1, 0, 1, 2, 4, 7, 8, 10, 39, 93, 286, 397, 911,
    1283, 1598, 7837, 12745, 263135, 506370}
  let repeats : Finset ℤ := {5, 12, 1259, 3, 54, 66, 2389}
  have known : ∀ base ∈ representatives, classNumber (L base) = 1 := by
    intro base member
    exact classNumber_eq_one_iff.mpr <|
      _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
        (fun {ideal} => small base member ideal)
  constructor
  · intro one
    by_contra unlisted
    have obstruction : ∃ ideal : Ideal (𝓞 (L parameter)), ¬ Submodule.IsPrincipal ideal := by
      by_cases bounded : parameter ≤ 10000000
      · exact finiteRange parameter lower bounded unlisted
      · exact unbounded parameter (lt_of_not_ge bounded)
    obtain ⟨ideal, notPrincipal⟩ := obstruction
    exact notPrincipal ((classNumber_eq_one_iff.mp one).principal ideal)
  · intro listed
    have partition : ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911,
        1259, 1283, 1598, 2389, 7837, 12745, 263135, 506370} : Finset ℤ) = representatives ∪ repeats := by decide
    rw [partition, Finset.mem_union] at listed
    rcases listed with retained | extra
    · exact known parameter retained
    · simp only [repeats, Finset.mem_insert, Finset.mem_singleton] at extra
      rcases extra with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact repeat_cases (source := -1) (by decide) (known _ (by decide))
      · exact repeat_cases (source := -1) (by decide) (known _ (by decide))
      · exact repeat_cases (source := -1) (by decide) (known _ (by decide))
      · exact repeat_cases (source := 0) (by decide) (known _ (by decide))
      · exact repeat_cases (source := 0) (by decide) (known _ (by decide))
      · exact repeat_cases (source := 1) (by decide) (known _ (by decide))
      · exact repeat_cases (source := 2) (by decide) (known _ (by decide))

end OMA.R_arxiv_2603_18802_R1
