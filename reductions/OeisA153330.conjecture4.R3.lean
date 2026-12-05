import FormalConjectures.OEIS.«153330»

/-! The imbalance of signed stopping-time differences has a dyadic recurrence. Blocks
with equal outer heights or a zero child difference cancel exactly, even when a different
trajectory does not terminate. For an infinitely recurring magnitude the remaining
signed error is compared to the new occurrences in each doubling interval. -/

namespace OMA.R_OeisA153330_conjecture4_R3

open OeisA153330 Finset Filter
open scoped Topology

def H1 : Prop := ∀ (value : ℤ), value.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) →
    (∃ index, 0 < index ∧ a index = some value) → ∀ cutoff : ℕ,
    (∀ index > cutoff, a index ≠ some value ∧ a index ≠ some (-value)) →
    ((Icc 1 cutoff).filter fun index => a index = some value).card =
      ((Icc 1 cutoff).filter fun index => a index = some (-value)).card

def H2 : Prop := ∀ (value : ℤ), value.natAbs ∉ ({1, 3, 6, 16} : Finset ℕ) →
    (∃ index, 0 < index ∧ a index = some value) →
    (∀ cutoff : ℕ, ∃ index > cutoff, a index = some value ∨ a index = some (-value)) →
    let score := fun index : ℕ => (if a index = some value then (1 : ℝ) else 0) -
      (if a index = some (-value) then (1 : ℝ) else 0)
    let count := fun (sign : ℤ) (limit : ℕ) => (((Icc 1 limit).filter fun index => a index = some sign).card : ℝ)
    let mass := fun limit : ℕ => count value limit + count (-value) limit
    let branching := fun index : ℕ => collatzSteps index ≠ collatzSteps (index + 1) ∧
      a (2 * index) ≠ some 0 ∧ a (2 * index + 1) ≠ some 0
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ limit : ℕ in atTop, ∀ offset : Fin 2,
      |(∑ index ∈ (Icc 1 limit).filter branching, (score (2 * index) + score (2 * index + 1) - score index)) +
        (if offset.val = 0 then 0 else score (2 * limit + 2))| ≤
        tolerance * (mass (2 * limit + 1 + offset.val) - mass limit)

theorem steps_double {start : ℕ} (positive : 0 < start) :
    collatzSteps (2 * start) = (collatzSteps start).map Nat.succ := by
  classical
  have doubled : 2 * start ≠ 0 := by omega
  have first : collatzStep (2 * start) = start := by simp [collatzStep]
  have shift (time : ℕ) : collatzStep^[time + 1] (2 * start) = collatzStep^[time] start := by
    rw [Function.iterate_succ_apply, first]
  by_cases hit : ∃ time : ℕ, collatzStep^[time] start = 1
  · let time := Nat.find hit
    have least : IsLeast {index : ℕ | collatzStep^[index] start = 1} time :=
      ⟨Nat.find_spec hit, fun _ reached => Nat.find_min' hit reached⟩
    have next : IsLeast {index : ℕ | collatzStep^[index] (2 * start) = 1} (time + 1) := by
      refine ⟨(shift time).trans least.1, ?_⟩
      intro index reached
      cases index with
      | zero => change 2 * start = 1 at reached; omega
      | succ earlier => exact Nat.succ_le_succ (least.2 ((shift earlier).symm.trans reached))
    have hitDouble : ∃ index : ℕ, collatzStep^[index] (2 * start) = 1 := ⟨time + 1, next.1⟩
    simp [collatzSteps, positive.ne', doubled, hit, hitDouble, least.csInf_eq, next.csInf_eq]
  · have noDouble : ¬ ∃ index : ℕ, collatzStep^[index] (2 * start) = 1 := by
      rintro ⟨index, reached⟩
      cases index with
      | zero => change 2 * start = 1 at reached; omega
      | succ earlier => exact hit ⟨earlier, (shift earlier).symm.trans reached⟩
    simp [collatzSteps, positive.ne', doubled, hit, noDouble]

private theorem difference_pair {index : ℕ} (positive : 0 < index) :
    a index = Option.map₂ (fun last first : ℕ => (last : ℤ) - first) (collatzSteps (index + 1)) (collatzSteps index) := by
  rw [a, if_neg positive.ne']
  cases collatzSteps (index + 1) <;> cases collatzSteps index <;> rfl

private theorem flat_options (weight : Option ℤ → ℝ) (missing : weight none = 0)
    (neutral : weight (some 0) = 0) (opposite : ∀ value : ℤ, weight (some (-value)) = -weight (some value))
    (before middle after : Option ℕ) :
    let difference := Option.map₂ (fun last first : ℕ => (last : ℤ) - first)
    let left := difference middle (before.map Nat.succ)
    let right := difference (after.map Nat.succ) middle
    before = after ∨ left = some 0 ∨ right = some 0 →
    weight left + weight right - weight (difference after before) = 0 := by
  dsimp only
  have reverse (first last : ℤ) : weight (some (first - last)) = -weight (some (last - first)) := by
    simpa only [neg_sub] using opposite (last - first)
  rintro (rfl | leftFlat | rightFlat)
  · cases before with
    | none => cases middle <;> simp [Option.map₂, missing]
    | some outer =>
      cases middle with
      | none => simp [Option.map₂, missing, neutral]
      | some center =>
        simp only [Option.map_some, Option.map₂_some_some, Nat.cast_succ, sub_self, neutral, sub_zero]
        rw [reverse ((outer : ℤ) + 1) (center : ℤ)]
        ring
  · cases before with
    | none => simp at leftFlat
    | some initial =>
      cases middle with
      | none => simp at leftFlat
      | some center =>
        have equal : (center : ℤ) - ((initial : ℤ) + 1) = 0 := by simpa [Option.map₂, Nat.cast_succ] using leftFlat
        have same : center = initial + 1 := by omega
        subst center
        cases after <;> simp [Option.map₂, missing, neutral, Nat.cast_succ]
  · cases after with
    | none => simp at rightFlat
    | some final =>
      cases middle with
      | none => simp at rightFlat
      | some center =>
        have equal : (final : ℤ) + 1 - center = 0 := by simpa [Option.map₂, Nat.cast_succ] using rightFlat
        have same : center = final + 1 := by omega
        subst center
        cases before <;> simp [Option.map₂, missing, neutral, Nat.cast_succ]

theorem flat_dyadic_edge (weight : Option ℤ → ℝ) (missing : weight none = 0)
    (neutral : weight (some 0) = 0) (opposite : ∀ value : ℤ, weight (some (-value)) = -weight (some value))
    {index : ℕ} (positive : 0 < index) (flat : collatzSteps index = collatzSteps (index + 1) ∨
      a (2 * index) = some 0 ∨ a (2 * index + 1) = some 0) :
    weight (a (2 * index)) + weight (a (2 * index + 1)) - weight (a index) = 0 := by
  have leftPos : 0 < 2 * index := by omega
  have rightPos : 0 < 2 * index + 1 := by omega
  have endIndex : 2 * index + 1 + 1 = 2 * (index + 1) := by omega
  rw [difference_pair leftPos, difference_pair rightPos, endIndex, steps_double positive, steps_double (Nat.succ_pos index)] at flat
  rw [difference_pair leftPos, difference_pair rightPos, difference_pair positive, endIndex, steps_double positive, steps_double (Nat.succ_pos index)]
  exact flat_options weight missing neutral opposite _ _ _ flat

private theorem sum_next (term : ℕ → ℝ) (limit : ℕ) :
    ∑ index ∈ Icc 1 (limit + 1), term index = (∑ index ∈ Icc 1 limit, term index) + term (limit + 1) := by
  have interval : Icc 1 (limit + 1) = insert (limit + 1) (Icc 1 limit) := by
    ext index
    simp only [mem_Icc, mem_insert]
    omega
  rw [interval, sum_insert (by simp)]
  ring

private theorem sum_dyadic (term : ℕ → ℝ) (limit : ℕ) :
    ∑ index ∈ Icc 1 (2 * limit + 1), term index = term 1 +
      ∑ index ∈ Icc 1 limit, (term (2 * index) + term (2 * index + 1)) := by
  induction limit with
  | zero => simp
  | succ limit prior =>
    rw [show 2 * (limit + 1) + 1 = (2 * limit + 1 + 1) + 1 by omega,
      sum_next term (2 * limit + 1 + 1), sum_next term (2 * limit + 1), prior,
      sum_next (fun index => term (2 * index) + term (2 * index + 1)) limit,
      show 2 * (limit + 1) = 2 * limit + 1 + 1 by omega]
    ring

private theorem signed_recurrence (term : ℕ → ℝ) (branching : ℕ → Prop) [DecidablePred branching]
    (root : term 1 = 0) (flat : ∀ index : ℕ, 0 < index → ¬ branching index →
      term (2 * index) + term (2 * index + 1) - term index = 0) (limit : ℕ) (offset : Fin 2) :
    (∑ index ∈ Icc 1 (2 * limit + 1 + offset.val), term index) - (∑ index ∈ Icc 1 limit, term index) =
      (∑ index ∈ (Icc 1 limit).filter branching, (term (2 * index) + term (2 * index + 1) - term index)) +
        (if offset.val = 0 then 0 else term (2 * limit + 2)) := by
  have restrict : (∑ index ∈ (Icc 1 limit).filter branching, (term (2 * index) + term (2 * index + 1) - term index)) =
      ∑ index ∈ Icc 1 limit, (term (2 * index) + term (2 * index + 1) - term index) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro index included
    by_cases active : branching index
    · simp [active]
    · simp [active, flat index (mem_Icc.mp included).1 active]
  have doubled := sum_dyadic term limit
  rw [root, zero_add] at doubled
  rw [restrict, sum_sub_distrib]
  have choices : offset.val = 0 ∨ offset.val = 1 := by omega
  rcases choices with even | odd
  · simp [even, doubled]
  · rw [odd, sum_next term (2 * limit + 1), doubled]
    norm_num
    ring

theorem dyadic_relative_error (imbalance mass : ℕ → ℝ) (nonnegative : ∀ index, 0 ≤ mass index)
    (divergent : Tendsto mass atTop atTop)
    (localError : ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ limit : ℕ in atTop, ∀ offset : Fin 2,
      |imbalance (2 * limit + 1 + offset.val) - imbalance limit| ≤
        tolerance * (mass (2 * limit + 1 + offset.val) - mass limit)) :
    Tendsto (fun index => imbalance index / mass index) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro tolerance positive
  have halfPos : 0 < tolerance / 2 := by positivity
  obtain ⟨threshold, valid⟩ := eventually_atTop.mp (localError (tolerance / 2) halfPos)
  let cost := ∑ index ∈ range (2 * threshold + 3), |imbalance index|
  have control (index : ℕ) : |imbalance index| ≤ cost + tolerance / 2 * mass index := by
    induction index using Nat.strong_induction_on with
    | h index previous =>
      by_cases small : index < 2 * threshold + 3
      · have bounded : |imbalance index| ≤ cost := single_le_sum (fun item _ => abs_nonneg (imbalance item)) (mem_range.mpr small)
        linarith [mul_nonneg halfPos.le (nonnegative index)]
      · let parent := (index - 1) / 2
        let offset : Fin 2 := ⟨(index - 1) % 2, Nat.mod_lt _ (by decide)⟩
        have reconstruct : 2 * parent + 1 + offset.val = index := by dsimp [parent, offset]; omega
        have increment := valid parent (by dsimp [parent]; omega) offset
        rw [reconstruct] at increment
        have prior := previous parent (by dsimp [parent]; omega)
        calc
          |imbalance index| = |(imbalance index - imbalance parent) + imbalance parent| := by rw [sub_add_cancel]
          _ ≤ |imbalance index - imbalance parent| + |imbalance parent| := abs_add_le _ _
          _ ≤ _ := by linarith
  filter_upwards [tendsto_atTop.mp divergent ((cost + 1) / (tolerance / 2)), tendsto_atTop.mp divergent 1] with index big one
  have massPos : 0 < mass index := by linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos massPos, div_lt_iff₀ massPos]
  have dominates := (div_le_iff₀ halfPos).mp big
  linarith [control index]

private theorem mass_grows (value : ℤ) (unlimited : ∀ cutoff : ℕ, ∃ index > cutoff,
    a index = some value ∨ a index = some (-value)) :
    let count := fun (sign : ℤ) (limit : ℕ) => (((Icc 1 limit).filter fun index => a index = some sign).card : ℝ)
    Tendsto (fun limit => count value limit + count (-value) limit) atTop atTop := by
  classical
  let found (sign : ℤ) (limit : ℕ) := (Icc 1 limit).filter fun index => a index = some sign
  have nested (sign : ℤ) {lo hi : ℕ} (ordered : lo ≤ hi) : found sign lo ⊆ found sign hi := by
    intro index member
    obtain ⟨rangeIn, hit⟩ := mem_filter.mp member
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp rangeIn).1, (mem_Icc.mp rangeIn).2.trans ordered⟩, hit⟩
  let total (limit : ℕ) := (found value limit).card + (found (-value) limit).card
  have mono : Monotone total := fun _ _ ordered => Nat.add_le_add (card_le_card (nested value ordered)) (card_le_card (nested (-value) ordered))
  have more (sign : ℤ) {lo hi : ℕ} (ordered : lo < hi) (hit : a hi = some sign) : (found sign lo).card < (found sign hi).card := by
    apply card_lt_card (lt_of_le_of_ne (nested sign ordered.le) ?_)
    intro equality
    have present : hi ∈ found sign hi := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, hit⟩
    rw [← equality] at present
    exact ordered.not_ge (mem_Icc.mp (mem_filter.mp present).1).2
  have levels (bound : ℕ) : ∃ limit, bound ≤ total limit := by
    induction bound with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ bound prior =>
      obtain ⟨lo, old⟩ := prior
      obtain ⟨hi, larger, hit | hit⟩ := unlimited lo
      · exact ⟨hi, Nat.succ_le_of_lt (old.trans_lt (Nat.add_lt_add_of_lt_of_le (more value larger hit) (card_le_card (nested (-value) larger.le))))⟩
      · exact ⟨hi, Nat.succ_le_of_lt (old.trans_lt (Nat.add_lt_add_of_le_of_lt (card_le_card (nested value larger.le)) (more (-value) larger hit)))⟩
  apply tendsto_atTop.mpr
  intro ceiling
  obtain ⟨bound : ℕ, above⟩ := exists_nat_ge ceiling
  obtain ⟨limit, enough⟩ := levels bound
  refine eventually_atTop.mpr ⟨limit, fun upper ordered => above.trans ?_⟩
  have natural := enough.trans (mono ordered)
  change bound ≤ (found value upper).card + (found (-value) upper).card at natural
  change (bound : ℝ) ≤ ((found value upper).card : ℝ) + ((found (-value) upper).card : ℝ)
  exact_mod_cast natural

private theorem ratio_from_normalized (plus minus : ℕ → ℝ) (large : Tendsto (fun index => plus index + minus index) atTop atTop)
    (balanced : Tendsto (fun index => (plus index - minus index) / (plus index + minus index)) atTop (𝓝 0)) :
    Tendsto (fun index => plus index / minus index) atTop (𝓝 1) := by
  have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have transform := (one.add balanced).div (one.sub balanced) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simp only [add_zero, sub_zero, div_one] at transform
  apply transform.congr'
  filter_upwards [tendsto_atTop.mp large 1] with index positive
  let full := plus index + minus index
  let delta := plus index - minus index
  have nonzero : full ≠ 0 := by dsimp [full]; linarith
  change (1 + delta / full) / (1 - delta / full) = plus index / minus index
  have up : 1 + delta / full = (2 * plus index) / full := by apply (eq_div_iff nonzero).mpr; dsimp [delta, full] at *; field_simp; ring
  have down : 1 - delta / full = (2 * minus index) / full := by apply (eq_div_iff nonzero).mpr; dsimp [delta, full] at *; field_simp; ring
  rw [up, down, div_div_div_cancel_right₀ nonzero]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

theorem main : H1 → H2 → type_of% @OeisA153330.conjecture4 := by
  intro finiteBranch infiniteBranch value eligible occurs
  classical
  let count (sign : ℤ) (limit : ℕ) := (((Icc 1 limit).filter fun index => a index = some sign).card : ℝ)
  let mass (limit : ℕ) := count value limit + count (-value) limit
  let imbalance (limit : ℕ) := count value limit - count (-value) limit
  by_cases unlimited : ∀ cutoff : ℕ, ∃ index > cutoff, a index = some value ∨ a index = some (-value)
  · let weight (term : Option ℤ) := (if term = some value then (1 : ℝ) else 0) - (if term = some (-value) then (1 : ℝ) else 0)
    let branch (index : ℕ) := collatzSteps index ≠ collatzSteps (index + 1) ∧ a (2 * index) ≠ some 0 ∧ a (2 * index + 1) ≠ some 0
    have symmetry (sign : ℤ) : weight (some (-sign)) = -weight (some sign) := by
      simp only [weight, Option.some.injEq, neg_eq_iff_eq_neg, neg_neg]
      ring
    have neutral : weight (some 0) = 0 := by
      by_cases same : value = 0
      · subst value; simp [weight]
      · have negative : (0 : ℤ) ≠ -value := by omega
        simp [weight, Ne.symm same, negative]
    have root : weight (a 1) = 0 := by
      have never : (1 : ℤ) ≠ value := by rintro rfl; norm_num at eligible
      have neverNeg : (1 : ℤ) ≠ -value := by
        intro equality
        have negativeOne : value = -1 := by omega
        exact eligible (by rw [negativeOne]; decide)
      simp [weight, a_1, never, neverNeg]
    have flat (index : ℕ) (positive : 0 < index) (inactive : ¬ branch index) :
        weight (a (2 * index)) + weight (a (2 * index + 1)) - weight (a index) = 0 := by
      apply flat_dyadic_edge weight (by simp [weight]) neutral symmetry positive
      dsimp [branch] at inactive
      tauto
    have aggregate (limit : ℕ) : (∑ index ∈ Icc 1 limit, weight (a index)) = imbalance limit := by
      simp [weight, imbalance, count, sum_sub_distrib]
    have grows : Tendsto mass atTop atTop := mass_grows value unlimited
    apply ratio_from_normalized (count value) (count (-value)) grows
    apply dyadic_relative_error imbalance mass (fun limit => by dsimp [mass, count]; positivity) grows
    intro tolerance positive
    have estimate := infiniteBranch value eligible occurs unlimited tolerance positive
    filter_upwards [estimate] with limit valid
    intro offset
    have equation := signed_recurrence (fun index => weight (a index)) branch root flat limit offset
    rw [aggregate, aggregate] at equation
    rw [equation]
    exact valid offset
  · push Not at unlimited
    obtain ⟨cutoff, stops⟩ := unlimited
    have equal := finiteBranch value eligible occurs cutoff stops
    obtain ⟨witness, positive, hit⟩ := occurs
    have early : witness ≤ cutoff := by by_contra! late; exact (stops _ late).1 hit
    have found : 0 < ((Icc 1 cutoff).filter fun index => a index = some value).card :=
      card_pos.mpr ⟨witness, mem_filter.mpr ⟨mem_Icc.mpr ⟨positive, early⟩, hit⟩⟩
    have stable (sign : ℤ) (miss : ∀ index > cutoff, a index ≠ some sign) {upper : ℕ} (later : cutoff ≤ upper) :
        ((Icc 1 upper).filter fun index => a index = some sign) = ((Icc 1 cutoff).filter fun index => a index = some sign) := by
      ext index
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨pos, _⟩, present⟩
        exact ⟨⟨pos, le_of_not_gt fun exceeds => miss _ exceeds present⟩, present⟩
      · rintro ⟨⟨pos, within⟩, present⟩
        exact ⟨⟨pos, within.trans later⟩, present⟩
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
    filter_upwards [eventually_ge_atTop cutoff] with upper later
    rw [stable value (fun index big => (stops index big).1) later,
      stable (-value) (fun index big => (stops index big).2) later, ← equal, div_self (by exact_mod_cast found.ne')]

end OMA.R_OeisA153330_conjecture4_R3
