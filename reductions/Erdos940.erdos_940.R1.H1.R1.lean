import OMAReductions.R_Erdos940_erdos_940_R1

/-!
# Fixed multiplicities of sums of powers

Count nondecreasing tuples so that permutations do not create new representations.
Below a positive cutoff `X` the total multiplicity is at most `2 ^ degree * X`.
Thus the fraction of values with at least `K` representations is at most `2 ^ degree / K`.
It suffices to prove density zero for uniquely represented values and for each fixed
multiplicity greater than one; no uniform rate across those classes is required.
-/

-- Credit: @ordinarybob

namespace OMA.R_Erdos940_erdos_940_R1_H1_R1

open Filter
open scoped BigOperators Topology Classical

private lemma inside_box {degree cutoff : ℕ} (positive : 0 < degree) (roots : Fin degree → ℕ)
    (bound : ∑ index, (roots index) ^ degree ≤ cutoff) :
    roots ∈ Fintype.piFinset (fun _ : Fin degree => Finset.range (Nat.nthRoot degree cutoff + 1)) := by
  apply Fintype.mem_piFinset.mpr
  intro index
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_of_le
  apply (Nat.le_nthRoot_iff positive.ne').mpr
  exact (Finset.single_le_sum (fun idx _ => Nat.zero_le ((roots idx) ^ degree))
    (Finset.mem_univ index)).trans bound

private lemma support_iff {degree : ℕ} (positive : 0 < degree) (value : ℕ) :
    (∃ roots : Fin degree → ℕ, value = ∑ index, (roots index) ^ degree) ↔
    0 < {roots : Fin degree → ℕ | Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard := by
  let box := Fintype.piFinset (fun _ : Fin degree => Finset.range (Nat.nthRoot degree value + 1))
  have finite : {roots : Fin degree → ℕ | Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.Finite :=
    box.finite_toSet.subset fun roots member => inside_box positive roots member.2.le
  rw [Set.ncard_pos finite]
  constructor
  · rintro ⟨roots, equal⟩
    refine ⟨roots ∘ Tuple.sort roots, Tuple.monotone_sort _, ?_⟩
    exact (Equiv.sum_comp (Tuple.sort roots) (fun index => (roots index) ^ degree)).trans equal.symm
  · rintro ⟨roots, _, equal⟩
    exact ⟨roots, equal.symm⟩

private lemma first_moment {degree : ℕ} (positive : 0 < degree) (cutoff : ℕ) :
    ∑ value ∈ Finset.range cutoff, {roots : Fin degree → ℕ |
      Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard ≤ 2 ^ degree * cutoff := by
  by_cases vanish : cutoff = 0
  · simp [vanish]
  let side := Nat.nthRoot degree cutoff
  let box := Fintype.piFinset (fun _ : Fin degree => Finset.range (side + 1))
  let total (roots : Fin degree → ℕ) := ∑ index, (roots index) ^ degree
  have fiber (value : ℕ) (below : value ∈ Finset.range cutoff) :
      {roots : Fin degree → ℕ | Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard ≤
      (box.filter (fun roots => total roots = value)).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
    intro roots member
    exact Finset.mem_filter.mpr ⟨inside_box positive roots
      (member.2.le.trans (Finset.mem_range.mp below).le), member.2⟩
  have sidePos : 1 ≤ side := (Nat.le_nthRoot_iff positive.ne').mpr (by simp only [one_pow]; omega)
  calc
    _ ≤ ∑ value ∈ Finset.range cutoff, (box.filter (fun roots => total roots = value)).card :=
      Finset.sum_le_sum fiber
    _ = (box.filter (fun roots => total roots ∈ Finset.range cutoff)).card :=
      Finset.sum_card_fiberwise_eq_card_filter box (Finset.range cutoff) total
    _ ≤ box.card := Finset.card_filter_le _ _
    _ = (side + 1) ^ degree := by simp [box]
    _ ≤ (2 * side) ^ degree := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2 ^ degree * cutoff := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_nthRoot_le_iff.mpr (Or.inl positive.ne'))

private lemma union_bound (left right : Set ℕ) (cutoff : ℕ) :
    (left ∪ right).partialDensity Set.univ cutoff ≤
      left.partialDensity Set.univ cutoff + right.partialDensity Set.univ cutoff := by
  simp only [Set.partialDensity, Set.inter_univ, ← add_div, Set.union_inter_distrib_right]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le (left ∩ Set.Iio cutoff) (right ∩ Set.Iio cutoff)

private lemma low_levels (count : ℕ → ℕ)
    (levels : ∀ level > 0, {value | count value = level}.HasDensity 0) (limit : ℕ) :
    {value | 0 < count value ∧ count value ≤ limit}.HasDensity 0 := by
  induction limit with
  | zero =>
    have empty : {value : ℕ | 0 < count value ∧ count value ≤ 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ member => (not_lt_of_ge member.2) member.1
    rw [empty]
    simp [Set.HasDensity, Set.partialDensity]
  | succ limit ih =>
    have split : {value | 0 < count value ∧ count value ≤ limit + 1} =
        {value | 0 < count value ∧ count value ≤ limit} ∪ {value | count value = limit + 1} := by
      ext value
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    rw [split]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by simpa using ih.add (levels (limit + 1) (by omega)))
    · intro cutoff
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact union_bound _ _

private lemma heavy_bound (count : ℕ → ℕ) (constant cutoff threshold : ℕ)
    (cutoffPos : 0 < cutoff) (thresholdPos : 0 < threshold)
    (moment : ∑ value ∈ Finset.range cutoff, count value ≤ constant * cutoff) :
    {value | threshold ≤ count value}.partialDensity Set.univ cutoff ≤ (constant : ℝ) / threshold := by
  let heavy := (Finset.range cutoff).filter (fun value => threshold ≤ count value)
  have counted : {value | threshold ≤ count value} ∩ Set.Iio cutoff = (heavy : Set ℕ) := by
    ext value
    simp [heavy, and_comm]
  have bound : heavy.card * threshold ≤ constant * cutoff := calc
    _ = ∑ value ∈ heavy, threshold := by simp
    _ ≤ ∑ value ∈ heavy, count value := Finset.sum_le_sum fun _ member => (Finset.mem_filter.mp member).2
    _ ≤ ∑ value ∈ Finset.range cutoff, count value := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := moment
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, counted, Set.ncard_coe_finset, Set.ncard_Iio_nat]
  apply (div_le_div_iff₀ (by exact_mod_cast cutoffPos) (by exact_mod_cast thresholdPos)).mpr
  exact_mod_cast bound

private lemma support_density (count : ℕ → ℕ) (constant : ℕ)
    (moments : ∀ cutoff, ∑ value ∈ Finset.range cutoff, count value ≤ constant * cutoff)
    (levels : ∀ level > 0, {value | count value = level}.HasDensity 0) :
    {value | 0 < count value}.HasDensity 0 := by
  apply tendsto_order.mpr
  constructor
  · intro lower below
    exact Eventually.of_forall fun cutoff => below.trans_le <| div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro epsilon epsPos
    obtain ⟨limit, large⟩ := exists_nat_gt ((constant : ℝ) / (epsilon / 2))
    have halfPos : 0 < epsilon / 2 := by positivity
    have small : (constant : ℝ) / ((limit + 1 : ℕ) : ℝ) < epsilon / 2 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have before := (div_lt_iff₀ halfPos).mp large
      push_cast
      nlinarith
    have near := (tendsto_order.mp (low_levels count levels limit)).2 (epsilon / 2) halfPos
    filter_upwards [near, eventually_ge_atTop 1] with cutoff low cutoffPos
    have split : {value | 0 < count value} =
        {value | 0 < count value ∧ count value ≤ limit} ∪ {value | limit + 1 ≤ count value} := by
      ext value
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    rw [split]
    apply (union_bound _ _ cutoff).trans_lt
    have heavy := heavy_bound count constant cutoff (limit + 1) cutoffPos (by omega) (moments cutoff)
    linarith

def H1 : Prop :=
  ∀ degree ≥ 3, {value : ℕ | {roots : Fin degree → ℕ |
    Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard = 1}.HasDensity 0

def H2 : Prop :=
  ∀ degree ≥ 3, ∀ multiplicity ≥ 2, {value : ℕ | {roots : Fin degree → ℕ |
    Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard = multiplicity}.HasDensity 0

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_R1.H1 := by
  intro uniqueLevel multipleLevels degree degreeBound
  let count (value : ℕ) := {roots : Fin degree → ℕ |
    Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard
  have positive : 0 < degree := by omega
  have support : {value : ℕ | ∃ roots : Fin degree → ℕ, value = ∑ index, (roots index) ^ degree} =
      {value | 0 < count value} := by ext value; exact support_iff positive value
  rw [support]
  apply support_density count (2 ^ degree) (first_moment positive)
  intro level levelPos
  by_cases one : level = 1
  · subst level
    exact uniqueLevel degree degreeBound
  · exact multipleLevels degree degreeBound level (by omega)

end OMA.R_Erdos940_erdos_940_R1_H1_R1
