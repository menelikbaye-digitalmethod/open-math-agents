import OMAStatements.S_mo_508456

namespace OMA.R_mo_508456_R1

open MeasureTheory

def H1 : Prop :=
  ∀ approximation : ℕ → ℝ, (∀ index, 0 < approximation index) → Antitone approximation →
    ¬ Summable approximation → ∀ᵐ alpha : ℝ ∂volume, ∀ start : ℕ,
    ∃ denominator : ℕ, start ≤ denominator ∧ ∃ numerator : ℤ,
      |(denominator : ℝ) * alpha - (numerator : ℝ)| < approximation denominator

def H2 : Prop :=
  ∀ sequence : ℕ → ℕ, StrictMono sequence → (∀ index, 0 < sequence index) →
    Summable (fun index ↦ 1 / (sequence index : ℝ)) → ∀ threshold start : ℕ,
    ∀ᵐ alpha : ℝ ∂volume, ∃ count : ℕ, ∃ left right : ℝ, start ≤ count ∧ 0 ≤ left ∧ left ≤ right ∧
      right ≤ 1 ∧ (∀ index < count, Int.fract (alpha * (sequence index : ℝ)) ∉ Set.Ioo left right) ∧
      (threshold : ℝ) < (count : ℝ) * (right - left)

theorem stride_diverges (weight : ℕ → ℝ) (nonnegative : ∀ index, 0 ≤ weight index)
    (decreasing : Antitone weight) (diverges : ¬ Summable weight) (stride : ℕ) (positive : 0 < stride) :
    ¬ Summable (fun index ↦ weight (stride * index)) := by
  intro thinned
  let instanceStride : NeZero stride := ⟨by omega⟩
  have blocks : Summable (fun pair : ℕ × Fin stride ↦ weight (stride * pair.1)) := by
    apply (summable_prod_of_nonneg (fun pair ↦ nonnegative (stride * pair.1))).mpr
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa [tsum_fintype, nsmul_eq_mul] using thinned.mul_left (stride : ℝ)
  have inflated := blocks.comp_injective (Nat.divModEquiv stride).injective
  apply diverges
  apply inflated.of_nonneg_of_le nonnegative
  intro index
  change weight index ≤ weight (stride * (index / stride))
  exact decreasing (by have := Nat.mod_add_div index stride; omega)

theorem grid_hole (alpha : ℝ) (denominator cap sample : ℕ) (numerator : ℤ)
    (positive : 0 < denominator) (capPositive : 0 < cap) (inRange : sample ≤ cap)
    (near : |(denominator : ℝ) * alpha - numerator| < 1 / (4 * (cap : ℝ))) :
    Int.fract (alpha * (sample : ℝ)) ∉ Set.Ioo (1 / (4 * (denominator : ℝ))) (3 / (4 * (denominator : ℝ))) := by
  intro inside
  have denomBound : (0 : ℝ) < 4 * (denominator : ℝ) := by positivity
  have low := (div_lt_iff₀ denomBound).mp inside.1
  have high := (lt_div_iff₀ denomBound).mp inside.2
  let lattice : ℤ := numerator * (sample : ℤ) - (denominator : ℤ) * ⌊alpha * (sample : ℝ)⌋
  have identity : (denominator : ℝ) * Int.fract (alpha * (sample : ℝ)) - (lattice : ℝ) =
      ((denominator : ℝ) * alpha - (numerator : ℝ)) * (sample : ℝ) := by
    simp only [lattice, Int.fract, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  have close : |(denominator : ℝ) * Int.fract (alpha * (sample : ℝ)) - (lattice : ℝ)| ≤ 1 / 4 := by
    have absSample : |(sample : ℝ)| = (sample : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [identity, abs_mul, absSample]
    calc
      _ ≤ 1 / (4 * (cap : ℝ)) * (cap : ℝ) :=
        mul_le_mul near.le (by exact_mod_cast inRange) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by field_simp
  have bounds := abs_le.mp close
  have lower : (0 : ℝ) < lattice := by linarith only [low, bounds.2]
  have upper : (lattice : ℝ) < 1 := by linarith only [high, bounds.1]
  have lowerInt : (0 : ℤ) < lattice := by exact_mod_cast lower
  have upperInt : lattice < 1 := by exact_mod_cast upper
  omega

theorem divergent_holes (khintchine : H1) (sequence : ℕ → ℕ) (increasing : StrictMono sequence)
    (positive : ∀ index, 0 < sequence index) (diverges : ¬ Summable (fun index ↦ 1 / (sequence index : ℝ)))
    (threshold start : ℕ) : ∀ᵐ alpha : ℝ ∂volume, ∃ count : ℕ, ∃ left right : ℝ,
      start ≤ count ∧ 0 ≤ left ∧ left ≤ right ∧ right ≤ 1 ∧
      (∀ index < count, Int.fract (alpha * (sequence index : ℝ)) ∉ Set.Ioo left right) ∧
      (threshold : ℝ) < (count : ℝ) * (right - left) := by
  let stride := 2 * (threshold + 1)
  have stridePositive : 0 < stride := by dsimp [stride]; omega
  let weight := fun index : ℕ ↦ 1 / (sequence index : ℝ)
  have positiveWeight (index : ℕ) : 0 < weight index := one_div_pos.mpr (by exact_mod_cast positive index)
  have decreasing : Antitone weight := by
    intro first second comparison
    apply one_div_le_one_div_of_le (by exact_mod_cast positive first)
    exact_mod_cast increasing.monotone comparison
  let approximation := fun index : ℕ ↦ (1 / 4 : ℝ) * weight (stride * index)
  have positiveApprox (index : ℕ) : 0 < approximation index := mul_pos (by norm_num) (positiveWeight _)
  have decreasingApprox : Antitone approximation := by
    intro first second comparison
    exact mul_le_mul_of_nonneg_left (decreasing (Nat.mul_le_mul_left _ comparison)) (by norm_num)
  have divergentApprox : ¬ Summable approximation := by
    intro bounded
    apply stride_diverges weight (fun index ↦ (positiveWeight index).le) decreasing diverges stride stridePositive
    simpa [approximation, ← mul_assoc] using bounded.mul_left (4 : ℝ)
  filter_upwards [khintchine approximation positiveApprox decreasingApprox divergentApprox] with alpha allStarts
  obtain ⟨denominator, late, numerator, near⟩ := allStarts (start + 1)
  have denomPositive : 0 < denominator := by omega
  let count := stride * denominator
  have countLate : start ≤ count := by
    have multiple : denominator ≤ stride * denominator := Nat.le_mul_of_pos_left _ stridePositive
    dsimp [count]; omega
  have nearGrid : |(denominator : ℝ) * alpha - numerator| < 1 / (4 * (sequence count : ℝ)) := by
    convert near using 1 <;> dsimp [approximation, weight, count] <;> ring
  refine ⟨count, 1 / (4 * (denominator : ℝ)), 3 / (4 * (denominator : ℝ)), countLate, by positivity, ?_, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · apply (div_le_iff₀ (by positivity)).mpr
    have enough : (1 : ℝ) ≤ denominator := by exact_mod_cast denomPositive
    linarith
  · intro index early
    exact grid_hole alpha denominator (sequence count) (sequence index) numerator denomPositive
      (positive count) (increasing.monotone early.le) nearGrid
  · have identity : (count : ℝ) * (3 / (4 * (denominator : ℝ)) - 1 / (4 * (denominator : ℝ))) =
        (threshold : ℝ) + 1 := by
      dsimp [count, stride]
      push_cast
      field_simp
      <;> ring
    rw [identity]; linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_508456.main := by
  intro khintchine sparse sequence increasing positive
  have stage (threshold start : ℕ) : ∀ᵐ alpha : ℝ ∂volume, ∃ count : ℕ, ∃ left right : ℝ,
      start ≤ count ∧ 0 ≤ left ∧ left ≤ right ∧ right ≤ 1 ∧
      (∀ index < count, Int.fract (alpha * (sequence index : ℝ)) ∉ Set.Ioo left right) ∧
      (threshold : ℝ) < (count : ℝ) * (right - left) := by
    by_cases bounded : Summable (fun index ↦ 1 / (sequence index : ℝ))
    · exact sparse sequence increasing positive bounded threshold start
    · exact divergent_holes khintchine sequence increasing positive bounded threshold start
  have simultaneous := ae_all_iff.mpr (fun threshold ↦ ae_all_iff.mpr (stage threshold))
  filter_upwards [simultaneous] with alpha points
  intro demand _ start
  obtain ⟨threshold, dominates⟩ := exists_nat_ge demand
  obtain ⟨count, left, right, late, lower, ordered, upper, empty, gap⟩ := points threshold start
  refine ⟨count, late, ?_⟩
  let gaps : Set ℝ := {size | ∃ first last : ℝ, 0 ≤ first ∧ first ≤ last ∧ last ≤ 1 ∧
    (∀ index < count, Int.fract (alpha * (sequence index : ℝ)) ∉ Set.Ioo first last) ∧ size = last - first}
  have bounded : BddAbove gaps := by
    refine ⟨1, ?_⟩
    rintro _ ⟨first, last, nonnegative, _, maximal, _, rfl⟩
    linarith
  have member : right - left ∈ gaps := ⟨left, right, lower, ordered, upper, empty, rfl⟩
  change demand < (count : ℝ) * sSup gaps
  exact (dominates.trans_lt gap).trans_le (mul_le_mul_of_nonneg_left (le_csSup bounded member) (Nat.cast_nonneg _))

end OMA.R_mo_508456_R1
