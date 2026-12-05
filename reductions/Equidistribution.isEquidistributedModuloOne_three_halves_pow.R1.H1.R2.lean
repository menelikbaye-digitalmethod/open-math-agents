import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1

/-! # A six-sector counting criterion for powers of 3/2

Split each sixth of the circle into `width` half-open cells. At a fixed column let `C₀,…,C₅`
count the six cells. At every frequency coprime to 6 the vertex weights differ by powers of a
primitive sixth root `z`, so their sum factors into the two integer contrasts `A + z B` given
in `H1` and `H2`. Rounding the orbit to the cell vertices costs at most `2πh/(6 width)` per
term. Only sublinear growth of the two contrasts is assumed; neither uniform cell frequencies
nor cancellation at frequencies divisible by 2 or 3 is assumed or proved here. -/

namespace OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R2

open Filter Finset
open scoped Topology

def H1 : Prop := ∀ width column : ℕ, 0 < width → column < width →
  let bucket := fun index : ℕ => (6 * width * 3 ^ index / 2 ^ index) % (6 * width)
  let count := fun sector length : ℕ =>
    ((range length).filter fun index => bucket index = column + sector * width).card
  ∀ scale : ℕ, ∃ cutoff : ℕ, ∀ length ≥ cutoff,
    scale * ((count 0 length : ℤ) + count 5 length - count 3 length - count 2 length).natAbs ≤ length

def H2 : Prop := ∀ width column : ℕ, 0 < width → column < width →
  let bucket := fun index : ℕ => (6 * width * 3 ^ index / 2 ^ index) % (6 * width)
  let count := fun sector length : ℕ =>
    ((range length).filter fun index => bucket index = column + sector * width).card
  ∀ scale : ℕ, ∃ cutoff : ℕ, ∀ length ≥ cutoff,
    scale * ((count 1 length : ℤ) + count 2 length - count 4 length - count 5 length).natAbs ≤ length

theorem sixth_relations (freq : ℕ) (notEven : ¬ 2 ∣ freq) (notThird : ¬ 3 ∣ freq) :
    let factor : ℂ := 2 * Real.pi * Complex.I * freq
    let root := Complex.exp (factor / 6)
    root ^ 3 = -1 ∧ root ^ 2 = root - 1 := by
  let base : ℂ := 2 * Real.pi * Complex.I
  let root := Complex.exp (base * freq / 6)
  change root ^ 3 = -1 ∧ root ^ 2 = root - 1
  have power (degree : ℕ) : root ^ degree = Complex.exp (base * freq * degree / 6) := by
    dsimp only [root]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have oddNat : freq = 2 * (freq / 2) + 1 := by omega
  have oddCast : (freq : ℂ) = 2 * ((freq / 2 : ℕ) : ℂ) + 1 := by exact_mod_cast oddNat
  have cubic : root ^ 3 = -1 := by
    rw [power]; norm_num only [Nat.cast_ofNat]
    have angle : base * freq * 3 / 6 = ((freq / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      dsimp only [base]; rw [oddCast]; ring
    rw [angle, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  have nonzero : base ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have notMinus : root ≠ -1 := by
    intro equal
    have square : root ^ 2 = 1 := by rw [equal]; norm_num
    rw [power] at square
    obtain ⟨multiple, equation⟩ := Complex.exp_eq_one_iff.mp square
    have castEq : (freq : ℂ) = 3 * (multiple : ℂ) := by
      apply mul_left_cancel₀ nonzero
      dsimp only [base] at equation ⊢
      norm_num only [Nat.cast_ofNat] at equation
      linear_combination 3 * equation
    have intEq : (freq : ℤ) = 3 * multiple := by exact_mod_cast castEq
    omega
  have product : (root + 1) * (root ^ 2 - root + 1) = 0 := by linear_combination cubic
  have quad := (mul_eq_zero.mp product).resolve_left (fun bad => notMinus (by linear_combination bad))
  exact ⟨cubic, by linear_combination quad⟩

theorem six_sum (root : ℂ) (cubic : root ^ 3 = -1) (quad : root ^ 2 = root - 1)
    (count : ℕ → ℂ) :
    ∑ sector ∈ range 6, count sector * root ^ sector =
      (count 0 + count 5 - count 3 - count 2) + root * (count 1 + count 2 - count 4 - count 5) := by
  have fourth : root ^ 4 = -root := by calc
    root ^ 4 = root ^ 3 * root := by ring
    _ = -root := by rw [cubic]; ring
  have fifth : root ^ 5 = 1 - root := by calc
    root ^ 5 = root ^ 3 * root ^ 2 := by ring
    _ = 1 - root := by rw [cubic, quad]; ring
  simp [sum_range_succ, cubic, quad, fourth, fifth]; ring

theorem integer_mean {contrast : ℕ → ℤ}
    (estimate : ∀ scale : ℕ, ∃ cutoff : ℕ, ∀ length ≥ cutoff, scale * (contrast length).natAbs ≤ length) :
    Tendsto (fun length : ℕ => (contrast length : ℂ) / length) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro epsilon positive
  obtain ⟨scale, large⟩ := exists_nat_gt (1 / epsilon)
  obtain ⟨cutoff, bound⟩ := estimate scale
  refine ⟨max 1 cutoff, fun length after => ?_⟩
  have lengthPos : (0 : ℝ) < length := by exact_mod_cast (show 0 < length by omega)
  have realBound : (scale : ℝ) * ((contrast length).natAbs : ℝ) ≤ length := by
    exact_mod_cast bound length (le_trans (le_max_right _ _) after)
  have scalePos : (0 : ℝ) < scale := lt_trans (by positivity : (0 : ℝ) < 1 / epsilon) large
  rw [dist_zero_right, norm_div, Complex.norm_natCast, Complex.norm_intCast]
  have eqAbs : ((contrast length).natAbs : ℝ) = |(contrast length : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← eqAbs, div_lt_iff₀ lengthPos]
  have reciprocal : (1 : ℝ) < scale * epsilon := (div_lt_iff₀ positive).mp large
  calc
    _ ≤ (length : ℝ) / scale := (le_div_iff₀ scalePos).mpr (by linarith only [realBound])
    _ < epsilon * length := (div_lt_iff₀ scalePos).mpr (by nlinarith [mul_lt_mul_of_pos_right reciprocal lengthPos])

theorem block_sum (weight : ℕ → ℂ) (sectors width : ℕ) :
    ∑ cell ∈ range (sectors * width), weight cell =
      ∑ sector ∈ range sectors, ∑ column ∈ range width, weight (column + sector * width) := by
  induction sectors with
  | zero => simp
  | succ earlier induction =>
    rw [Nat.succ_mul, sum_range_add, induction, sum_range_succ]
    congr 1; apply sum_congr rfl; intro column _; rw [Nat.add_comm]

theorem grid_mean (first : H1) (second : H2) (freq width : ℕ)
    (notEven : ¬ 2 ∣ freq) (notThird : ¬ 3 ∣ freq) (widthPos : 0 < width) :
    let bucket := fun index : ℕ => (6 * width * 3 ^ index / 2 ^ index) % (6 * width)
    let vertex := fun cell : ℕ => Complex.exp (2 * Real.pi * Complex.I * freq * cell / (6 * (width : ℂ)))
    Tendsto (fun length : ℕ => (∑ index ∈ range length, vertex (bucket index)) / (length : ℂ)) atTop (𝓝 0) := by
  let bucket := fun index : ℕ => (6 * width * 3 ^ index / 2 ^ index) % (6 * width)
  let factor : ℂ := 2 * Real.pi * Complex.I * freq
  let root := Complex.exp (factor / 6)
  let vertex := fun cell : ℕ => Complex.exp (factor * cell / (6 * (width : ℂ)))
  let count := fun column sector length : ℕ =>
    ((range length).filter fun index => bucket index = column + sector * width).card
  let firstCount := fun column length : ℕ =>
    (count column 0 length : ℤ) + count column 5 length - count column 3 length - count column 2 length
  let secondCount := fun column length : ℕ =>
    (count column 1 length : ℤ) + count column 2 length - count column 4 length - count column 5 length
  change Tendsto (fun length : ℕ => (∑ index ∈ range length, vertex (bucket index)) / (length : ℂ)) atTop (𝓝 0)
  have powers : root ^ 3 = -1 ∧ root ^ 2 = root - 1 := sixth_relations freq notEven notThird
  have widthNZ : (width : ℂ) ≠ 0 := by exact_mod_cast widthPos.ne'
  have split (column sector : ℕ) : vertex (column + sector * width) = vertex column * root ^ sector := by
    dsimp only [vertex, root]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
    push_cast; field_simp
  have grouped (length : ℕ) : (∑ index ∈ range length, vertex (bucket index)) / (length : ℂ) =
      ∑ column ∈ range width, vertex column *
        ((firstCount column length : ℂ) / length + root * ((secondCount column length : ℂ) / length)) := by
    have maps : ∀ index ∈ range length, bucket index ∈ range (6 * width) :=
      fun index _ => mem_range.mpr (Nat.mod_lt _ (by omega))
    have fibers := (Finset.sum_fiberwise_of_maps_to' maps vertex).symm
    simp only [sum_const, nsmul_eq_mul] at fibers
    have total : ∑ index ∈ range length, vertex (bucket index) =
        ∑ column ∈ range width, vertex column *
          ((firstCount column length : ℂ) + root * (secondCount column length : ℂ)) := by
      rw [fibers, block_sum _ 6 width, Finset.sum_comm]
      apply sum_congr rfl; intro column _
      change ∑ sector ∈ range 6, (count column sector length : ℂ) * vertex (column + sector * width) = _
      have term (sector : ℕ) : (count column sector length : ℂ) * vertex (column + sector * width) =
          vertex column * ((count column sector length : ℂ) * root ^ sector) := by rw [split]; ring
      simp_rw [term, ← Finset.mul_sum]; rw [six_sum root powers.1 powers.2]
      dsimp only [firstCount, secondCount]; push_cast; ring
    rw [total, Finset.sum_div]; apply sum_congr rfl; intro column _; ring
  have single (column : ℕ) (member : column ∈ range width) :
      Tendsto (fun length : ℕ => vertex column *
        ((firstCount column length : ℂ) / length + root * ((secondCount column length : ℂ) / length))) atTop (𝓝 0) := by
    have left := integer_mean (contrast := firstCount column) (first width column widthPos (mem_range.mp member))
    have right := integer_mean (contrast := secondCount column) (second width column widthPos (mem_range.mp member))
    simpa using (left.add (right.const_mul root)).const_mul (vertex column)
  simp_rw [grouped]
  simpa using tendsto_finsetSum (range width) single

theorem floor_distance (mesh numerator denominator : ℕ) (meshPos : 0 < mesh) (denPos : 0 < denominator) :
    |(numerator : ℝ) / denominator - ((mesh * numerator / denominator : ℕ) : ℝ) / mesh| ≤ 1 / (mesh : ℝ) := by
  have denR : (0 : ℝ) < denominator := by exact_mod_cast denPos
  have meshR : (0 : ℝ) < mesh := by exact_mod_cast meshPos
  have total : ((mesh * numerator % denominator : ℕ) : ℝ) + (denominator : ℝ) *
      ((mesh * numerator / denominator : ℕ) : ℝ) = (mesh : ℝ) * numerator := by
    exact_mod_cast Nat.mod_add_div (mesh * numerator) denominator
  have remainder : ((mesh * numerator % denominator : ℕ) : ℝ) ≤ denominator := by
    exact_mod_cast (Nat.mod_lt (mesh * numerator) denPos).le
  have distance : (numerator : ℝ) / denominator - ((mesh * numerator / denominator : ℕ) : ℝ) / mesh =
      (((mesh * numerator % denominator : ℕ) : ℝ) / denominator) / mesh := by
    field_simp; linarith only [total]
  rw [distance, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ((div_le_one denR).mpr remainder) meshR.le

theorem residue_phase (freq value mesh : ℕ) (positive : 0 < mesh) :
    Complex.exp (2 * Real.pi * Complex.I * freq * value / (mesh : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * freq * ((value % mesh : ℕ) : ℂ) / (mesh : ℂ)) := by
  let base : ℂ := 2 * Real.pi * Complex.I
  have meshNZ : (mesh : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  have split : (value : ℂ) = ((value % mesh : ℕ) : ℂ) + (mesh : ℂ) * ((value / mesh : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div value mesh).symm
  have angle : base * freq * value / mesh = base * freq * ((value % mesh : ℕ) : ℂ) / mesh +
      ((freq * (value / mesh) : ℕ) : ℂ) * base := by
    conv_lhs => rw [split]
    push_cast; field_simp
  change Complex.exp (base * freq * value / mesh) = _
  rw [angle, Complex.exp_add]; dsimp only [base]; rw [Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem phase_distance (freq : ℕ) (actual rounded : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * freq * (actual : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * freq * (rounded : ℂ))‖ ≤
      (2 * Real.pi * (freq : ℝ)) * |actual - rounded| := by
  let scale : ℝ := 2 * Real.pi * freq
  have rep (value : ℝ) : 2 * (Real.pi : ℂ) * Complex.I * freq * (value : ℂ) =
      Complex.I * ((scale * value : ℝ) : ℂ) := by dsimp only [scale]; push_cast; ring
  rw [rep, rep]
  have factor : Complex.exp (Complex.I * ((scale * actual : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((scale * rounded : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((scale * rounded : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((scale * (actual - rounded) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [factor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  calc
    _ ≤ ‖scale * (actual - rounded)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp [scale]; positivity : 0 ≤ scale)]

theorem mean_distance (actual rounded : ℕ → ℂ) (bound : ℝ) (close : ∀ index, ‖actual index - rounded index‖ ≤ bound)
    (length : ℕ) (positive : 0 < length) :
    ‖(∑ index ∈ range length, actual index) / (length : ℂ) -
      (∑ index ∈ range length, rounded index) / (length : ℂ)‖ ≤ bound := by
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (show (0 : ℝ) < length by exact_mod_cast positive)).mpr
  calc
    _ ≤ ∑ index ∈ range length, ‖actual index - rounded index‖ := norm_sum_le _ _
    _ ≤ ∑ _index ∈ range length, bound := sum_le_sum fun index _ => close index
    _ = bound * length := by simp [mul_comm]

theorem main : H1 → H2 → OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1.H1 := by
  intro first second freq _ notEven notThird
  let scale : ℝ := 2 * Real.pi * freq
  let factor : ℂ := 2 * Real.pi * Complex.I * freq
  let actual := fun index : ℕ => Complex.exp (factor * (((3 / 2 : ℝ) ^ index : ℝ) : ℂ))
  change Tendsto (fun length : ℕ => (∑ index ∈ range length, actual index) / (length : ℂ)) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro epsilon positive
  obtain ⟨cut, large⟩ := exists_nat_gt (2 * scale / epsilon)
  let width := cut + 1
  let mesh := 6 * width
  have widthPos : 0 < width := Nat.succ_pos _
  have meshPos : 0 < mesh := Nat.mul_pos (by decide) widthPos
  have meshR : (0 : ℝ) < mesh := by exact_mod_cast meshPos
  have cutLe : cut ≤ mesh := by dsimp only [mesh, width]; omega
  have small : scale * (1 / (mesh : ℝ)) < epsilon / 2 := by
    have feasible := lt_of_lt_of_le ((div_lt_iff₀ positive).mp large)
      (mul_le_mul_of_nonneg_right (show (cut : ℝ) ≤ mesh by exact_mod_cast cutLe) positive.le)
    rw [mul_one_div, div_lt_iff₀ meshR]; linarith only [feasible]
  let level := fun index : ℕ => mesh * 3 ^ index / 2 ^ index
  let rounded := fun index : ℕ => Complex.exp (factor * ((level index % mesh : ℕ) : ℂ) / (mesh : ℂ))
  have grid : Tendsto (fun length : ℕ => (∑ index ∈ range length, rounded index) / (length : ℂ)) atTop (𝓝 0) := by
    simpa only [rounded, level, mesh, factor, Nat.cast_mul, Nat.cast_ofNat] using
      grid_mean first second freq width notEven notThird widthPos
  have close (index : ℕ) : ‖actual index - rounded index‖ ≤ scale * (1 / (mesh : ℝ)) := by
    have vertexEq : rounded index = Complex.exp (factor * ((((level index : ℝ) / mesh : ℝ)) : ℂ)) := by
      dsimp only [rounded]; rw [← residue_phase freq (level index) mesh meshPos]; push_cast; congr 1; ring
    rw [vertexEq]
    refine (phase_distance freq ((3 / 2 : ℝ) ^ index) ((level index : ℝ) / mesh)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [level, div_pow, Nat.cast_pow, Nat.cast_ofNat] using
      floor_distance mesh (3 ^ index) (2 ^ index) meshPos (by positivity)
  obtain ⟨cutoff, gridSmall⟩ := Metric.tendsto_atTop.mp grid (epsilon / 2) (by positivity)
  refine ⟨max 1 cutoff, fun length after => ?_⟩
  have lengthPos : 0 < length := by omega
  have error := mean_distance actual rounded _ close length lengthPos
  have atGrid := gridSmall length (le_trans (le_max_right _ _) after)
  rw [dist_zero_right] at atGrid ⊢
  let rawMean := (∑ index ∈ range length, actual index) / (length : ℂ)
  let gridMean := (∑ index ∈ range length, rounded index) / (length : ℂ)
  have triangle : ‖rawMean‖ ≤ ‖rawMean - gridMean‖ + ‖gridMean‖ := by
    simpa only [sub_add_cancel] using norm_add_le (rawMean - gridMean) gridMean
  exact lt_of_le_of_lt triangle (by linarith only [error, atGrid, small])

end OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R2
