import OMAStatements.S_oeis_a401168

-- uses note #565338

namespace OMA.R_oeis_a401168_R2

open Real OMA.S_oeis_a401168 Finset

def H1 : Prop :=
  let alpha := log (2 + sqrt 3) / 2
  ∀ index : ℕ, index < 390 → ∀ n : ℕ, 0 < n →
    let frac := alpha.convergent index
    let square := (2 * n + 1) ^ 2
    (frac : ℝ) ≤ alpha → frac.den ∣ square → 1 / (4 * (square : ℝ) ^ 2) ≤ alpha - frac

def H2 : Prop :=
  let alpha := log (2 + sqrt 3) / 2
  ∀ index : ℕ, 390 ≤ index → ∀ n : ℕ, 0 < n →
    let frac := alpha.convergent index
    let square := (2 * n + 1) ^ 2
    0 ≤ (frac : ℝ) → (frac : ℝ) ≤ alpha → frac.den ∣ square →
    (∀ m : ℕ, 0 < m → frac.den ∣ (2 * m + 1) ^ 2 → n ≤ m) →
    alpha - frac < 1 / (4 * (square : ℝ) ^ 2) →
    (frac : ℝ) * ((square : ℝ) / 2 * log (((square : ℝ) + 1) / ((square : ℝ) - 1))) ≤ alpha

lemma scaled_series {base : ℝ} (above : 1 < base) :
    HasSum (fun index : ℕ => ((1 / base) ^ 2) ^ index / (2 * (index : ℝ) + 1))
      (base / 2 * log ((base + 1) / (base - 1))) := by
  have basePos : 0 < base := by linarith
  have invPos := one_div_pos.mpr basePos
  have invSmall : 1 / base < 1 := (div_lt_iff₀ basePos).mpr (by linarith)
  have serie := (hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos invPos])).mul_left (base / 2)
  have identity : log (1 + 1 / base) - log (1 - 1 / base) = log ((base + 1) / (base - 1)) := by
    rw [← log_div (by positivity) (sub_pos.mpr invSmall).ne']
    congr 1
    field_simp [basePos.ne', (sub_pos.mpr above).ne']
  rw [← identity]
  have same : (fun index : ℕ => ((1 / base) ^ 2) ^ index / (2 * (index : ℝ) + 1)) =
      fun index : ℕ => base / 2 * (2 * (1 / (2 * (index : ℝ) + 1)) * (1 / base) ^ (2 * index + 1)) := by
    funext index
    rw [pow_succ (1 / base) (2 * index), pow_mul (1 / base) 2 index]
    field_simp [basePos.ne']
  rw [same]
  exact serie

lemma scale_bounds {base : ℝ} (above : 1 < base) :
    1 ≤ base / 2 * log ((base + 1) / (base - 1)) ∧
    base / 2 * log ((base + 1) / (base - 1)) ≤ 1 + 1 / (3 * (base ^ 2 - 1)) := by
  let ratio := (1 / base) ^ 2
  let term (index : ℕ) := ratio ^ index / (2 * (index : ℝ) + 1)
  have basePos : 0 < base := by linarith
  have invPos := one_div_pos.mpr basePos
  have invSmall : 1 / base < 1 := (div_lt_iff₀ basePos).mpr (by linarith)
  have ratioNonneg : 0 ≤ ratio := sq_nonneg _
  have ratioSmall : ratio < 1 := by dsimp [ratio]; nlinarith [mul_pos (sub_pos.mpr invSmall) (show 0 < 1 + 1 / base by positivity)]
  have full : HasSum term (base / 2 * log ((base + 1) / (base - 1))) := scaled_series above
  have tail := (hasSum_nat_add_iff' 1).mpr full
  have geom := (hasSum_geometric_of_lt_one ratioNonneg ratioSmall).mul_left (ratio / 3)
  have dom (index : ℕ) : term (index + 1) ≤ (ratio / 3) * ratio ^ index := by
    dsimp only [term]
    calc ratio ^ (index + 1) / (2 * ((index + 1 : ℕ) : ℝ) + 1) ≤ ratio ^ (index + 1) / 3 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) index]
      _ = _ := by rw [pow_succ]; ring
  have tailBound := hasSum_le dom tail geom
  have baseSq : 0 < base ^ 2 - 1 := by nlinarith [mul_pos (sub_pos.mpr above) (show 0 < base + 1 by positivity)]
  have gap : 1 - ratio = (base ^ 2 - 1) / base ^ 2 := by dsimp [ratio]; field_simp
  have correction : ratio / 3 * (1 - ratio)⁻¹ = 1 / (3 * (base ^ 2 - 1)) := by
    rw [gap]; dsimp [ratio]; field_simp [baseSq.ne', basePos.ne']
  have headSum : (∑ index ∈ range 1, term index) = 1 := by simp [term]
  rw [correction, headSum] at tailBound
  constructor
  · have first := sum_le_hasSum ({0} : Finset ℕ) (fun index _ => show 0 ≤ term index by dsimp [term]; positivity) full
    simpa [term] using first
  · linarith

lemma scale_antitone {small large : ℝ} (above : 1 < small) (ordered : small ≤ large) :
    large / 2 * log ((large + 1) / (large - 1)) ≤ small / 2 * log ((small + 1) / (small - 1)) := by
  apply hasSum_le _ (scaled_series (above.trans_le ordered)) (scaled_series above)
  intro index
  have smallPos : 0 < small := by linarith
  have largePos := smallPos.trans_le ordered
  have inverses := one_div_le_one_div_of_le smallPos ordered
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr

lemma quarter_strip {base alpha frac : ℝ} (big : 9 ≤ base) (alphaBound : alpha < 7 / 10)
    (fracNonneg : 0 ≤ frac) (below : frac ≤ alpha)
    (cross : alpha < frac * (base / 2 * log ((base + 1) / (base - 1)))) :
    alpha - frac < 1 / (4 * base ^ 2) := by
  have bigSq : 81 ≤ base ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr big) (show 0 ≤ base + 9 by linarith)]
  have denPos : 0 < 3 * (base ^ 2 - 1) := by linarith
  have squarePos : 0 < 4 * base ^ 2 := by linarith
  have ceiling := mul_le_mul_of_nonneg_left (scale_bounds (by linarith : 1 < base)).2 fracNonneg
  have widening := mul_le_mul_of_nonneg_right below (one_div_pos.mpr denPos).le
  have gap : alpha - frac < alpha / (3 * (base ^ 2 - 1)) := by
    rw [mul_add, mul_one, mul_one_div] at ceiling
    simp only [mul_one_div] at widening
    linarith
  refine gap.trans ((div_lt_div_iff₀ denPos squarePos).mpr ?_)
  have scaled := mul_lt_mul_of_pos_right alphaBound squarePos
  linarith

lemma test_iff {base : ℝ} (above : 1 < base) (exponent : ℕ) :
    let ratio := (base - 1) / (base + 1)
    2 * ratio ^ exponent / (1 + ratio ^ (2 * exponent)) < 1 / 2 ↔
      log (2 + sqrt 3) / 2 < ((exponent : ℝ) / base) * (base / 2 * log ((base + 1) / (base - 1))) := by
  let ratio := (base - 1) / (base + 1)
  let value := ratio ^ exponent
  have basePos : 0 < base := by linarith
  have ratioPos : 0 < ratio := div_pos (sub_pos.mpr above) (by positivity)
  have ratioSmall : ratio ≤ 1 := (div_le_iff₀ (by positivity : 0 < base + 1)).mpr (by linarith)
  have valueSmall : value ≤ 1 := pow_le_one₀ ratioPos.le ratioSmall
  have valuePos : 0 < value := pow_pos ratioPos _
  have root := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have rootPos := sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  have largePos : 0 < 2 + sqrt 3 := by linarith
  have factorPos : 0 < 2 + sqrt 3 - value := by linarith
  have factorEq : (2 - sqrt 3 - value) * (2 + sqrt 3 - value) = 1 + value ^ 2 - 4 * value := by nlinarith only [root]
  have polynomial : 2 * value / (1 + value ^ 2) < 1 / 2 ↔ value < 2 - sqrt 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    constructor
    · intro accepted
      apply sub_pos.mp
      apply (mul_pos_iff_of_pos_right factorPos).mp
      linarith only [factorEq, accepted]
    · intro below
      linarith only [mul_pos (sub_pos.mpr below) factorPos, factorEq]
  have inverse : 2 - sqrt 3 = (2 + sqrt 3)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff largePos.ne').mpr
    nlinarith only [root]
  have logCriterion : value < (2 + sqrt 3)⁻¹ ↔ log (2 + sqrt 3) < (exponent : ℝ) * log ((base + 1) / (base - 1)) := by
    rw [← log_lt_log_iff valuePos (inv_pos.mpr largePos)]
    dsimp only [value]
    rw [log_pow, show ratio = ((base + 1) / (base - 1))⁻¹ by simp [ratio], log_inv, log_inv]
    constructor <;> intro bound <;> linarith
  have twice : ratio ^ (2 * exponent) = value ^ 2 := by rw [Nat.mul_comm, pow_mul]
  change 2 * value / (1 + ratio ^ (2 * exponent)) < 1 / 2 ↔ _
  rw [twice, polynomial, inverse, logCriterion]
  have cancel : (exponent : ℝ) / base * (base / 2 * log ((base + 1) / (base - 1))) =
      ((exponent : ℝ) * log ((base + 1) / (base - 1))) / 2 := by field_simp [basePos.ne']
  rw [cancel]
  constructor <;> intro bound <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401168.main := by
  classical
  intro initial later n nPos
  let square (index : ℕ) := (2 * index + 1) ^ 2
  let base := square n
  let alpha := log (2 + sqrt 3) / 2
  let scale (value : ℝ) := value / 2 * log ((value + 1) / (value - 1))
  have nine (index : ℕ) (pos : 0 < index) : 9 ≤ square index := by
    dsimp [square]; have large : 3 ≤ 2 * index + 1 := by omega
    exact pow_le_pow_left' large 2
  have big : (9 : ℝ) ≤ base := by exact_mod_cast nine n nPos
  have above : (1 : ℝ) < base := by linarith
  have basePos : (0 : ℝ) < base := by linarith
  have alphaPos : 0 < alpha := by dsimp [alpha]; apply div_pos (log_pos _) (by norm_num); linarith [sqrt_nonneg 3]
  have alphaBound : alpha < 7 / 10 := by
    have short : sqrt (3 : ℝ) < 2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have limit := log_lt_log (by positivity : 0 < 2 + sqrt 3) (by linarith : 2 + sqrt 3 < 4)
    rw [log_four_eq] at limit
    dsimp [alpha]; linarith [log_two_lt_d9]
  have model : x n = ((base : ℝ) - 1) / ((base : ℝ) + 1) := by
    dsimp [x, base, square]; push_cast
    field_simp; ring
  have criterion (exponent : ℕ) :
      2 * x n ^ exponent / (1 + x n ^ (2 * exponent)) < 1 / 2 ↔
      alpha < ((exponent : ℝ) / base) * scale base := by
    rw [model]; exact test_iff above exponent
  have predicted : log (2 + sqrt 3) * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2) = alpha * base := by
    dsimp [alpha, base, square]; push_cast; ring
  rw [predicted]
  constructor
  · apply (criterion _).mpr
    have rate : alpha < ((⌊alpha * base⌋₊ + 1 : ℕ) : ℝ) / base := by
      apply (lt_div_iff₀ basePos).mpr
      push_cast; exact Nat.lt_floor_add_one _
    have scaleLow : 1 ≤ scale base := (scale_bounds above).1
    exact rate.trans_le (le_mul_of_one_le_right (by positivity) scaleLow)
  · intro exponent accepted
    by_contra! early
    have cap : exponent ≤ ⌊alpha * base⌋₊ := by omega
    let frac : ℚ := (exponent : ℚ) / base
    have fracCast : (frac : ℝ) = (exponent : ℝ) / base := by simp [frac]
    have fracNonneg : 0 ≤ (frac : ℝ) := by rw [fracCast]; positivity
    have fracBelow : (frac : ℝ) ≤ alpha := by
      rw [fracCast, div_le_iff₀ basePos]
      exact (Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity))
    have crosses : alpha < (frac : ℝ) * scale base := by rw [fracCast]; exact (criterion exponent).mp accepted
    have strip := quarter_strip big alphaBound fracNonneg fracBelow crosses
    have denDiv : frac.den ∣ base := by
      apply Int.natCast_dvd_natCast.mp
      simpa [frac, Rat.divInt_eq_div] using (Rat.den_dvd (exponent : ℤ) (base : ℤ))
    have denLe : (frac.den : ℝ) ≤ base := by
      exact_mod_cast Nat.le_of_dvd (by exact_mod_cast basePos) denDiv
    have denPos : (0 : ℝ) < frac.den := by exact_mod_cast frac.pos
    have legendre : abs (alpha - (frac : ℝ)) < 1 / (2 * (frac.den : ℝ) ^ 2) := by
      rw [abs_of_nonneg (sub_nonneg.mpr fracBelow)]
      apply strip.trans_le (one_div_le_one_div_of_le (by positivity) _)
      have sqLe := pow_le_pow_left₀ denPos.le denLe 2
      nlinarith only [sqLe, sq_nonneg (base : ℝ)]
    obtain ⟨index, identified⟩ := Real.exists_rat_eq_convergent legendre
    by_cases first : index < 390
    · have exclude := initial index first n nPos
      rw [← identified] at exclude
      exact (not_lt_of_ge (exclude fracBelow denDiv)) strip
    · have existsFirst : ∃ m : ℕ, 0 < m ∧ frac.den ∣ square m := ⟨n, nPos, denDiv⟩
      let least := Nat.find existsFirst
      have good : 0 < least ∧ frac.den ∣ square least := Nat.find_spec existsFirst
      have minimal (m : ℕ) (pos : 0 < m) (divides : frac.den ∣ square m) : least ≤ m := Nat.find_min' existsFirst ⟨pos, divides⟩
      have smallBase : (square least : ℝ) ≤ base := by
        have le := minimal n nPos denDiv
        change ((square least : ℕ) : ℝ) ≤ (square n : ℕ)
        exact_mod_cast (show square least ≤ square n by dsimp [square]; gcongr)
      have smallBig : (9 : ℝ) ≤ square least := by exact_mod_cast nine least good.1
      have stripFirst : alpha - frac < 1 / (4 * (square least : ℝ) ^ 2) := by
        apply strip.trans_le (one_div_le_one_div_of_le (by positivity) _)
        gcongr
      have check := later index (by omega) least good.1
      rw [← identified] at check
      have safe : (frac : ℝ) * scale (square least) ≤ alpha := check fracNonneg fracBelow good.2 minimal stripFirst
      have shrink : scale base ≤ scale (square least) := scale_antitone (by linarith) smallBase
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left shrink fracNonneg).trans safe)) crosses

end OMA.R_oeis_a401168_R2
