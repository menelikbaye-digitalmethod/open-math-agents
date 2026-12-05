import OMAStatements.S_mo_173442
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_mo_173442_R1

open OMA.S_mo_173442

/-!
# Reduction of `mo-173442` (Base-11 Change of `√2` Is Transcendental)

We prove unconditionally that `thetaEleven` is **irrational** and **omits the digit `10` in base 11**,
and reduce `Transcendental ℚ thetaEleven` (`H1 → H2 → main`) to minimal digit-existence weakenings
of Borel's base-11 normality conjecture for quadratic (`H1`) and higher-degree (`H2`) algebraic
irrationals (completely eliminating `thetaEleven`, `Real.sqrt 2`, `decimalDigit`, and `∑'`).
-/

/-- Every decimal digit of `√2` lies in `[0, 9]`. -/
lemma decimalDigit_bounds (n : ℕ) : 0 ≤ decimalDigit n ∧ decimalDigit n ≤ 9 := by
  dsimp only [decimalDigit]
  have h1 : 0 ≤ ⌊(10 : ℝ) ^ (n + 1) * Real.sqrt 2⌋ % 10 := Int.emod_nonneg _ (by decide)
  have h2 : ⌊(10 : ℝ) ^ (n + 1) * Real.sqrt 2⌋ % 10 < 10 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- Telescoping characterization of the `n`-th decimal digit of `√2`. -/
lemma decimalDigit_eq_sub (n : ℕ) :
    decimalDigit n = ⌊(10 : ℝ) ^ (n + 1) * Real.sqrt 2⌋ - 10 * ⌊(10 : ℝ) ^ n * Real.sqrt 2⌋ := by
  set a : ℤ := ⌊(10 : ℝ) ^ (n + 1) * Real.sqrt 2⌋
  set b : ℤ := ⌊(10 : ℝ) ^ n * Real.sqrt 2⌋
  have hlb : 10 * b ≤ a := by
    refine Int.le_floor.mpr ?_
    have h1 : (b : ℝ) ≤ (10 : ℝ) ^ n * Real.sqrt 2 := Int.floor_le _
    push_cast
    rw [pow_succ']
    linarith
  have hub : a < 10 * b + 10 := by
    refine Int.floor_lt.mpr ?_
    have h1 : (10 : ℝ) ^ n * Real.sqrt 2 < (b : ℝ) + 1 := Int.lt_floor_add_one _
    push_cast
    rw [pow_succ']
    linarith
  have hrew : a = (a - 10 * b) + 10 * b := by omega
  dsimp only [decimalDigit]
  change a % 10 = a - 10 * b
  conv_lhs => rw [hrew]
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- `⌊√2⌋ = 1`. -/
lemma floor_sqrt_two : ⌊Real.sqrt 2⌋ = 1 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact h1
  · have h2 : Real.sqrt 2 < 2 := by
      have : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- Exact telescoping formula for the partial sums of the decimal expansion of `√2`. -/
lemma partial_sum_sqrt_two (N : ℕ) :
    1 + ∑ n ∈ Finset.range N, (decimalDigit n : ℝ) / (10 : ℝ) ^ (n + 1) =
      (⌊(10 : ℝ) ^ N * Real.sqrt 2⌋ : ℝ) / (10 : ℝ) ^ N := by
  induction N with
  | zero =>
    simp [floor_sqrt_two]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, decimalDigit_eq_sub N]
    push_cast
    have h10 : (10 : ℝ) ^ N ≠ 0 := by positivity
    rw [pow_succ']
    field_simp
    ring

/-- The decimal digit series converges to `√2 - 1`. -/
lemma hasSum_decimalDigit_sqrt_two :
    HasSum (fun n : ℕ => (decimalDigit n : ℝ) / (10 : ℝ) ^ (n + 1)) (Real.sqrt 2 - 1) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hfn : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (decimalDigit n : ℝ) / (10 : ℝ) ^ (n + 1) =
          (⌊(10 : ℝ) ^ N * Real.sqrt 2⌋ : ℝ) / (10 : ℝ) ^ N - 1 := by
      intro N
      linarith [partial_sum_sqrt_two N]
    simp_rw [hfn]
    have hlo : ∀ N : ℕ, Real.sqrt 2 - 1 - (1 / 10 : ℝ) ^ N ≤
        (⌊(10 : ℝ) ^ N * Real.sqrt 2⌋ : ℝ) / (10 : ℝ) ^ N - 1 := by
      intro N
      have hpos : (0 : ℝ) < (10 : ℝ) ^ N := by positivity
      have hlt : (10 : ℝ) ^ N * Real.sqrt 2 < (⌊(10 : ℝ) ^ N * Real.sqrt 2⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hdiv : ((10 : ℝ) ^ N * Real.sqrt 2 - 1) / (10 : ℝ) ^ N ≤
          (⌊(10 : ℝ) ^ N * Real.sqrt 2⌋ : ℝ) / (10 : ℝ) ^ N :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
      have heq : ((10 : ℝ) ^ N * Real.sqrt 2 - 1) / (10 : ℝ) ^ N =
          Real.sqrt 2 - (1 / 10 : ℝ) ^ N := by
        rw [one_div_pow]
        field_simp
      linarith
    have hhi : ∀ N : ℕ,
        (⌊(10 : ℝ) ^ N * Real.sqrt 2⌋ : ℝ) / (10 : ℝ) ^ N - 1 ≤ Real.sqrt 2 - 1 := by
      intro N
      have hpos : (0 : ℝ) < (10 : ℝ) ^ N := by positivity
      have hle : (⌊(10 : ℝ) ^ N * Real.sqrt 2⌋ : ℝ) ≤ (10 : ℝ) ^ N * Real.sqrt 2 :=
        Int.floor_le _
      have hdiv : (⌊(10 : ℝ) ^ N * Real.sqrt 2⌋ : ℝ) / (10 : ℝ) ^ N ≤
          ((10 : ℝ) ^ N * Real.sqrt 2) / (10 : ℝ) ^ N :=
        div_le_div_of_nonneg_right hle (le_of_lt hpos)
      have heq : ((10 : ℝ) ^ N * Real.sqrt 2) / (10 : ℝ) ^ N = Real.sqrt 2 := by field_simp
      linarith
    have ht_lo : Filter.Tendsto (fun N : ℕ => Real.sqrt 2 - 1 - (1 / 10 : ℝ) ^ N)
        Filter.atTop (nhds (Real.sqrt 2 - 1)) := by
      simpa using (tendsto_const_nhds (x := Real.sqrt 2 - 1)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 10 : ℝ) < 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lo tendsto_const_nhds hlo hhi
  · intro n
    have h0 : (0 : ℝ) ≤ (decimalDigit n : ℝ) := by exact_mod_cast (decimalDigit_bounds n).1
    positivity

/-- Summability of the base-11 digit series defining `thetaEleven`. -/
lemma summable_thetaEleven :
    Summable (fun n : ℕ => (decimalDigit n : ℝ) / (11 : ℝ) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => (9 / 11 : ℝ) * (1 / 11 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 11 : ℝ) < 1)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeom
  · have h0 : (0 : ℝ) ≤ (decimalDigit n : ℝ) := by exact_mod_cast (decimalDigit_bounds n).1
    positivity
  · have h9 : (decimalDigit n : ℝ) ≤ 9 := by exact_mod_cast (decimalDigit_bounds n).2
    have hpos : (0 : ℝ) < (11 : ℝ) ^ (n + 1) := by positivity
    calc
      (decimalDigit n : ℝ) / (11 : ℝ) ^ (n + 1)
          ≤ 9 / (11 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right h9 (le_of_lt hpos)
      _ = (9 / 11 : ℝ) * (1 / 11 : ℝ) ^ n := by
            rw [pow_succ', one_div_pow]
            ring

/-- `1 ≤ thetaEleven` (in particular `0 < thetaEleven`). -/
lemma one_le_thetaEleven : 1 ≤ thetaEleven := by
  dsimp only [thetaEleven]
  have hnonneg : 0 ≤ ∑' n : ℕ, (decimalDigit n : ℝ) / (11 : ℝ) ^ (n + 1) := by
    refine tsum_nonneg fun n => ?_
    have h0 : (0 : ℝ) ≤ (decimalDigit n : ℝ) := by exact_mod_cast (decimalDigit_bounds n).1
    positivity
  linarith

/-- Exact base-11 digit recovery: for every `N`, the `(N+1)`-st base-11 digit of `thetaEleven`
equals `decimalDigit N`. -/
lemma thetaEleven_base11_digit (N : ℕ) :
    ⌊(11 : ℝ) ^ (N + 1) * thetaEleven⌋ % 11 = decimalDigit N := by
  have hsplit := summable_thetaEleven.sum_add_tsum_nat_add (N + 1)
  have htheta : (11 : ℝ) ^ (N + 1) * thetaEleven =
      ((11 ^ (N + 1) + ∑ n ∈ Finset.range (N + 1), decimalDigit n * 11 ^ (N - n) : ℤ) : ℝ) +
      ∑' k : ℕ, (decimalDigit (k + (N + 1)) : ℝ) / (11 : ℝ) ^ (k + 1) := by
    dsimp only [thetaEleven]
    rw [← hsplit, mul_add, mul_one, mul_add, Finset.mul_sum, ← tsum_mul_left]
    have hsum_eq :
        ∑ n ∈ Finset.range (N + 1), (11 : ℝ) ^ (N + 1) * ((decimalDigit n : ℝ) / (11 : ℝ) ^ (n + 1)) =
        ((∑ n ∈ Finset.range (N + 1), decimalDigit n * 11 ^ (N - n) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hpow : (11 : ℝ) ^ (N + 1) = (11 : ℝ) ^ (n + 1) * (11 : ℝ) ^ (N - n) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      have hne : (11 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp
    have htsum_eq :
        (∑' k : ℕ, (11 : ℝ) ^ (N + 1) * ((decimalDigit (k + (N + 1)) : ℝ) / (11 : ℝ) ^ (k + (N + 1) + 1))) =
        ∑' k : ℕ, (decimalDigit (k + (N + 1)) : ℝ) / (11 : ℝ) ^ (k + 1) := by
      congr 1
      ext k
      have hpow : (11 : ℝ) ^ (k + (N + 1) + 1) = (11 : ℝ) ^ (N + 1) * (11 : ℝ) ^ (k + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      have hne : (11 : ℝ) ^ (N + 1) ≠ 0 := by positivity
      field_simp
    rw [hsum_eq, htsum_eq]
    push_cast
    ring
  have htail_nonneg : 0 ≤ ∑' k : ℕ, (decimalDigit (k + (N + 1)) : ℝ) / (11 : ℝ) ^ (k + 1) := by
    refine tsum_nonneg fun k => ?_
    have h0 : (0 : ℝ) ≤ (decimalDigit (k + (N + 1)) : ℝ) := by
      exact_mod_cast (decimalDigit_bounds _).1
    positivity
  have htail_lt1 : ∑' k : ℕ, (decimalDigit (k + (N + 1)) : ℝ) / (11 : ℝ) ^ (k + 1) < 1 := by
    have hgeom : Summable (fun k : ℕ => (9 / 11 : ℝ) * (1 / 11 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 11 : ℝ) < 1)).mul_left _
    have hsum_tail : Summable (fun k : ℕ => (decimalDigit (k + (N + 1)) : ℝ) / (11 : ℝ) ^ (k + 1)) := by
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
      · have h0 : (0 : ℝ) ≤ (decimalDigit (k + (N + 1)) : ℝ) := by
          exact_mod_cast (decimalDigit_bounds _).1
        positivity
      · have h9 : (decimalDigit (k + (N + 1)) : ℝ) ≤ 9 := by
          exact_mod_cast (decimalDigit_bounds _).2
        have hpos : (0 : ℝ) < (11 : ℝ) ^ (k + 1) := by positivity
        calc
          (decimalDigit (k + (N + 1)) : ℝ) / (11 : ℝ) ^ (k + 1)
              ≤ 9 / (11 : ℝ) ^ (k + 1) := div_le_div_of_nonneg_right h9 (le_of_lt hpos)
          _ = (9 / 11 : ℝ) * (1 / 11 : ℝ) ^ k := by
                rw [pow_succ', one_div_pow]
                ring
    have hle : ∑' k : ℕ, (decimalDigit (k + (N + 1)) : ℝ) / (11 : ℝ) ^ (k + 1) ≤
        ∑' k : ℕ, (9 / 11 : ℝ) * (1 / 11 : ℝ) ^ k := by
      refine hsum_tail.tsum_le_tsum (fun k => ?_) hgeom
      have h9 : (decimalDigit (k + (N + 1)) : ℝ) ≤ 9 := by exact_mod_cast (decimalDigit_bounds _).2
      have hpos : (0 : ℝ) < (11 : ℝ) ^ (k + 1) := by positivity
      calc
        (decimalDigit (k + (N + 1)) : ℝ) / (11 : ℝ) ^ (k + 1)
            ≤ 9 / (11 : ℝ) ^ (k + 1) := div_le_div_of_nonneg_right h9 (le_of_lt hpos)
        _ = (9 / 11 : ℝ) * (1 / 11 : ℝ) ^ k := by
              rw [pow_succ', one_div_pow]
              ring
    have htsum_val : ∑' k : ℕ, (9 / 11 : ℝ) * (1 / 11 : ℝ) ^ k = 9 / 10 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 11 : ℝ) < 1)]
      norm_num
    linarith
  have hfloor : ⌊(11 : ℝ) ^ (N + 1) * thetaEleven⌋ =
      11 ^ (N + 1) + ∑ n ∈ Finset.range (N + 1), decimalDigit n * 11 ^ (N - n) := by
    rw [htheta, Int.floor_eq_iff]
    exact ⟨by linarith, by linarith⟩
  rw [hfloor, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have hdvd_prefix : (11 : ℤ) ∣ 11 ^ (N + 1) + ∑ n ∈ Finset.range N, decimalDigit n * 11 ^ (N - n) := by
    refine dvd_add ?_ ?_
    · rw [pow_succ']
      exact dvd_mul_right 11 _
    · refine Finset.dvd_sum fun n hn => ?_
      have hlt : n < N := Finset.mem_range.mp hn
      have hsub : 1 ≤ N - n := by omega
      have hpow : (11 : ℤ) ^ (N - n) = 11 * 11 ^ (N - n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hpow]
      exact ⟨decimalDigit n * 11 ^ (N - n - 1), by ring⟩
  obtain ⟨Q, hQ⟩ := hdvd_prefix
  rw [← add_assoc, hQ, mul_comm (11 : ℤ) Q, add_comm, Int.add_mul_emod_self_right]
  have hb := decimalDigit_bounds N
  exact Int.emod_eq_of_lt hb.1 (by omega)

/-- `thetaEleven` never contains the digit `10` in base 11. -/
lemma thetaEleven_omits_digit_ten (N : ℕ) :
    ⌊(11 : ℝ) ^ (N + 1) * thetaEleven⌋ % 11 ≠ 10 := by
  rw [thetaEleven_base11_digit N]
  have := (decimalDigit_bounds N).2
  omega

/-- Unconditional irrationality of `thetaEleven` (eliminating algebraic degree 1):
if `thetaEleven` were rational, its base-11 digits (`decimalDigit`) would be eventually periodic,
forcing `√2` to be rational and contradicting `irrational_sqrt_two`. -/
lemma irrational_thetaEleven : Irrational thetaEleven := by
  rintro ⟨q, hq⟩
  let a : ℤ := q.num
  let b : ℕ := q.den
  have hb_pos : 0 < b := q.pos
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have htheta_eq : thetaEleven = (a : ℝ) / (b : ℝ) := by
    rw [← hq, Rat.cast_def]
  -- Step 1: Pigeonhole on `(11^n * a) % b` yields eventual periodicity of `decimalDigit`.
  let rem : ℕ → Fin b := fun n =>
    ⟨((11 ^ n * a) % (b : ℤ)).toNat, by
      have h1 : 0 ≤ (11 ^ n * a) % (b : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : (11 ^ n * a) % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  obtain ⟨m₁, m₂, hne, hrem_eq⟩ := Finite.exists_ne_map_eq_of_infinite rem
  have hex_per : ∃ m T : ℕ, 0 < T ∧ ∀ k : ℕ,
      (11 ^ (m + T + k) * a) % (b : ℤ) = (11 ^ (m + k) * a) % (b : ℤ) := by
    have hbase : ∃ m T : ℕ, 0 < T ∧
        (11 ^ (m + T) * a) % (b : ℤ) = (11 ^ m * a) % (b : ℤ) := by
      have hval : ((11 ^ m₁ * a) % (b : ℤ)).toNat = ((11 ^ m₂ * a) % (b : ℤ)).toNat :=
        congrArg Fin.val hrem_eq
      have h1 : 0 ≤ (11 ^ m₁ * a) % (b : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : 0 ≤ (11 ^ m₂ * a) % (b : ℤ) := Int.emod_nonneg _ (by omega)
      have heq_int : (11 ^ m₁ * a) % (b : ℤ) = (11 ^ m₂ * a) % (b : ℤ) := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨m₁, m₂ - m₁, by omega, ?_⟩
        rw [Nat.add_sub_of_le (le_of_lt hlt)]
        exact heq_int.symm
      · refine ⟨m₂, m₁ - m₂, by omega, ?_⟩
        rw [Nat.add_sub_of_le (le_of_lt hgt)]
        exact heq_int
    obtain ⟨m, T, hT, h0⟩ := hbase
    refine ⟨m, T, hT, ?_⟩
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h1 : 11 ^ (m + T + (k + 1)) * a = 11 * (11 ^ (m + T + k) * a) := by
        rw [← add_assoc, pow_succ']; ring
      have h2 : 11 ^ (m + (k + 1)) * a = 11 * (11 ^ (m + k) * a) := by
        rw [← add_assoc, pow_succ']; ring
      rw [h1, h2, Int.mul_emod, ih, ← Int.mul_emod]
  obtain ⟨m, T, hT, hrem_per⟩ := hex_per
  have hdigit_from_rem : ∀ n : ℕ,
      decimalDigit n = ⌊(11 * (((11 : ℤ) ^ n * a % (b : ℤ) : ℤ) : ℝ)) / (b : ℝ)⌋ % 11 := by
    intro n
    rw [← thetaEleven_base11_digit n, htheta_eq]
    set r : ℤ := (11 : ℤ) ^ n * a % (b : ℤ)
    set Q : ℤ := (11 : ℤ) ^ n * a / (b : ℤ)
    have hdiv_mod : (11 : ℤ) ^ n * a = (b : ℤ) * Q + r := by
      have := Int.emod_add_mul_ediv ((11 : ℤ) ^ n * a) (b : ℤ)
      linarith
    have hreal : (11 : ℝ) ^ (n + 1) * ((a : ℝ) / (b : ℝ)) =
        ((11 * Q : ℤ) : ℝ) + (11 * (r : ℝ)) / (b : ℝ) := by
      have hcast : (11 : ℝ) ^ n * (a : ℝ) = (b : ℝ) * (Q : ℝ) + (r : ℝ) := by
        exact_mod_cast hdiv_mod
      have hne_b : (b : ℝ) ≠ 0 := ne_of_gt hb_real_pos
      rw [pow_succ']
      field_simp
      push_cast
      linarith
    rw [hreal, Int.floor_intCast_add, Int.mul_add_emod_self_left]
  have hdigit_per : ∀ k : ℕ, decimalDigit (m + T + k) = decimalDigit (m + k) := by
    intro k
    rw [hdigit_from_rem (m + T + k), hdigit_from_rem (m + k), hrem_per k]
  -- Step 2: Eventual periodicity of `decimalDigit` forces `√2` to be rational.
  have hsum10 : Summable (fun n : ℕ => (decimalDigit n : ℝ) / (10 : ℝ) ^ (n + 1)) :=
    hasSum_decimalDigit_sqrt_two.summable
  have hsqrt_eq : Real.sqrt 2 = 1 + ∑' n : ℕ, (decimalDigit n : ℝ) / (10 : ℝ) ^ (n + 1) := by
    have := hasSum_decimalDigit_sqrt_two.tsum_eq
    linarith
  have hsplit_m := hsum10.sum_add_tsum_nat_add m
  let S_tail : ℝ := ∑' k : ℕ, (decimalDigit (k + m) : ℝ) / (10 : ℝ) ^ (k + 1)
  have hsum_tail : Summable (fun k : ℕ => (decimalDigit (k + m) : ℝ) / (10 : ℝ) ^ (k + 1)) := by
    have hshift : Summable (fun k : ℕ => (decimalDigit (k + m) : ℝ) / (10 : ℝ) ^ (k + m + 1)) :=
      (summable_nat_add_iff m).mpr hsum10
    have hmul := hshift.mul_left ((10 : ℝ) ^ m)
    refine hmul.congr fun k => ?_
    have hpow : (10 : ℝ) ^ (k + m + 1) = (10 : ℝ) ^ m * (10 : ℝ) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hne : (10 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  have htail_rel : (10 : ℝ) ^ T * S_tail =
      (∑ j ∈ Finset.range T, (decimalDigit (j + m) : ℝ) * (10 : ℝ) ^ (T - 1 - j)) + S_tail := by
    have hsplit_T := hsum_tail.sum_add_tsum_nat_add T
    have h1 : (10 : ℝ) ^ T * S_tail =
        (10 : ℝ) ^ T * (∑ j ∈ Finset.range T, (decimalDigit (j + m) : ℝ) / (10 : ℝ) ^ (j + 1)) +
        (10 : ℝ) ^ T * (∑' k : ℕ, (decimalDigit (k + T + m) : ℝ) / (10 : ℝ) ^ (k + T + 1)) := by
      dsimp only [S_tail]
      rw [← hsplit_T, mul_add]
    have hhead : (10 : ℝ) ^ T * (∑ j ∈ Finset.range T, (decimalDigit (j + m) : ℝ) / (10 : ℝ) ^ (j + 1)) =
        ∑ j ∈ Finset.range T, (decimalDigit (j + m) : ℝ) * (10 : ℝ) ^ (T - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < T := Finset.mem_range.mp hj
      have hpow : (10 : ℝ) ^ T = (10 : ℝ) ^ (j + 1) * (10 : ℝ) ^ (T - 1 - j) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hne : (10 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      field_simp
    have htail : (10 : ℝ) ^ T * (∑' k : ℕ, (decimalDigit (k + T + m) : ℝ) / (10 : ℝ) ^ (k + T + 1)) =
        S_tail := by
      rw [← tsum_mul_left]
      dsimp only [S_tail]
      congr 1
      ext k
      have hper_k : decimalDigit (k + T + m) = decimalDigit (k + m) := by
        have h1' : k + T + m = m + T + k := by omega
        have h2' : k + m = m + k := by omega
        rw [h1', h2']
        exact hdigit_per k
      rw [hper_k]
      have hpow : (10 : ℝ) ^ (k + T + 1) = (10 : ℝ) ^ T * (10 : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hne : (10 : ℝ) ^ T ≠ 0 := by positivity
      field_simp
    rw [h1, hhead, htail]
  let C_per : ℤ := ∑ j ∈ Finset.range T, decimalDigit (j + m) * 10 ^ (T - 1 - j)
  have hC_per_cast : (C_per : ℝ) = ∑ j ∈ Finset.range T, (decimalDigit (j + m) : ℝ) * (10 : ℝ) ^ (T - 1 - j) := by
    dsimp only [C_per]
    push_cast
    rfl
  have h10T_ne : ((10 : ℝ) ^ T - 1) ≠ 0 := by
    have : (1 : ℝ) < (10 : ℝ) ^ T := by
      have h10_1 : (10 : ℝ) ^ 1 ≤ (10 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) hT
      linarith [pow_one (10 : ℝ)]
    linarith
  have hS_tail_rat : S_tail = ((C_per : ℚ) / ((10 : ℚ) ^ T - 1) : ℚ) := by
    push_cast
    rw [eq_div_iff h10T_ne]
    linarith [htail_rel, hC_per_cast]
  have h10m_sqrt : (10 : ℝ) ^ m * Real.sqrt 2 =
      ((10 : ℚ) ^ m + (∑ n ∈ Finset.range m, (decimalDigit n : ℚ) * (10 : ℚ) ^ (m - 1 - n)) +
        (C_per : ℚ) / ((10 : ℚ) ^ T - 1) : ℚ) := by
    rw [hsqrt_eq, ← hsplit_m, mul_add, mul_one, mul_add, Finset.mul_sum, ← tsum_mul_left]
    have hhead : ∑ n ∈ Finset.range m, (10 : ℝ) ^ m * ((decimalDigit n : ℝ) / (10 : ℝ) ^ (n + 1)) =
        ∑ n ∈ Finset.range m, (decimalDigit n : ℝ) * (10 : ℝ) ^ (m - 1 - n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_lt : n < m := Finset.mem_range.mp hn
      have hpow : (10 : ℝ) ^ m = (10 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (m - 1 - n) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hne : (10 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp
    have htail : (∑' k : ℕ, (10 : ℝ) ^ m * ((decimalDigit (k + m) : ℝ) / (10 : ℝ) ^ (k + m + 1))) = S_tail := by
      dsimp only [S_tail]
      congr 1
      ext k
      have hpow : (10 : ℝ) ^ (k + m + 1) = (10 : ℝ) ^ m * (10 : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have hne : (10 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
    rw [hhead, htail, hS_tail_rat]
    push_cast
    ring
  let q_sqrt : ℚ := ((10 : ℚ) ^ m + (∑ n ∈ Finset.range m, (decimalDigit n : ℚ) * (10 : ℚ) ^ (m - 1 - n)) +
    (C_per : ℚ) / ((10 : ℚ) ^ T - 1)) / (10 : ℚ) ^ m
  have hsqrt_rat : (q_sqrt : ℝ) = Real.sqrt 2 := by
    dsimp only [q_sqrt]
    push_cast
    have h10m_ne : (10 : ℝ) ^ m ≠ 0 := by positivity
    rw [div_eq_iff h10m_ne]
    push_cast at h10m_sqrt
    linarith
  exact irrational_sqrt_two ⟨q_sqrt, hsqrt_rat⟩

/-- Hypothesis `H1` (Base-11 Digit `10` Existence for Quadratic Irrationals):
every positive quadratic irrational real number contains the digit `10` at least once
in its base-11 expansion. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → Irrational α →
    (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * α ^ 2 + (b : ℝ) * α + (c : ℝ) = 0) →
    ∃ n : ℕ, ⌊(11 : ℝ) ^ (n + 1) * α⌋ % 11 = 10

/-- Hypothesis `H2` (Base-11 Digit `10` Existence for Higher-Degree Algebraic Irrationals):
every positive algebraic irrational real number of degree at least `3` contains the digit `10`
at least once in its base-11 expansion. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → Irrational α → IsAlgebraic ℚ α →
    (∀ a b c : ℤ, a ≠ 0 → (a : ℝ) * α ^ 2 + (b : ℝ) * α + (c : ℝ) ≠ 0) →
    ∃ n : ℕ, ⌊(11 : ℝ) ^ (n + 1) * α⌋ % 11 = 10

/-- Main reduction theorem: base-11 digit-`10` existence for quadratic (`H1`) and higher-degree (`H2`)
algebraic irrationals together imply `Transcendental ℚ thetaEleven`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_173442.main := by
  intro h1 h2 halg
  have hpos : 0 < thetaEleven := lt_of_lt_of_le zero_lt_one one_le_thetaEleven
  by_cases hquad : ∃ a b c : ℤ, a ≠ 0 ∧
      (a : ℝ) * thetaEleven ^ 2 + (b : ℝ) * thetaEleven + (c : ℝ) = 0
  · obtain ⟨n, hn⟩ := h1 thetaEleven hpos irrational_thetaEleven hquad
    exact thetaEleven_omits_digit_ten n hn
  · push Not at hquad
    obtain ⟨n, hn⟩ := h2 thetaEleven hpos irrational_thetaEleven halg hquad
    exact thetaEleven_omits_digit_ten n hn

end OMA.R_mo_173442_R1
