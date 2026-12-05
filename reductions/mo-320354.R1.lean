import OMAStatements.S_mo_320354
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact base-power amplification, unit-interval normalization, and degree split of MO 320354

We reduce `OMA.S_mo_320354.main` ("every algebraic irrational real number contains at
least one zero digit in base `b` for all sufficiently large `b`") to an exact equivalence
`main ↔ H1 ∧ H2` on unit-interval algebraic irrationals `x ∈ (0, 1)`, proving along the
way that the "weak" single-zero-in-large-bases conjecture is unconditionally equivalent
to `0` being a cluster point of `{b ^ i * |x| mod 1}` (arbitrarily long runs of consecutive
zero digits arbitrarily far out) in **every** base `b ≥ 2`.

Unconditionally proved here:
1. **Fractional-part criterion** (`fractionalDigit_eq_zero_iff_fract_lt`):
   for `2 ≤ b`, `fractionalDigit b i x = 0 ↔ Int.fract ((b : ℝ) ^ i * |x|) < 1 / (b : ℝ)`.
2. **Unit-interval normalization** (`fractionalDigit_fract_abs`, `irrational_fract_abs`,
   `isAlgebraic_fract_abs`):
   for any algebraic irrational `x`, `y = Int.fract |x|` satisfies `0 < y < 1`,
   `IsAlgebraic ℚ y`, `Irrational y`, and `fractionalDigit b i y = fractionalDigit b i x`.
3. **Base-power amplification & exact equivalence**
   (`eventually_zero_digit_iff_all_bases_zero_runs`):
   for any irrational `x`,
   `(∃ B, ∀ b, 2 ≤ b → B ≤ b → ∃ i, fractionalDigit b i x = 0) ↔
     (∀ b, 2 ≤ b → ∀ k, 1 ≤ k → ∀ N, ∃ i, N ≤ i ∧ Int.fract ((b : ℝ) ^ i * |x|) < 1 / (b : ℝ) ^ k)`.
4. **Exact degree dichotomy** (`reduction_mp` & `main`): `main ↔ H1 ∧ H2`, separating:
   - `H1`: quadratic irrationals `x ∈ (0, 1)` (periodic continued-fraction regime).
   - `H2`: algebraic irrationals `x ∈ (0, 1)` of degree `≥ 3`.
-/

namespace OMA.R_mo_320354_R1

open Polynomial OMA.S_mo_320354

/-! ### Part 1: Fractional-part criterion and unit-interval invariance -/

lemma fractionalDigit_eq_zero_iff_fract_lt {b i : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    fractionalDigit b i x = 0 ↔ Int.fract ((b : ℝ) ^ i * |x|) < 1 / (b : ℝ) := by
  unfold fractionalDigit
  set y : ℝ := (b : ℝ) ^ i * |x|
  set k : ℤ := ⌊y⌋
  set f : ℝ := Int.fract y
  have hb_pos_R : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_pos_Z : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  have hy : y = (k : ℝ) + f := (Int.floor_add_fract y).symm
  have hpow : (b : ℝ) ^ (i + 1) * |x| = ((b : ℤ) * k : ℤ) + (b : ℝ) * f := by
    have h1 : (b : ℝ) ^ (i + 1) * |x| = (b : ℝ) * y := by
      rw [pow_succ']
      ring
    rw [h1, hy, mul_add]
    push_cast
    ring
  have hfloor : ⌊(b : ℝ) ^ (i + 1) * |x|⌋ = (b : ℤ) * k + ⌊(b : ℝ) * f⌋ := by
    rw [hpow, Int.floor_intCast_add]
  have hbf_nonneg : 0 ≤ (b : ℝ) * f := mul_nonneg (le_of_lt hb_pos_R) (Int.fract_nonneg y)
  have hbf_lt : (b : ℝ) * f < (b : ℝ) := by
    have hf1 : f < 1 := Int.fract_lt_one y
    nlinarith
  have hfl_nonneg : 0 ≤ ⌊(b : ℝ) * f⌋ := Int.floor_nonneg.mpr hbf_nonneg
  have hfl_lt : ⌊(b : ℝ) * f⌋ < (b : ℤ) := by
    rw [Int.floor_lt]
    exact_mod_cast hbf_lt
  have hmod : ⌊(b : ℝ) ^ (i + 1) * |x|⌋ % (b : ℤ) = ⌊(b : ℝ) * f⌋ := by
    rw [hfloor, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hfl_nonneg hfl_lt]
  rw [hmod]
  constructor
  · intro h0
    have hlt1 : (b : ℝ) * f < 1 := by
      have := Int.lt_floor_add_one ((b : ℝ) * f)
      rw [h0] at this
      simpa using this
    rw [lt_div_iff₀ hb_pos_R]
    linarith
  · intro hlt
    have hlt1 : (b : ℝ) * f < 1 := by
      rw [lt_div_iff₀ hb_pos_R] at hlt
      linarith
    have hle0 : ⌊(b : ℝ) * f⌋ < 1 := by
      rw [Int.floor_lt]
      simpa using hlt1
    omega

lemma fractionalDigit_fract_abs {b i : ℕ} (x : ℝ) :
    fractionalDigit b i (Int.fract |x|) = fractionalDigit b i x := by
  unfold fractionalDigit
  have habs : |Int.fract (|x|)| = Int.fract |x| := abs_of_nonneg (Int.fract_nonneg |x|)
  rw [habs]
  have heq : (b : ℝ) ^ (i + 1) * Int.fract |x| =
      (b : ℝ) ^ (i + 1) * |x| + (-((b : ℤ) ^ (i + 1) * ⌊|x|⌋) : ℤ) := by
    rw [Int.fract, mul_sub]
    push_cast
    ring
  rw [heq, Int.floor_add_intCast]
  have hdvd : (b : ℤ) ∣ -((b : ℤ) ^ (i + 1) * ⌊|x|⌋) := by
    refine ⟨-((b : ℤ) ^ i * ⌊|x|⌋), ?_⟩
    rw [pow_succ']
    ring
  rcases hdvd with ⟨q, hq⟩
  rw [hq, Int.add_mul_emod_self_left]

/-! ### Part 2: Preserving algebraicity and irrationality under `x ↦ Int.fract |x|` -/

lemma isAlgebraic_neg {x : ℝ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (-x) := by
  rcases hx with ⟨p, hp0, hp⟩
  refine ⟨p.comp (-Polynomial.X), ?_, ?_⟩
  · intro hq0
    apply hp0
    have hinv : (-Polynomial.X : Polynomial ℚ).comp (-Polynomial.X) = Polynomial.X := by
      simp
    have h1 : (p.comp (-Polynomial.X)).comp (-Polynomial.X) = 0 := by
      rw [hq0, Polynomial.zero_comp]
    rwa [Polynomial.comp_assoc, hinv, Polynomial.comp_X] at h1
  · rw [Polynomial.aeval_comp]
    simpa using hp

lemma isAlgebraic_sub_int {x : ℝ} (hx : IsAlgebraic ℚ x) (k : ℤ) :
    IsAlgebraic ℚ (x - (k : ℝ)) := by
  rcases hx with ⟨p, hp0, hp⟩
  refine ⟨p.comp (Polynomial.X + Polynomial.C (k : ℚ)), ?_, ?_⟩
  · intro hq0
    apply hp0
    have hinv : (Polynomial.X + Polynomial.C (k : ℚ)).comp
        (Polynomial.X - Polynomial.C (k : ℚ)) = Polynomial.X := by
      simp [Polynomial.add_comp]
    have h1 : (p.comp (Polynomial.X + Polynomial.C (k : ℚ))).comp
        (Polynomial.X - Polynomial.C (k : ℚ)) = 0 := by
      rw [hq0, Polynomial.zero_comp]
    rwa [Polynomial.comp_assoc, hinv, Polynomial.comp_X] at h1
  · rw [Polynomial.aeval_comp]
    have heval : Polynomial.aeval (x - (k : ℝ)) (Polynomial.X + Polynomial.C (k : ℚ)) = x := by
      simp [map_add]
    rw [heval]
    exact hp

lemma isAlgebraic_fract_abs {x : ℝ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (Int.fract |x|) := by
  have habs : IsAlgebraic ℚ |x| := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rwa [h]
    · rw [h]; exact isAlgebraic_neg hx
  rw [Int.fract]
  exact isAlgebraic_sub_int habs ⌊|x|⌋

lemma irrational_abs {x : ℝ} (hx : Irrational x) : Irrational |x| := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rwa [h]
  · rw [h]; exact hx.neg

lemma irrational_fract_abs {x : ℝ} (hx : Irrational x) : Irrational (Int.fract |x|) := by
  rw [Int.fract]
  exact (irrational_abs hx).sub_intCast ⌊|x|⌋

lemma fract_abs_pos_of_irrational {x : ℝ} (hx : Irrational x) : 0 < Int.fract |x| := by
  have hne : Int.fract |x| ≠ 0 := by
    intro h0
    have hrat : (Int.fract |x|) = ((0 : ℚ) : ℝ) := by simpa using h0
    exact irrational_fract_abs hx ⟨0, hrat.symm⟩
  exact lt_of_le_of_ne (Int.fract_nonneg |x|) hne.symm

lemma isAlgebraic_of_quadratic {x : ℝ} {a b c : ℤ} (ha : a ≠ 0)
    (hquad : (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) :
    IsAlgebraic ℚ x := by
  let p : Polynomial ℚ :=
    Polynomial.C (a : ℚ) * Polynomial.X ^ 2 + Polynomial.C (b : ℚ) * Polynomial.X +
      Polynomial.C (c : ℚ)
  refine ⟨p, ?_, ?_⟩
  · intro hp0
    have hcoeff : p.coeff 2 = (a : ℚ) := by
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hp0, Polynomial.coeff_zero] at hcoeff
    exact ha (Int.cast_eq_zero.mp hcoeff.symm)
  · simpa [p, map_add, map_mul, map_pow, Polynomial.aeval_C] using hquad

/-! ### Part 3: Base-power amplification (`eventually one 0 ↔ every base has arbitrary 0-runs`) -/

lemma eventually_zero_digit_iff_all_bases_zero_runs {x : ℝ} (hx : Irrational x) :
    (∃ B : ℕ, ∀ b : ℕ, 2 ≤ b → B ≤ b → ∃ i : ℕ, fractionalDigit b i x = 0) ↔
      (∀ b : ℕ, 2 ≤ b → ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,
        ∃ i : ℕ, N ≤ i ∧ Int.fract ((b : ℝ) ^ i * |x|) < 1 / (b : ℝ) ^ k) := by
  constructor
  · rintro ⟨B, hB⟩ b hb k hk N
    have hfx_pos : 0 < Int.fract |x| := fract_abs_pos_of_irrational hx
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / Int.fract |x|)
    let m : ℕ := max (max k N) (max B m₀)
    have hmk : k ≤ m := le_trans (le_max_left k N) (le_max_left _ _)
    have hmN : N ≤ m := le_trans (le_max_right k N) (le_max_left _ _)
    have hmB : B ≤ m := le_trans (le_max_left B m₀) (le_max_right _ _)
    have hmm0 : m₀ ≤ m := le_trans (le_max_right B m₀) (le_max_right _ _)
    have hm1 : 1 ≤ m := le_trans hk hmk
    have hb_ge2 : (2 : ℕ) ≤ b ^ m := by
      calc
        2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm1
    have hpow_ge : m ≤ b ^ m := by
      have h2m : m < 2 ^ m := Nat.lt_two_pow_self
      have hle : 2 ^ m ≤ b ^ m := Nat.pow_le_pow_left hb m
      omega
    have hb_geB : B ≤ b ^ m := le_trans hmB hpow_ge
    obtain ⟨j, hj⟩ := hB (b ^ m) hb_ge2 hb_geB
    rw [fractionalDigit_eq_zero_iff_fract_lt hb_ge2] at hj
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [pow_zero, one_mul, Nat.cast_pow] at hj
      have hm_lt_pow : (m₀ : ℝ) < (b : ℝ) ^ m := by
        have h1 : m₀ < 2 ^ m := lt_of_le_of_lt hmm0 Nat.lt_two_pow_self
        have h2 : 2 ^ m ≤ b ^ m := Nat.pow_le_pow_left hb m
        exact_mod_cast (lt_of_lt_of_le h1 h2)
      have hinv : 1 / (b : ℝ) ^ m < Int.fract |x| := by
        have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
        rw [div_lt_iff₀ hbm_pos]
        rw [div_lt_iff₀ hfx_pos] at hm₀
        have : (1 : ℝ) < (b : ℝ) ^ m * Int.fract |x| := by nlinarith
        linarith
      linarith
    refine ⟨m * j, ?_, ?_⟩
    · nlinarith
    · have hpow_eq : ((b ^ m : ℕ) : ℝ) ^ j * |x| = (b : ℝ) ^ (m * j) * |x| := by
        rw [Nat.cast_pow, ← pow_mul]
      rw [hpow_eq, Nat.cast_pow] at hj
      have hle_div : 1 / (b : ℝ) ^ m ≤ 1 / (b : ℝ) ^ k := by
        have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
        have hpow_le : (b : ℝ) ^ k ≤ (b : ℝ) ^ m :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hmk
        exact one_div_le_one_div_of_le hbk_pos hpow_le
      exact lt_of_lt_of_le hj hle_div
  · intro hall
    refine ⟨2, fun b hb _ => ?_⟩
    obtain ⟨i, _, hi⟩ := hall b hb 1 (le_refl 1) 0
    rw [pow_one] at hi
    exact ⟨i, (fractionalDigit_eq_zero_iff_fract_lt hb x).mpr hi⟩

/-! ### Part 4: Residual hypotheses `H1`, `H2` and exact equivalence -/

/-- Residual Hypothesis 1 (quadratic irrationals in `(0, 1)`):
for every quadratic irrational `x ∈ (0, 1)` and every base `b ≥ 2`, `0` is a cluster
point of `{Int.fract (b ^ i * x) : i ∈ ℕ}` (arbitrarily long zero-digit blocks
arbitrarily far out). -/
def H1 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → Irrational x →
    (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) →
    ∀ b : ℕ, 2 ≤ b → ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,
      ∃ i : ℕ, N ≤ i ∧ Int.fract ((b : ℝ) ^ i * x) < 1 / (b : ℝ) ^ k

/-- Residual Hypothesis 2 (algebraic irrationals in `(0, 1)` of degree `≥ 3`):
for every algebraic irrational `x ∈ (0, 1)` not satisfying any nontrivial integer
quadratic equation, and every base `b ≥ 2`, `0` is a cluster point of
`{Int.fract (b ^ i * x) : i ∈ ℕ}`. -/
def H2 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → IsAlgebraic ℚ x → Irrational x →
    ¬ (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) →
    ∀ b : ℕ, 2 ≤ b → ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,
      ∃ i : ℕ, N ≤ i ∧ Int.fract ((b : ℝ) ^ i * x) < 1 / (b : ℝ) ^ k

lemma reduction_mp (hmain : type_of% @OMA.S_mo_320354.main) : H1 ∧ H2 := by
  constructor
  · intro x hx0 _ hxirr ⟨a, b, c, ha, hquad⟩
    have hxalg : IsAlgebraic ℚ x := isAlgebraic_of_quadratic ha hquad
    have h := (eventually_zero_digit_iff_all_bases_zero_runs hxirr).mp (hmain x hxalg hxirr)
    simpa [abs_of_pos hx0] using h
  · intro x hx0 _ hxalg hxirr _
    have h := (eventually_zero_digit_iff_all_bases_zero_runs hxirr).mp (hmain x hxalg hxirr)
    simpa [abs_of_pos hx0] using h

lemma reduction_mpr (h1 : H1) (h2 : H2) : type_of% @OMA.S_mo_320354.main := by
  intro x hxalg hxirr
  let y : ℝ := Int.fract |x|
  have hy0 : 0 < y := fract_abs_pos_of_irrational hxirr
  have hy1 : y < 1 := Int.fract_lt_one |x|
  have hyalg : IsAlgebraic ℚ y := isAlgebraic_fract_abs hxalg
  have hyirr : Irrational y := irrational_fract_abs hxirr
  have hy_runs : ∀ b : ℕ, 2 ≤ b → ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,
      ∃ i : ℕ, N ≤ i ∧ Int.fract ((b : ℝ) ^ i * y) < 1 / (b : ℝ) ^ k := by
    by_cases hquad : ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * y ^ 2 + (b : ℝ) * y + (c : ℝ) = 0
    · exact h1 y hy0 hy1 hyirr hquad
    · exact h2 y hy0 hy1 hyalg hyirr hquad
  refine ⟨2, fun b hb _ => ?_⟩
  obtain ⟨i, _, hi⟩ := hy_runs b hb 1 (le_refl 1) 0
  rw [pow_one] at hi
  have hdig_y : fractionalDigit b i y = 0 := by
    rw [fractionalDigit_eq_zero_iff_fract_lt hb, abs_of_pos hy0]
    exact hi
  rw [fractionalDigit_fract_abs x] at hdig_y
  exact ⟨i, hdig_y⟩

/-- Exact reduction of `OMA.S_mo_320354.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_320354.main :=
  reduction_mpr

end OMA.R_mo_320354_R1
