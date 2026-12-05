import OMAStatements.S_oeis_a360378

/-!
# Proof of OEIS A360378

Every column `c ≥ 1` of the Wythoff array contains infinitely many primes.
The proof characterizes membership in column `c` via the fractional part `{N * φ}`
lying in an explicit open interval `(a_c, b_c) ⊆ (0, 1)`, and establishes that
`{p * φ}` is dense in `(0, 1)` over primes `p` via Vinogradov's method using
a Fejér kernel, Vaughan's identity, and Fibonacci convergents to `φ`.
-/

namespace OEISA360378

open Real Complex Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius goldenRatio

/-! ## Section 1: Wythoff column characterization -/

/-- Lower endpoint of the fractional-part interval for Wythoff column `c ≥ 1`. -/
noncomputable def colLo (c : ℕ) : ℝ :=
  if Even c then φ⁻¹ ^ (c + 2) else 1 - φ⁻¹ ^ c

/-- Upper endpoint of the fractional-part interval for Wythoff column `c ≥ 1`. -/
noncomputable def colHi (c : ℕ) : ℝ :=
  if Even c then φ⁻¹ ^ c else 1 - φ⁻¹ ^ (c + 2)

lemma inv_goldenRatio_pos : 0 < φ⁻¹ := inv_pos.mpr Real.goldenRatio_pos

lemma inv_goldenRatio_lt_one : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

lemma col_interval_valid {c : ℕ} (hc : 1 ≤ c) :
    0 < colLo c ∧ colLo c < colHi c ∧ colHi c < 1 := by
  have h0 : 0 < φ⁻¹ := inv_goldenRatio_pos
  have h1 : φ⁻¹ < 1 := inv_goldenRatio_lt_one
  have hc0 : c ≠ 0 := by omega
  have hpow_lt : φ⁻¹ ^ (c + 2) < φ⁻¹ ^ c :=
    pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  have hpow_pos : 0 < φ⁻¹ ^ (c + 2) := pow_pos h0 _
  have hpow_lt_one : φ⁻¹ ^ c < 1 := pow_lt_one₀ h0.le h1 hc0
  by_cases he : Even c
  · simp only [colLo, colHi, if_pos he]
    exact ⟨hpow_pos, hpow_lt, hpow_lt_one⟩
  · simp only [colLo, colHi, if_neg he]
    refine ⟨sub_pos.mpr hpow_lt_one, ?_, sub_lt_self _ hpow_pos⟩
    linarith

/-- Backwards Fibonacci recurrence starting at `(M, N)`: `u(j+2) = u(j) - u(j+1)`. -/
def backFib (M N : ℤ) : ℕ → ℤ
  | 0 => M
  | 1 => N
  | j + 2 => backFib M N j - backFib M N (j + 1)

lemma backFib_linear_form (M N : ℤ) (j : ℕ) :
    (backFib M N (j + 1) : ℝ) * φ - (backFib M N j : ℝ) =
      (-φ) ^ j * ((N : ℝ) * φ - (M : ℝ)) := by
  induction j with
  | zero => simp [backFib]
  | succ j ih =>
    have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    simp only [backFib, Int.cast_sub, pow_succ']
    have hstep : ((backFib M N j : ℝ) - (backFib M N (j + 1) : ℝ)) * φ -
        (backFib M N (j + 1) : ℝ) =
        (-φ) * ((backFib M N (j + 1) : ℝ) * φ - (backFib M N j : ℝ)) := by
      calc ((backFib M N j : ℝ) - (backFib M N (j + 1) : ℝ)) * φ - (backFib M N (j + 1) : ℝ)
          = (backFib M N j : ℝ) * φ - (backFib M N (j + 1) : ℝ) * (φ + 1) := by ring
        _ = (backFib M N j : ℝ) * φ - (backFib M N (j + 1) : ℝ) * φ ^ 2 := by rw [hsq]
        _ = (-φ) * ((backFib M N (j + 1) : ℝ) * φ - (backFib M N j : ℝ)) := by ring
    rw [hstep, ih]
    ring

/-- Sufficient condition for `N ≥ 1` to lie in column `c ≥ 1` of the Wythoff array:
`Int.fract (N * φ) ∈ (colLo c, colHi c)`. -/
theorem wythoff_of_fract_mem {c N : ℕ} (hc : 1 ≤ c) (hN : 1 ≤ N)
    (hlo : colLo c < Int.fract ((N : ℝ) * φ))
    (hhi : Int.fract ((N : ℝ) * φ) < colHi c) :
    ∃ r : ℕ, 1 ≤ r ∧ OMA.S_oeis_a360378.wythoff r c = N := by
  let x : ℝ := (N : ℝ) * φ
  let M : ℤ := if Even c then ⌊x⌋ else ⌊x⌋ + 1
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hφne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ_inv : φ - 1 = φ⁻¹ := by
    have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    have hmul : (φ - 1) * φ = 1 := by
      calc (φ - 1) * φ = φ ^ 2 - φ := by ring
        _ = (φ + 1) - φ := by rw [hsq]
        _ = 1 := by ring
    exact eq_inv_of_mul_eq_one_left hmul
  have hinv_sq : 1 - φ⁻¹ ^ 2 = φ⁻¹ := by
    have hmul : (1 - φ⁻¹ ^ 2) * φ = 1 := by
      calc (1 - φ⁻¹ ^ 2) * φ = φ - (φ⁻¹ * φ) * φ⁻¹ := by ring
        _ = φ - 1 * φ⁻¹ := by rw [inv_mul_cancel₀ hφne]
        _ = φ - (φ - 1) := by rw [one_mul, hφ_inv]
        _ = 1 := by ring
    exact eq_inv_of_mul_eq_one_left hmul
  have hδ : ∃ δ : ℝ, φ⁻¹ ^ 2 < δ ∧ δ < 1 ∧ x - (M : ℝ) = (-φ⁻¹) ^ c * δ := by
    by_cases he : Even c
    · refine ⟨φ ^ c * Int.fract x, ?_, ?_, ?_⟩
      · have hlo' : φ⁻¹ ^ (c + 2) < Int.fract x := by simpa [colLo, he, x] using hlo
        calc φ⁻¹ ^ 2 = φ ^ c * (φ⁻¹ ^ c * φ⁻¹ ^ 2) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hφne, one_pow, one_mul]
          _ = φ ^ c * φ⁻¹ ^ (c + 2) := by rw [pow_add]
          _ < φ ^ c * Int.fract x := mul_lt_mul_of_pos_left hlo' (pow_pos hφ0 c)
      · have hhi' : Int.fract x < φ⁻¹ ^ c := by simpa [colHi, he, x] using hhi
        calc φ ^ c * Int.fract x < φ ^ c * φ⁻¹ ^ c :=
              mul_lt_mul_of_pos_left hhi' (pow_pos hφ0 c)
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hφne, one_pow]
      · simp only [M, if_pos he]
        rw [← Int.fract]
        have he_neg : (-φ⁻¹) ^ c = φ⁻¹ ^ c := he.neg_pow _
        rw [he_neg, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero c hφne), one_mul]
    · have ho : Odd c := Nat.not_even_iff_odd.mp he
      refine ⟨φ ^ c * (1 - Int.fract x), ?_, ?_, ?_⟩
      · have hhi' : Int.fract x < 1 - φ⁻¹ ^ (c + 2) := by simpa [colHi, he, x] using hhi
        have hsub : φ⁻¹ ^ (c + 2) < 1 - Int.fract x := by linarith
        calc φ⁻¹ ^ 2 = φ ^ c * (φ⁻¹ ^ c * φ⁻¹ ^ 2) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hφne, one_pow, one_mul]
          _ = φ ^ c * φ⁻¹ ^ (c + 2) := by rw [pow_add]
          _ < φ ^ c * (1 - Int.fract x) := mul_lt_mul_of_pos_left hsub (pow_pos hφ0 c)
      · have hlo' : 1 - φ⁻¹ ^ c < Int.fract x := by simpa [colLo, he, x] using hlo
        have hsub : 1 - Int.fract x < φ⁻¹ ^ c := by linarith
        calc φ ^ c * (1 - Int.fract x) < φ ^ c * φ⁻¹ ^ c :=
              mul_lt_mul_of_pos_left hsub (pow_pos hφ0 c)
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hφne, one_pow]
      · simp only [M, if_neg he, Int.cast_add, Int.cast_one]
        have hfr : (⌊x⌋ : ℝ) = x - Int.fract x := by rw [Int.fract]; ring
        have ho_neg : (-φ⁻¹) ^ c = -(φ⁻¹ ^ c) := ho.neg_pow _
        rw [hfr, ho_neg]
        have hcancel : φ⁻¹ ^ c * φ ^ c = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hφne, one_pow]
        calc x - (x - Int.fract x + 1) = -(1 - Int.fract x) := by ring
          _ = -(φ⁻¹ ^ c * φ ^ c * (1 - Int.fract x)) := by rw [hcancel, one_mul]
          _ = -(φ⁻¹ ^ c) * (φ ^ c * (1 - Int.fract x)) := by ring
  rcases hδ with ⟨δ, hδ_lo, hδ_hi, hδ_eq⟩
  have hδ_pos : 0 < δ := lt_trans (pow_pos inv_goldenRatio_pos 2) hδ_lo
  let u := backFib M (N : ℤ)
  have hu_c : (u (c + 1) : ℝ) * φ - (u c : ℝ) = δ := by
    have hlin := backFib_linear_form M (N : ℤ) c
    change (u (c + 1) : ℝ) * φ - (u c : ℝ) = (-φ) ^ c * (x - (M : ℝ)) at hlin
    rw [hlin, hδ_eq, ← mul_assoc, ← mul_pow]
    have hneg1 : (-φ) * (-φ⁻¹) = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ hφne]
    rw [hneg1, one_pow, one_mul]
  have hu_c1_pos : 1 ≤ u (c + 1) := by
    by_contra hle
    push Not at hle
    have hcases : u (c + 1) = 0 ∨ u (c + 1) ≤ -1 := by omega
    rcases hcases with h0 | hm1
    · rw [h0, Int.cast_zero, zero_mul, zero_sub] at hu_c
      have h1 : (0 : ℝ) < ((-u c : ℤ) : ℝ) := by exact_mod_cast hu_c.symm ▸ hδ_pos
      have h2 : ((-u c : ℤ) : ℝ) < 1 := by exact_mod_cast hu_c.symm ▸ hδ_hi
      have h1' : (0 : ℤ) < -u c := by exact_mod_cast h1
      have h2' : -u c < (1 : ℤ) := by exact_mod_cast h2
      omega
    · have hm1R : (u (c + 1) : ℝ) ≤ -1 := by exact_mod_cast hm1
      have huc_lt : (u c : ℝ) < -1 := by
        calc (u c : ℝ) = (u (c + 1) : ℝ) * φ - δ := by linarith
          _ ≤ (-1) * φ - δ := by linarith [mul_le_mul_of_nonneg_right hm1R hφ0.le]
          _ < -1 := by linarith
      have huc_neg : u c < 0 := by
        exact_mod_cast lt_trans huc_lt (by norm_num : (-1 : ℝ) < 0)
      have huc1_neg : u (c + 1) < 0 := by omega
      have hneg_desc : ∀ k : ℕ, k ≤ c → u (c + 1 - k) < 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          rcases k with _ | _ | k
          · simpa using huc1_neg
          · simpa [show c + 1 - 1 = c by omega] using huc_neg
          · have hk1 : u (c + 1 - (k + 1)) < 0 := ih (k + 1) (by omega) (by omega)
            have hk2 : u (c + 1 - k) < 0 := ih k (by omega) (by omega)
            have hidx2 : c + 1 - k = (c + 1 - (k + 2)) + 2 := by omega
            have hidx1 : c + 1 - (k + 1) = (c + 1 - (k + 2)) + 1 := by omega
            have hrec : u (c + 1 - k) = u (c + 1 - (k + 2)) - u (c + 1 - (k + 1)) := by
              rw [hidx2, hidx1]; rfl
            have heq : c + 1 - (k + 1 + 1) = c + 1 - (k + 2) := by omega
            rw [heq]; omega
      have hu1_neg : u 1 < 0 := by
        simpa [show c + 1 - c = 1 by omega] using hneg_desc c le_rfl
      change (N : ℤ) < 0 at hu1_neg
      omega
  let a : ℕ := (u (c + 1)).toNat
  have ha_pos : 1 ≤ a := by omega
  have ha_cast : (a : ℤ) = u (c + 1) := Int.toNat_of_nonneg (by omega)
  have haR : (a : ℝ) * φ - (u c : ℝ) = δ := by
    have haR' : (a : ℝ) = (u (c + 1) : ℝ) := by exact_mod_cast ha_cast
    rw [haR']; exact hu_c
  have huc_pos : 0 < u c := by
    have haR1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
    have hmul : (1 : ℝ) * φ ≤ (a : ℝ) * φ := mul_le_mul_of_nonneg_right haR1 hφ0.le
    have hucR : (0 : ℝ) < (u c : ℝ) := by linarith
    exact_mod_cast hucR
  have huc_cast : ((u c).toNat : ℤ) = u c := Int.toNat_of_nonneg (by omega)
  have huc_castR : ((u c).toNat : ℝ) = (u c : ℝ) := by exact_mod_cast huc_cast
  have hfloor_aφ : ⌊(a : ℝ) * φ⌋₊ = (u c).toNat := by
    apply Nat.floor_eq_iff (by positivity) |>.mpr
    constructor
    · rw [huc_castR]; linarith
    · rw [huc_castR]; linarith
  have ha_inv : (a : ℝ) * φ⁻¹ = ((u c - (a : ℤ) : ℤ) : ℝ) + δ := by
    calc (a : ℝ) * φ⁻¹ = (a : ℝ) * (φ - 1) := by rw [hφ_inv]
      _ = (a : ℝ) * φ - (a : ℝ) := by ring
      _ = (u c : ℝ) + δ - (a : ℝ) := by linarith
      _ = ((u c - (a : ℤ) : ℤ) : ℝ) + δ := by push_cast; ring
  have huca_nonneg : 0 ≤ u c - (a : ℤ) := by
    have : ((u c - (a : ℤ) : ℤ) : ℝ) > -1 := by
      have : 0 ≤ (a : ℝ) * φ⁻¹ := by positivity
      linarith
    have : (-1 : ℤ) < u c - (a : ℤ) := by exact_mod_cast this
    omega
  let r : ℕ := ⌊(a : ℝ) * φ⁻¹⌋₊ + 1
  have hr_pos : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have huca_castR : ((u c - (a : ℤ)).toNat : ℝ) = (u c : ℝ) - (a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg huca_nonneg
  have hfloor_ainv : ⌊(a : ℝ) * φ⁻¹⌋₊ = (u c - (a : ℤ)).toNat := by
    apply Nat.floor_eq_iff (by positivity) |>.mpr
    rw [huca_castR]
    have ha_inv' : (a : ℝ) * φ⁻¹ = (u c : ℝ) - (a : ℝ) + δ := by
      rw [ha_inv]; push_cast; ring
    constructor <;> linarith
  have hrR : (r : ℝ) = (a : ℝ) * φ⁻¹ + (1 - δ) := by
    dsimp [r]
    rw [Nat.cast_add, Nat.cast_one, hfloor_ainv, huca_castR]
    have ha_inv' : (a : ℝ) * φ⁻¹ = (u c : ℝ) - (a : ℝ) + δ := by
      rw [ha_inv]; push_cast; ring
    linarith
  have hrφ : (r : ℝ) * φ = (a : ℝ) + (1 - δ) * φ := by
    calc (r : ℝ) * φ = ((a : ℝ) * φ⁻¹ + (1 - δ)) * φ := by rw [hrR]
      _ = (a : ℝ) * (φ⁻¹ * φ) + (1 - δ) * φ := by ring
      _ = (a : ℝ) + (1 - δ) * φ := by rw [inv_mul_cancel₀ hφne, mul_one]
  have h1δφ_pos : 0 < (1 - δ) * φ := mul_pos (sub_pos.mpr hδ_hi) hφ0
  have h1δφ_lt : (1 - δ) * φ < 1 := by
    have hsub : 1 - δ < φ⁻¹ := by linarith
    calc (1 - δ) * φ < φ⁻¹ * φ := mul_lt_mul_of_pos_right hsub hφ0
      _ = 1 := inv_mul_cancel₀ hφne
  have hfloor_rφ : ⌊(r : ℝ) * φ⌋₊ = a := by
    apply Nat.floor_eq_iff (by positivity) |>.mpr
    constructor <;> linarith
  have hwythoff_eq : ∀ k : ℕ, 1 ≤ k → k ≤ c →
      (OMA.S_oeis_a360378.wythoff r k : ℤ) = u (c + 1 - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hkc
      rcases k with _ | _ | _ | k
      · omega
      · simp only [OMA.S_oeis_a360378.wythoff, hfloor_rφ, hfloor_aφ]
        simpa [show c + 1 - 1 = c by omega] using huc_cast
      · have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
        have hfl2 : ⌊(a : ℝ) * φ ^ 2⌋₊ = (u c).toNat + a := by
          have : (a : ℝ) * φ ^ 2 = (a : ℝ) * φ + (a : ℝ) := by rw [hsq]; ring
          rw [this, Nat.floor_add_natCast (by positivity), hfloor_aφ]
        simp only [OMA.S_oeis_a360378.wythoff, hfloor_rφ, hfl2, Nat.cast_add, huc_cast, ha_cast]
        have hc2 : 2 ≤ c := hkc
        have hidx : c + 1 = (c - 1) + 2 := by omega
        have hidx1 : c = (c - 1) + 1 := by omega
        have hrec : u (c + 1) = u (c - 1) - u c := by rw [hidx, hidx1]; rfl
        have hidx2 : c + 1 - 2 = c - 1 := by omega
        rw [hidx2]; omega
      · have hk1' : (OMA.S_oeis_a360378.wythoff r (k + 2) : ℤ) = u (c + 1 - (k + 2)) :=
          ih (k + 2) (by omega) (by omega) (by omega)
        have hk2' : (OMA.S_oeis_a360378.wythoff r (k + 1) : ℤ) = u (c + 1 - (k + 1)) :=
          ih (k + 1) (by omega) (by omega) (by omega)
        simp only [OMA.S_oeis_a360378.wythoff, Nat.cast_add, hk1', hk2']
        have hidx1 : c + 1 - (k + 2) = (c + 1 - (k + 3)) + 1 := by omega
        have hidx2 : c + 1 - (k + 1) = (c + 1 - (k + 3)) + 2 := by omega
        have hrec : u (c + 1 - (k + 1)) = u (c + 1 - (k + 3)) - u (c + 1 - (k + 2)) := by
          rw [hidx2, hidx1]; rfl
        have heq : c + 1 - (k + 1 + 1 + 1) = c + 1 - (k + 3) := by omega
        rw [heq]; omega
  refine ⟨r, hr_pos, ?_⟩
  have hz : (OMA.S_oeis_a360378.wythoff r c : ℤ) = (N : ℤ) := by
    have := hwythoff_eq c hc le_rfl
    simpa [show c + 1 - c = 1 by omega, u, backFib] using this
  exact_mod_cast hz

/-! ## Section 2: Additive characters, Fejér kernel, and reduction to exponential sums -/

/-- Additive character `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

@[simp]
lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← e_add, neg_add_cancel, e_zero])

lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  simp only [e, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofNat, Complex.ofReal_neg]
  congr 1; ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  have h : (2 * Real.pi * Complex.I * ((n : ℤ) : ℝ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [e, h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_nat (n : ℕ) : e (n : ℝ) = 1 := by
  simpa using e_int (n : ℤ)

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

/-- Distance from `x : ℝ` to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub (x : ℝ) (z : ℤ) : distInt x ≤ |x - z| := round_le x z

@[simp]
lemma distInt_add_int (x : ℝ) (z : ℤ) : distInt (x + z) = distInt x := by
  simp only [distInt, round_add_intCast, Int.cast_add]
  ring_nf

@[simp]
lemma distInt_sub_int (x : ℝ) (z : ℤ) : distInt (x - z) = distInt x := by
  simpa [sub_eq_add_neg] using distInt_add_int x (-z)

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · calc distInt (-x) ≤ |-x - (-round x : ℤ)| := distInt_le_abs_sub (-x) (-round x)
      _ = distInt x := by rw [Int.cast_neg, abs_sub_comm]; simp [distInt, add_comm, sub_eq_add_neg]
  · calc distInt x ≤ |x - (-round (-x) : ℤ)| := distInt_le_abs_sub x (-round (-x))
      _ = distInt (-x) := by rw [Int.cast_neg, abs_sub_comm]; simp [distInt, add_comm, sub_eq_add_neg]

lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  calc distInt (x + y) ≤ |x + y - (round x + round y : ℤ)| := distInt_le_abs_sub _ _
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ distInt x + distInt y := abs_add_le _ _

lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  simpa [sub_eq_add_neg, distInt_neg] using distInt_add_le x (-y)

lemma four_mul_distInt_le_norm_e_sub_one (x : ℝ) : 4 * distInt x ≤ ‖e x - 1‖ := by
  let u : ℝ := x - (round x : ℝ)
  have hu_abs : |u| = distInt x := rfl
  have hu_le : |u| ≤ 1 / 2 := distInt_le_half x
  have hex : e x = e u := by
    have hx : x = u + (round x : ℤ) := by dsimp [u]; ring
    rw [hx, e_add, e_int, mul_one]
  have hsin : e u - 1 = e (u / 2) * (2 * Complex.I * Complex.sin ((Real.pi * u : ℝ))) := by
    rw [Complex.ofReal_mul, Complex.sin]
    have h1 : Complex.exp ((Real.pi * u : ℂ) * Complex.I) = e (u / 2) := by
      simp only [e]; congr 1; push_cast; ring
    have h2 : Complex.exp (-(Real.pi * u : ℂ) * Complex.I) = e (-u / 2) := by
      simp only [e]; congr 1; push_cast; ring
    have hmul1 : e (u / 2) * e (u / 2) = e u := by
      rw [← e_add]; congr 1; ring
    have hmul2 : e (u / 2) * e (-u / 2) = 1 := by
      rw [← e_add, show u / 2 + -u / 2 = 0 by ring, e_zero]
    rw [h1, h2]
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    calc e u - 1 = e (u / 2) * e (u / 2) - e (u / 2) * e (-u / 2) := by rw [hmul1, hmul2]
      _ = e (u / 2) * (e (u / 2) - e (-u / 2)) := by ring
      _ = e (u / 2) * ((e (-u / 2) - e (u / 2)) * (Complex.I * Complex.I)) := by rw [hI2]; ring
      _ = e (u / 2) * (2 * Complex.I * ((e (-u / 2) - e (u / 2)) * Complex.I / 2)) := by ring
  have hnorm : ‖e u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    rw [hsin, norm_mul, norm_e, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  have hbound : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h0 : 0 ≤ Real.pi * |u| := mul_nonneg hpi.le (abs_nonneg u)
    have hpi2 : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith
    have hsin_ge := Real.mul_le_sin h0 hpi2
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |u|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have habs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu, abs_of_nonneg]
        simpa [abs_of_nonneg hu] using hsin_nonneg
      · have hneg : Real.sin (Real.pi * |u|) = -Real.sin (Real.pi * u) := by
          rw [abs_of_neg hu, show Real.pi * -u = -(Real.pi * u) by ring, Real.sin_neg]
        rw [← abs_neg (Real.sin (Real.pi * u)), ← hneg, abs_of_nonneg hsin_nonneg]
    rw [habs]
    calc 2 * |u| = 2 / Real.pi * (Real.pi * |u|) := by field_simp [hpi.ne']
      _ ≤ Real.sin (Real.pi * |u|) := hsin_ge
  rw [hex, hnorm, ← hu_abs]
  linarith

/-- Standard geometric-sum upper bound `min(L, 1 / (2 ‖x‖))`, guarded against `‖x‖ = 0`. -/
noncomputable def minBound (L x : ℝ) : ℝ :=
  if distInt x = 0 then L else min L (1 / (2 * distInt x))

lemma minBound_nonneg {L x : ℝ} (hL : 0 ≤ L) : 0 ≤ minBound L x := by
  unfold minBound
  split_ifs
  · exact hL
  · exact le_min hL (div_nonneg zero_le_one (mul_nonneg zero_le_two (distInt_nonneg x)))

lemma minBound_le_left {L x : ℝ} : minBound L x ≤ L := by
  unfold minBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma minBound_mono {L₁ L₂ x : ℝ} (h : L₁ ≤ L₂) : minBound L₁ x ≤ minBound L₂ x := by
  unfold minBound
  split_ifs
  · exact h
  · exact min_le_min_right _ h

@[simp]
lemma minBound_neg (L x : ℝ) : minBound L (-x) = minBound L x := by
  simp [minBound, distInt_neg]

@[simp]
lemma minBound_add_int (L x : ℝ) (z : ℤ) : minBound L (x + z) = minBound L x := by
  simp [minBound, distInt_add_int]

lemma minBound_le_inv_two_mul {L x : ℝ} (hx : distInt x ≠ 0) :
    minBound L x ≤ 1 / (2 * distInt x) := by
  simp only [minBound, if_neg hx, min_le_right]

lemma norm_sum_Ioc_e_le (a b : ℕ) {L : ℝ} (hL : ((b - a : ℕ) : ℝ) ≤ L) (α : ℝ) :
    ‖∑ n ∈ Finset.Ioc a b, e ((n : ℝ) * α)‖ ≤ minBound L α := by
  have htriv : ‖∑ n ∈ Finset.Ioc a b, e ((n : ℝ) * α)‖ ≤ L := by
    calc ‖∑ n ∈ Finset.Ioc a b, e ((n : ℝ) * α)‖
        ≤ ∑ n ∈ Finset.Ioc a b, ‖e ((n : ℝ) * α)‖ := norm_sum_le _ _
      _ = ((b - a : ℕ) : ℝ) := by simp [norm_e, Nat.card_Ioc]
      _ ≤ L := hL
  by_cases hd : distInt α = 0
  · simp [minBound, hd, htriv]
  have hd_pos : 0 < distInt α := lt_of_le_of_ne (distInt_nonneg α) (Ne.symm hd)
  have hne : e α - 1 ≠ 0 := by
    have h4 : 0 < ‖e α - 1‖ := lt_of_lt_of_le (by positivity) (four_mul_distInt_le_norm_e_sub_one α)
    exact norm_ne_zero_iff.mp h4.ne'
  have hsum : ‖∑ n ∈ Finset.Ioc a b, e ((n : ℝ) * α)‖ ≤ 1 / (2 * distInt α) := by
    rcases le_or_gt b a with hba | hab
    · rw [Finset.Ioc_eq_empty (not_lt.mpr hba), Finset.sum_empty, norm_zero]
      positivity
    have hrew : ∑ n ∈ Finset.Ioc a b, e ((n : ℝ) * α) =
        e (((a + 1 : ℕ) : ℝ) * α) * ∑ k ∈ Finset.range (b - a), (e α) ^ k := by
      have hbij : ∑ n ∈ Finset.Ioc a b, e ((n : ℝ) * α) =
          ∑ k ∈ Finset.range (b - a), e (((a + 1 + k : ℕ) : ℝ) * α) := by
        refine Finset.sum_nbij' (fun n => n - (a + 1)) (fun k => a + 1 + k) ?_ ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega
        · intro n hn; rw [Finset.mem_Ioc] at hn; omega
        · intro k _; omega
        · intro n hn; rw [Finset.mem_Ioc] at hn; congr 1; congr 1; norm_cast; omega
      have hek : ∀ k : ℕ, (e α) ^ k = e ((k : ℝ) * α) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, ← e_add]
          congr 1; push_cast; ring
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hek, ← e_add]
      congr 1; push_cast; ring
    rw [hrew, norm_mul, norm_e, one_mul]
    have hgeom : (∑ k ∈ Finset.range (b - a), (e α) ^ k) * (e α - 1) = (e α) ^ (b - a) - 1 :=
      geom_sum_mul (e α) (b - a)
    have hepow : ‖(e α) ^ (b - a) - 1‖ ≤ 2 := by
      calc ‖(e α) ^ (b - a) - 1‖ ≤ ‖(e α) ^ (b - a)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, norm_e, one_pow, norm_one]
        _ = 2 := by norm_num
    have hmul_norm : ‖∑ k ∈ Finset.range (b - a), (e α) ^ k‖ * ‖e α - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hepow
    have h4 : 4 * distInt α ≤ ‖e α - 1‖ := four_mul_distInt_le_norm_e_sub_one α
    have hmul4 : ‖∑ k ∈ Finset.range (b - a), (e α) ^ k‖ * (4 * distInt α) ≤ 2 := by
      calc ‖∑ k ∈ Finset.range (b - a), (e α) ^ k‖ * (4 * distInt α)
          ≤ ‖∑ k ∈ Finset.range (b - a), (e α) ^ k‖ * ‖e α - 1‖ :=
            mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
        _ ≤ 2 := hmul_norm
    rw [le_div_iff₀ (by positivity)]
    linarith
  simp only [minBound, if_neg hd]
  exact le_min htriv hsum

lemma norm_sum_Icc_e_le (N : ℕ) {L : ℝ} (hL : (N : ℝ) ≤ L) (α : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, e ((n : ℝ) * α)‖ ≤ minBound L α := by
  have hIcc : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc]
  exact norm_sum_Ioc_e_le 0 N (by simpa using hL) α

/-- Fejér kernel `K_H(t) = (1/H) |∑_{k < H} e(k t)|²`. -/
noncomputable def fejerKernel (H : ℕ) (t : ℝ) : ℝ :=
  (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, e ((k : ℝ) * t)‖ ^ 2

lemma fejerKernel_nonneg (H : ℕ) (t : ℝ) : 0 ≤ fejerKernel H t := by
  unfold fejerKernel; positivity

lemma fejerKernel_le {H : ℕ} (hH : 1 ≤ H) (t : ℝ) : fejerKernel H t ≤ H := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hsum : ‖∑ k ∈ Finset.range H, e ((k : ℝ) * t)‖ ≤ H := by
    calc ‖∑ k ∈ Finset.range H, e ((k : ℝ) * t)‖
        ≤ ∑ k ∈ Finset.range H, ‖e ((k : ℝ) * t)‖ := norm_sum_le _ _
      _ = H := by simp [norm_e]
  unfold fejerKernel
  calc (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, e ((k : ℝ) * t)‖ ^ 2
      ≤ (1 / (H : ℝ)) * (H : ℝ) ^ 2 := by gcongr
    _ = (H : ℝ) := by field_simp [hHpos.ne']

lemma fejerKernel_le_of_distInt {H : ℕ} (hH : 1 ≤ H) {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : δ ≤ distInt t) : fejerKernel H t ≤ 1 / (4 * δ ^ 2 * H) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hdt : distInt t ≠ 0 := (lt_of_lt_of_le hδ ht).ne'
  have hsum : ‖∑ k ∈ Finset.range H, e ((k : ℝ) * t)‖ ≤ 1 / (2 * δ) := by
    have hIoc : ∑ k ∈ Finset.range H, e ((k : ℝ) * t) =
        e (-t) * ∑ n ∈ Finset.Ioc 0 H, e ((n : ℝ) * t) := by
      have hbij : ∑ k ∈ Finset.range H, e ((k : ℝ) * t) =
          ∑ n ∈ Finset.Ioc 0 H, e (((n - 1 : ℕ) : ℝ) * t) := by
        refine Finset.sum_nbij' (fun k => k + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega
        · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
        · intro k _; omega
        · intro n hn; rw [Finset.mem_Ioc] at hn; omega
        · intro k _; rfl
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      rw [← e_add]
      congr 1
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn.1, Nat.cast_one]
      rw [hcast]; ring
    rw [hIoc, norm_mul, norm_e, one_mul]
    calc ‖∑ n ∈ Finset.Ioc 0 H, e ((n : ℝ) * t)‖
        ≤ minBound H t := norm_sum_Ioc_e_le 0 H (by simp) t
      _ ≤ 1 / (2 * distInt t) := minBound_le_inv_two_mul hdt
      _ ≤ 1 / (2 * δ) := by gcongr
  unfold fejerKernel
  calc (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, e ((k : ℝ) * t)‖ ^ 2
      ≤ (1 / (H : ℝ)) * (1 / (2 * δ)) ^ 2 := by gcongr
    _ = 1 / (4 * δ ^ 2 * H) := by ring

lemma distInt_sub_mid_ge {a b t : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (ht : ¬(a < Int.fract t ∧ Int.fract t < b)) :
    (b - a) / 2 ≤ distInt (t - (a + b) / 2) := by
  let f := Int.fract t
  have hf0 : 0 ≤ f := Int.fract_nonneg t
  have hf1 : f < 1 := Int.fract_lt_one t
  have hshift : distInt (t - (a + b) / 2) = distInt (f - (a + b) / 2) := by
    have ht_eq : t - (a + b) / 2 = (f - (a + b) / 2) + (⌊t⌋ : ℤ) := by
      dsimp [f]; rw [Int.fract]; ring
    rw [ht_eq, distInt_add_int]
  rw [hshift, distInt]
  have hcases : f ≤ a ∨ b ≤ f := by
    by_contra h
    push Not at h
    exact ht ⟨h.1, h.2⟩
  have hmid : (a + b) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbound : |f - (a + b) / 2 - (round (f - (a + b) / 2) : ℝ)| ≥ (b - a) / 2 := by
    -- Either round = 0, round = -1, or round = 1 (or any integer z)
    let z : ℤ := round (f - (a + b) / 2)
    change (b - a) / 2 ≤ |f - (a + b) / 2 - (z : ℝ)|
    rcases le_or_gt z (-1) with hz1 | hz1
    · have hzR : (z : ℝ) ≤ -1 := by exact_mod_cast hz1
      have hpos : f - (a + b) / 2 - (z : ℝ) ≥ f - (a + b) / 2 + 1 := by linarith
      have hge : (b - a) / 2 ≤ f - (a + b) / 2 + 1 := by linarith
      calc (b - a) / 2 ≤ f - (a + b) / 2 - (z : ℝ) := by linarith
        _ ≤ |f - (a + b) / 2 - (z : ℝ)| := le_abs_self _
    · rcases le_or_gt 1 z with hz2 | hz2
      · have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
        have hneg : (z : ℝ) - (f - (a + b) / 2) ≥ 1 - f + (a + b) / 2 := by linarith
        have hge : (b - a) / 2 ≤ 1 - f + (a + b) / 2 := by linarith
        calc (b - a) / 2 ≤ -(f - (a + b) / 2 - (z : ℝ)) := by linarith
          _ ≤ |f - (a + b) / 2 - (z : ℝ)| := neg_le_abs _
      · have hz0 : z = 0 := by omega
        rw [hz0, Int.cast_zero, sub_zero]
        rcases hcases with hfa | hbf
        · calc (b - a) / 2 ≤ (a + b) / 2 - f := by linarith
            _ ≤ |f - (a + b) / 2| := by rw [abs_sub_comm]; exact le_abs_self _
        · calc (b - a) / 2 ≤ f - (a + b) / 2 := by linarith
            _ ≤ |f - (a + b) / 2| := le_abs_self _
  exact hbound

lemma fejer_kernel_fourier_eq (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    (fejerKernel H t : ℂ) = 1 + ∑ h ∈ Finset.Ico 1 H,
      (((H - h : ℕ) : ℝ) / (H : ℝ) : ℂ) * (e ((h : ℝ) * t) + e (-(h : ℝ) * t)) := by
  have hHne : (H : ℂ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
  have hnormsq : ((‖∑ k ∈ Finset.range H, e ((k : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      (∑ k ∈ Finset.range H, e ((k : ℝ) * t)) * star (∑ j ∈ Finset.range H, e ((j : ℝ) * t)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  have hfejer : (fejerKernel H t : ℂ) = (1 / (H : ℂ)) *
      ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H, e (((k : ℤ) - (j : ℤ)) * t) := by
    unfold fejerKernel
    rw [Complex.ofReal_mul, hnormsq]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [star_sum (s := Finset.range H) (f := fun j => e ((j : ℝ) * t)), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_e, ← e_add]
    congr 1
    push_cast; ring
  rw [hfejer]
  let S := Finset.range H ×ˢ Finset.range H
  have hprod : ∑ k ∈ Finset.range H, ∑ j ∈ Finset.range H, e (((k : ℤ) - (j : ℤ)) * t) =
      ∑ p ∈ S, e (((p.1 : ℤ) - (p.2 : ℤ)) * t) := (Finset.sum_product' _ _ _).symm
  rw [hprod]
  let S0 := S.filter fun p => p.1 = p.2
  let Spos := S.filter fun p => p.2 < p.1
  let Sneg := S.filter fun p => p.1 < p.2
  have hpart1 : S = S0 ∪ (Spos ∪ Sneg) := by
    ext p
    simp only [S0, Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    by_cases hp : p ∈ S
    · simp only [hp, true_and]
      have : p.1 = p.2 ∨ p.2 < p.1 ∨ p.1 < p.2 := by omega
      tauto
    · simp [hp]
  have hdisj1 : Disjoint S0 (Spos ∪ Sneg) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S0, Spos, Sneg, Finset.mem_union, Finset.mem_filter] at hp1 hp2; omega
  have hdisj2 : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Spos, Sneg, Finset.mem_filter] at hp1 hp2; omega
  rw [hpart1, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hS0 : ∑ p ∈ S0, e (((p.1 : ℤ) - (p.2 : ℤ)) * t) = (H : ℂ) := by
    have hbij : ∑ p ∈ S0, e (((p.1 : ℤ) - (p.2 : ℤ)) * t) = ∑ _k ∈ Finset.range H, (1 : ℂ) := by
      refine Finset.sum_nbij' (fun p => p.1) (fun k => (k, k)) ?_ ?_ ?_ ?_ ?_
      · intro p hp; simp only [S0, S, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
      · intro k hk; simp [S0, S, hk]
      · intro p hp; simp only [S0, Finset.mem_filter] at hp; ext <;> [rfl; exact hp.2]
      · intro _ _; rfl
      · intro p hp; simp only [S0, Finset.mem_filter] at hp; simp [hp.2]
    rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hSpos : ∑ p ∈ Spos, e (((p.1 : ℤ) - (p.2 : ℤ)) * t) =
      ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℂ) * e ((h : ℝ) * t) := by
    have hfib : ∑ p ∈ Spos, e (((p.1 : ℤ) - (p.2 : ℤ)) * t) =
        ∑ h ∈ Finset.Ico 1 H, ∑ p ∈ Spos.filter (fun p => p.1 - p.2 = h),
          e (((p.1 : ℤ) - (p.2 : ℤ)) * t) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro p hp
      simp only [Spos, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_Ico]; omega
    rw [hfib]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [Finset.mem_Ico] at hh
    have hconst : ∑ p ∈ Spos.filter (fun p => p.1 - p.2 = h), e (((p.1 : ℤ) - (p.2 : ℤ)) * t) =
        ∑ _j ∈ Finset.range (H - h), e ((h : ℝ) * t) := by
      refine Finset.sum_nbij' (fun p => p.2) (fun j => (j + h, j)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Spos, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_range]; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [Spos, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro p hp
        simp only [Spos, Finset.mem_filter] at hp
        ext <;> omega
      · intro _ _; rfl
      · intro p hp
        simp only [Spos, Finset.mem_filter] at hp
        congr 1
        have hcast : ((p.1 : ℤ) - (p.2 : ℤ) : ℝ) = (h : ℝ) := by
          have : p.1 - p.2 = h := hp.2
          have : p.2 < p.1 := hp.1.2
          exact_mod_cast (by omega : (p.1 : ℤ) - (p.2 : ℤ) = (h : ℤ))
        rw [hcast]
    rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hSneg : ∑ p ∈ Sneg, e (((p.1 : ℤ) - (p.2 : ℤ)) * t) =
      ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℂ) * e (-(h : ℝ) * t) := by
    have hfib : ∑ p ∈ Sneg, e (((p.1 : ℤ) - (p.2 : ℤ)) * t) =
        ∑ h ∈ Finset.Ico 1 H, ∑ p ∈ Sneg.filter (fun p => p.2 - p.1 = h),
          e (((p.1 : ℤ) - (p.2 : ℤ)) * t) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro p hp
      simp only [Sneg, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_Ico]; omega
    rw [hfib]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [Finset.mem_Ico] at hh
    have hconst : ∑ p ∈ Sneg.filter (fun p => p.2 - p.1 = h), e (((p.1 : ℤ) - (p.2 : ℤ)) * t) =
        ∑ _k ∈ Finset.range (H - h), e (-(h : ℝ) * t) := by
      refine Finset.sum_nbij' (fun p => p.1) (fun k => (k, k + h)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Sneg, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_range]; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        simp only [Sneg, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro p hp
        simp only [Sneg, Finset.mem_filter] at hp
        ext <;> omega
      · intro _ _; rfl
      · intro p hp
        simp only [Sneg, Finset.mem_filter] at hp
        congr 1
        have hcast : ((p.1 : ℤ) - (p.2 : ℤ) : ℝ) = -(h : ℝ) := by
          have : p.2 - p.1 = h := hp.2
          have : p.1 < p.2 := hp.1.2
          exact_mod_cast (by omega : (p.1 : ℤ) - (p.2 : ℤ) = -(h : ℤ))
        rw [hcast]
    rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hS0, hSpos, hSneg, mul_add, mul_add, one_div_mul_cancel hHne]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  push_cast; ring

lemma fejer_weighted_sum_ge (H N : ℕ) (hH : 1 ≤ H) (x₀ : ℝ) :
    Chebyshev.psi N -
      2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) * e ((n : ℝ) * ((h : ℝ) * φ))‖ ≤
      ∑ n ∈ Finset.Icc 1 N, Λ n * fejerKernel H ((n : ℝ) * φ - x₀) := by
  have hpsi : Chebyshev.psi N = ∑ n ∈ Finset.Icc 1 N, Λ n := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    exact Finset.sum_congr (by ext n; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega) (fun _ _ => rfl)
  let S := fun h : ℕ => ∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) * e ((n : ℝ) * ((h : ℝ) * φ))
  let R : ℂ := ∑ h ∈ Finset.Ico 1 H,
    (((H - h : ℕ) : ℝ) / (H : ℝ) : ℂ) *
      (e (-(h : ℝ) * x₀) * S h + e ((h : ℝ) * x₀) * star (S h))
  have hdecomp : ((∑ n ∈ Finset.Icc 1 N, Λ n * fejerKernel H ((n : ℝ) * φ - x₀) : ℝ) : ℂ) =
      (Chebyshev.psi N : ℂ) + R := by
    rw [hpsi]
    push_cast
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (Λ n : ℂ) * (fejerKernel H ((n : ℝ) * φ - x₀) : ℂ) =
          (Λ n : ℂ) + ∑ h ∈ Finset.Ico 1 H, (((H - h : ℕ) : ℝ) / (H : ℝ) : ℂ) *
            (e (-(h : ℝ) * x₀) * ((Λ n : ℂ) * e ((n : ℝ) * ((h : ℝ) * φ))) +
             e ((h : ℝ) * x₀) * star ((Λ n : ℂ) * e ((n : ℝ) * ((h : ℝ) * φ)))) := by
      intro n _
      rw [fejer_kernel_fourier_eq H hH, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      have hpos : e ((h : ℝ) * ((n : ℝ) * φ - x₀)) =
          e (-(h : ℝ) * x₀) * e ((n : ℝ) * ((h : ℝ) * φ)) := by
        rw [← e_add]; congr 1; ring
      have hneg : e (-(h : ℝ) * ((n : ℝ) * φ - x₀)) =
          e ((h : ℝ) * x₀) * star (e ((n : ℝ) * ((h : ℝ) * φ))) := by
        rw [star_e, ← e_add]; congr 1; ring
      have hstar : star ((Λ n : ℂ) * e ((n : ℝ) * ((h : ℝ) * φ))) =
          (Λ n : ℂ) * star (e ((n : ℝ) * ((h : ℝ) * φ))) := by
        simp
      rw [hpos, hneg, hstar]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    dsimp only [R, S]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← star_sum]
  have hre : ∑ n ∈ Finset.Icc 1 N, Λ n * fejerKernel H ((n : ℝ) * φ - x₀) =
      Chebyshev.psi N + R.re := by
    have := congr_arg Complex.re hdecomp
    simpa using this
  have hR_bound : ‖R‖ ≤ 2 * ∑ h ∈ Finset.Ico 1 H, ‖S h‖ := by
    calc ‖R‖ ≤ ∑ h ∈ Finset.Ico 1 H,
          ‖(((H - h : ℕ) : ℝ) / (H : ℝ) : ℂ) *
            (e (-(h : ℝ) * x₀) * S h + e ((h : ℝ) * x₀) * star (S h))‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ Finset.Ico 1 H, (2 * ‖S h‖) := by
          refine Finset.sum_le_sum fun h hh => ?_
          rw [Finset.mem_Ico] at hh
          have hcoeff : ‖(((H - h : ℕ) : ℝ) / (H : ℝ) : ℂ)‖ ≤ 1 := by
            rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            rw [div_le_one (by exact_mod_cast (by omega : 0 < H))]
            exact_mod_cast Nat.sub_le H h
          have hinner : ‖e (-(h : ℝ) * x₀) * S h + e ((h : ℝ) * x₀) * star (S h)‖ ≤ 2 * ‖S h‖ := by
            calc ‖e (-(h : ℝ) * x₀) * S h + e ((h : ℝ) * x₀) * star (S h)‖
                ≤ ‖e (-(h : ℝ) * x₀) * S h‖ + ‖e ((h : ℝ) * x₀) * star (S h)‖ := norm_add_le _ _
              _ = ‖S h‖ + ‖S h‖ := by
                  rw [norm_mul, norm_e, one_mul, norm_mul, norm_e, one_mul, norm_star]
              _ = 2 * ‖S h‖ := by ring
          calc ‖(((H - h : ℕ) : ℝ) / (H : ℝ) : ℂ) *
                (e (-(h : ℝ) * x₀) * S h + e ((h : ℝ) * x₀) * star (S h))‖
              = ‖(((H - h : ℕ) : ℝ) / (H : ℝ) : ℂ)‖ *
                  ‖e (-(h : ℝ) * x₀) * S h + e ((h : ℝ) * x₀) * star (S h)‖ := norm_mul _ _
            _ ≤ 1 * (2 * ‖S h‖) := mul_le_mul hcoeff hinner (norm_nonneg _) (by positivity)
            _ = 2 * ‖S h‖ := one_mul _
      _ = 2 * ∑ h ∈ Finset.Ico 1 H, ‖S h‖ := (Finset.mul_sum _ _ _).symm
  have hre_ge : -‖R‖ ≤ R.re := by
    linarith [neg_abs_le R.re, Complex.abs_re_le_norm R]
  linarith

/-! ## Section 3: Fibonacci rational approximation and `minBound` sums -/

lemma harmonic_le_one_add_log {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (q : ℝ) := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1)]
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hlog : Real.log ((q : ℝ) / ((q : ℝ) + 1)) ≤ (q : ℝ) / ((q : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_div : Real.log ((q : ℝ) / ((q : ℝ) + 1)) = Real.log (q : ℝ) - Real.log ((q : ℝ) + 1) :=
      Real.log_div hq_pos.ne' (by positivity)
    have hstep : (1 : ℝ) / ((q + 1 : ℕ) : ℝ) ≤ Real.log ((q + 1 : ℕ) : ℝ) - Real.log (q : ℝ) := by
      push_cast
      have h1 : (q : ℝ) / ((q : ℝ) + 1) - 1 = -(1 / ((q : ℝ) + 1)) := by
        field_simp [show (q : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith
    linarith

lemma fib_le_goldenRatio_pow (k : ℕ) : (Nat.fib k : ℝ) ≤ φ ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp
    · simp [Real.one_lt_goldenRatio.le]
    · have ih1 := ih k (by omega)
      have ih2 := ih (k + 1) (by omega)
      rw [Nat.fib_add_two, Nat.cast_add]
      have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
      calc (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ)
          ≤ φ ^ k + φ ^ (k + 1) := add_le_add ih1 ih2
        _ = φ ^ k * (φ + 1) := by ring
        _ = φ ^ k * φ ^ 2 := by rw [← hsq]
        _ = φ ^ (k + 2) := by ring

lemma nat_le_fib_succ (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      have hpos : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
      have hfib : Nat.fib (n + 1 + 1 + 1) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := Nat.fib_add_two
      omega

lemma exists_fib_between {Y : ℕ} (hY : 2 ≤ Y) :
    ∃ k : ℕ, 1 ≤ k ∧ Y ≤ Nat.fib k ∧ Nat.fib k ≤ 2 * Y := by
  classical
  have hex : ∃ k : ℕ, Y ≤ Nat.fib k := ⟨Y + 1, nat_le_fib_succ Y⟩
  let k := Nat.find hex
  have hk_ge : Y ≤ Nat.fib k := Nat.find_spec hex
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk2 with hk0 | hk1 | hk2
    · rw [hk0] at hk_ge; simp at hk_ge; omega
    · rw [hk1] at hk_ge; simp at hk_ge; omega
    · rw [hk2] at hk_ge; simp at hk_ge; omega
  have hprev : Nat.fib (k - 1) < Y := by
    have := Nat.find_min hex (show k - 1 < k by omega)
    omega
  have hmono : Nat.fib (k - 2) ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
  have hrec : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
    have hidx : k = (k - 2) + 2 := by omega
    nth_rw 1 [hidx]
    rw [Nat.fib_add_two, show k - 2 + 1 = k - 1 by omega]
  refine ⟨k, by omega, hk_ge, ?_⟩
  omega

lemma exists_fib_approx {h Y : ℕ} (hh : 1 ≤ h) (hY : 2 ≤ Y) :
    ∃ a q : ℕ, Nat.Coprime a q ∧ 1 ≤ q ∧ (Y : ℝ) / (h : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * (Y : ℝ) ∧
      |(h : ℝ) * φ - (a : ℝ) / (q : ℝ)| ≤ (h : ℝ) / (q : ℝ) ^ 2 := by
  obtain ⟨k, _, hk_ge, hk_le⟩ := exists_fib_between hY
  have hfk_pos : 0 < Nat.fib k := by omega
  let g : ℕ := Nat.gcd h (Nat.fib k)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd_h : g ∣ h := Nat.gcd_dvd_left h (Nat.fib k)
  have hg_dvd_fk : g ∣ Nat.fib k := Nat.gcd_dvd_right h (Nat.fib k)
  let a : ℕ := (h / g) * Nat.fib (k + 1)
  let q : ℕ := Nat.fib k / g
  have hcop_hg : Nat.Coprime (h / g) q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_fib : Nat.Coprime (Nat.fib (k + 1)) (Nat.fib k) :=
    (Nat.fib_coprime_fib_succ k).symm
  have hcop_fq : Nat.Coprime (Nat.fib (k + 1)) q :=
    hcop_fib.coprime_dvd_right (Nat.div_dvd_of_dvd hg_dvd_fk)
  have hcop_aq : Nat.Coprime a q := hcop_hg.mul_left hcop_fq
  have hqg : q * g = Nat.fib k := Nat.div_mul_cancel hg_dvd_fk
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hfk_pos hg_dvd_fk) hg_pos
  have hq_le_fk : q ≤ Nat.fib k := Nat.div_le_self _ _
  have hq_le : (q : ℝ) ≤ 2 * (Y : ℝ) := by
    have : q ≤ 2 * Y := le_trans hq_le_fk hk_le
    exact_mod_cast this
  have hq_ge : (Y : ℝ) / (h : ℝ) ≤ (q : ℝ) := by
    have hg_le_h : g ≤ h := Nat.gcd_le_left _ (by omega)
    have hmul : Y ≤ q * h := by
      calc Y ≤ Nat.fib k := hk_ge
        _ = q * g := hqg.symm
        _ ≤ q * h := Nat.mul_le_mul_left q hg_le_h
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < h))]
    exact_mod_cast hmul
  have haq_eq : (a : ℝ) / (q : ℝ) = (h : ℝ) * ((Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ)) := by
    have hag : a * g = h * Nat.fib (k + 1) := by
      dsimp [a]
      calc (h / g) * Nat.fib (k + 1) * g = ((h / g) * g) * Nat.fib (k + 1) := by ring
        _ = h * Nat.fib (k + 1) := by rw [Nat.div_mul_cancel hg_dvd_h]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hfkR : (Nat.fib k : ℝ) ≠ 0 := by exact_mod_cast hfk_pos.ne'
    have hagR : (a : ℝ) * (g : ℝ) = (h : ℝ) * (Nat.fib (k + 1) : ℝ) := by exact_mod_cast hag
    have hqgR : (q : ℝ) * (g : ℝ) = (Nat.fib k : ℝ) := by exact_mod_cast hqg
    field_simp [hqR, hfkR]
    calc (a : ℝ) * (Nat.fib k : ℝ) = (a : ℝ) * ((q : ℝ) * (g : ℝ)) := by rw [hqgR]
      _ = ((a : ℝ) * (g : ℝ)) * (q : ℝ) := by ring
      _ = (h : ℝ) * (Nat.fib (k + 1) : ℝ) * (q : ℝ) := by rw [hagR]
      _ = (q : ℝ) * (h : ℝ) * (Nat.fib (k + 1) : ℝ) := by ring
  have herr : |(h : ℝ) * φ - (a : ℝ) / (q : ℝ)| ≤ (h : ℝ) / (q : ℝ) ^ 2 := by
    have hfkR_pos : (0 : ℝ) < (Nat.fib k : ℝ) := by exact_mod_cast hfk_pos
    have hbinet := Real.fib_succ_sub_goldenRatio_mul_fib k
    have hdiff : φ - (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ) = -(ψ ^ k) / (Nat.fib k : ℝ) := by
      calc φ - (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ)
          = (φ * (Nat.fib k : ℝ) - (Nat.fib (k + 1) : ℝ)) / (Nat.fib k : ℝ) := by
              rw [sub_div, mul_div_cancel_right₀ _ hfkR_pos.ne']
        _ = -(ψ ^ k) / (Nat.fib k : ℝ) := by rw [← hbinet]; ring
    have habs_psi : |ψ| = φ⁻¹ := by
      have hneg : ψ < 0 := Real.goldenConj_neg
      have hinv : φ⁻¹ = -ψ := Real.inv_goldenRatio
      rw [abs_of_neg hneg, hinv]
    have hle_fib : |ψ| ^ k ≤ 1 / (Nat.fib k : ℝ) := by
      rw [habs_psi, inv_pow, one_div]
      exact inv_anti₀ hfkR_pos (fib_le_goldenRatio_pow k)
    have hphi_err : |φ - (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ)| ≤ 1 / (Nat.fib k : ℝ) ^ 2 := by
      rw [hdiff, abs_div, abs_neg, abs_pow, abs_of_pos hfkR_pos]
      calc |ψ| ^ k / (Nat.fib k : ℝ) ≤ (1 / (Nat.fib k : ℝ)) / (Nat.fib k : ℝ) :=
            div_le_div_of_nonneg_right hle_fib hfkR_pos.le
        _ = 1 / (Nat.fib k : ℝ) ^ 2 := by ring
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hq_leR : (q : ℝ) ≤ (Nat.fib k : ℝ) := by exact_mod_cast hq_le_fk
    have hinv2 : 1 / (Nat.fib k : ℝ) ^ 2 ≤ 1 / (q : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hqR_pos) (sq_le_sq' (by linarith) hq_leR)
    rw [haq_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc (h : ℝ) * |φ - (Nat.fib (k + 1) : ℝ) / (Nat.fib k : ℝ)|
        ≤ (h : ℝ) * (1 / (Nat.fib k : ℝ) ^ 2) := by gcongr
      _ ≤ (h : ℝ) * (1 / (q : ℝ) ^ 2) := by gcongr
      _ = (h : ℝ) / (q : ℝ) ^ 2 := by ring
  exact ⟨a, q, hcop_aq, hq_pos, hq_ge, hq_le, herr⟩

lemma sum_minBound_block {a q h : ℕ} (hcop : Nat.Coprime a q) (hq : 1 ≤ q) (hh : 1 ≤ h)
    {α L : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ (h : ℝ) / (q : ℝ) ^ 2) (hL : 0 ≤ L) (m₀ : ℕ) :
    ∑ r ∈ Finset.range q, minBound L (((m₀ + r : ℕ) : ℝ) * α) ≤
      ((4 * h + 1 : ℕ) : ℝ) * L + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let β : ℝ := (q : ℝ) * (m₀ : ℝ) * α
  let b : ℤ := round β
  let u : ℕ → ℕ := fun r => ((b + (r : ℤ) * (a : ℤ)) % (q : ℤ)).toNat
  have hu_lt : ∀ r, u r < q := by
    intro r
    have h0 : 0 ≤ (b + (r : ℤ) * (a : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
    have hlt : (b + (r : ℤ) * (a : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
    exact_mod_cast (by omega : ((b + (r : ℤ) * (a : ℤ)) % (q : ℤ)).toNat < q)
  have hu_cast : ∀ r, (u r : ℤ) = (b + (r : ℤ) * (a : ℤ)) % (q : ℤ) := by
    intro r
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hu_inj : ∀ r₁ ∈ Finset.range q, ∀ r₂ ∈ Finset.range q, u r₁ = u r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_range] at hr₁ hr₂
    have heqZ : (b + (r₁ : ℤ) * (a : ℤ)) % (q : ℤ) = (b + (r₂ : ℤ) * (a : ℤ)) % (q : ℤ) := by
      rw [← hu_cast r₁, ← hu_cast r₂, heq]
    have hdvd : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * (a : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero]
      have hsub : ((r₁ : ℤ) - (r₂ : ℤ)) * (a : ℤ) =
          (b + (r₁ : ℤ) * (a : ℤ)) - (b + (r₂ : ℤ) * (a : ℤ)) := by ring
      rw [hsub, Int.sub_emod, heqZ, sub_self, Int.zero_emod]
    have hcopZ : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdvd_r : (q : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) :=
      hcopZ.symm.dvd_of_dvd_mul_right hdvd
    rcases hdvd_r with ⟨k, hk⟩
    have hlt1 : -(q : ℤ) < (r₁ : ℤ) - (r₂ : ℤ) := by omega
    have hlt2 : (r₁ : ℤ) - (r₂ : ℤ) < (q : ℤ) := by omega
    rcases lt_trichotomy k 0 with hk1 | rfl | hk2
    · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
      omega
    · omega
    · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
      omega
  let d : ℕ → ℕ := fun v => min v (q - v)
  have hd_le_div : ∀ r (z : ℤ), (d (u r) : ℝ) ≤
      |(b : ℝ) + (r : ℝ) * (a : ℝ) - (q : ℝ) * (z : ℝ)| := by
    intro r z
    let k : ℤ := (b + (r : ℤ) * (a : ℤ)) / (q : ℤ)
    have hdiv : b + (r : ℤ) * (a : ℤ) = (q : ℤ) * k + (u r : ℤ) := by
      rw [hu_cast r]; exact (Int.mul_ediv_add_emod _ _).symm
    have hdiff : b + (r : ℤ) * (a : ℤ) - (q : ℤ) * z = (q : ℤ) * (k - z) + (u r : ℤ) := by
      rw [hdiv]; ring
    have hur_lt : u r < q := hu_lt r
    have hq_sub : ((q - u r : ℕ) : ℤ) = (q : ℤ) - (u r : ℤ) := by omega
    have hd_Z : (d (u r) : ℤ) ≤ |b + (r : ℤ) * (a : ℤ) - (q : ℤ) * z| := by
      rw [hdiff]
      rcases lt_trichotomy (k - z) 0 with hm | hm | hm
      · have hkm : k - z ≤ -1 := by omega
        have hneg : (q : ℤ) * (k - z) + (u r : ℤ) ≤ -(q : ℤ) + (u r : ℤ) := by nlinarith
        have hle1 : (d (u r) : ℤ) ≤ (q : ℤ) - (u r : ℤ) := by
          dsimp [d]; rw [← hq_sub]; exact_mod_cast min_le_right (u r) (q - u r)
        have hle2 : (q : ℤ) - (u r : ℤ) ≤ |((q : ℤ) * (k - z) + (u r : ℤ))| := by
          have := neg_le_abs ((q : ℤ) * (k - z) + (u r : ℤ))
          linarith
        exact le_trans hle1 hle2
      · rw [hm, mul_zero, zero_add, abs_of_nonneg (by positivity)]
        dsimp [d]; exact_mod_cast min_le_left (u r) (q - u r)
      · have hkp : 1 ≤ k - z := by omega
        have hpos : (q : ℤ) + (u r : ℤ) ≤ (q : ℤ) * (k - z) + (u r : ℤ) := by nlinarith
        have hle1 : (d (u r) : ℤ) ≤ (q : ℤ) - (u r : ℤ) := by
          dsimp [d]; rw [← hq_sub]; exact_mod_cast min_le_right (u r) (q - u r)
        have hle2 : (q : ℤ) - (u r : ℤ) ≤ |((q : ℤ) * (k - z) + (u r : ℤ))| := by
          have := le_abs_self ((q : ℤ) * (k - z) + (u r : ℤ))
          linarith
        exact le_trans hle1 hle2
    exact_mod_cast hd_Z
  have hdist_ge : ∀ r ∈ Finset.range q, 2 * h < d (u r) →
      (d (u r) : ℝ) / (2 * (q : ℝ)) ≤ distInt (((m₀ + r : ℕ) : ℝ) * α) := by
    intro r hr hdu
    rw [Finset.mem_range] at hr
    let x : ℝ := ((m₀ + r : ℕ) : ℝ) * α
    let z : ℤ := round x
    have hdz := hd_le_div r z
    have hsplit : (b : ℝ) + (r : ℝ) * (a : ℝ) - (q : ℝ) * (z : ℝ) =
        ((b : ℝ) - β) - (r : ℝ) * (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) +
          (q : ℝ) * (x - (z : ℝ)) := by
      dsimp [β, x]
      push_cast
      field_simp [hqR.ne']
      ring
    have hβ : |(b : ℝ) - β| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round β
    have hrat : |(r : ℝ) * (q : ℝ) * (α - (a : ℝ) / (q : ℝ))| ≤ (h : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hqR.le]
      have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.le
      calc (r : ℝ) * (q : ℝ) * |α - (a : ℝ) / (q : ℝ)|
          ≤ (q : ℝ) * (q : ℝ) * ((h : ℝ) / (q : ℝ) ^ 2) := by gcongr
        _ = (h : ℝ) := by field_simp [hqR.ne']
    have htri : |(b : ℝ) + (r : ℝ) * (a : ℝ) - (q : ℝ) * (z : ℝ)| ≤
        |(b : ℝ) - β| + |(r : ℝ) * (q : ℝ) * (α - (a : ℝ) / (q : ℝ))| +
          (q : ℝ) * distInt x := by
      rw [hsplit]
      calc |((b : ℝ) - β) - (r : ℝ) * (q : ℝ) * (α - (a : ℝ) / (q : ℝ)) + (q : ℝ) * (x - (z : ℝ))|
          ≤ |((b : ℝ) - β) - (r : ℝ) * (q : ℝ) * (α - (a : ℝ) / (q : ℝ))| + |(q : ℝ) * (x - (z : ℝ))| :=
            abs_add_le _ _
        _ ≤ (|(b : ℝ) - β| + |(r : ℝ) * (q : ℝ) * (α - (a : ℝ) / (q : ℝ))|) + (q : ℝ) * distInt x := by
            gcongr
            · exact abs_sub _ _
            · rw [abs_mul, abs_of_nonneg hqR.le]; rfl
    have hduR : (2 * (h : ℝ) + 1) ≤ (d (u r) : ℝ) := by exact_mod_cast hdu
    have hqdist : (d (u r) : ℝ) / 2 ≤ (q : ℝ) * distInt x := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  let S_sm := (Finset.range q).filter (fun r => d (u r) ≤ 2 * h)
  let S_lg := (Finset.range q).filter (fun r => 2 * h < d (u r))
  have hsum_split : ∑ r ∈ Finset.range q, minBound L (((m₀ + r : ℕ) : ℝ) * α) =
      (∑ r ∈ S_sm, minBound L (((m₀ + r : ℕ) : ℝ) * α)) +
      (∑ r ∈ S_lg, minBound L (((m₀ + r : ℕ) : ℝ) * α)) := by
    have hS_lg : S_lg = (Finset.range q).filter (fun r => ¬(d (u r) ≤ 2 * h)) := by
      ext r; simp [S_lg]
    rw [hS_lg]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => d (u r) ≤ 2 * h) _).symm
  have hS_sm_card : S_sm.card ≤ 4 * h + 1 := by
    have himg : S_sm.card ≤ ((Finset.range q).filter (fun v => d v ≤ 2 * h)).card := by
      refine Finset.card_le_card_of_injOn u (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ heq => ?_)
      · simp only [S_sm, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
        exact ⟨hu_lt r, hr.2⟩
      · simp only [S_sm, Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
        exact hu_inj r₁ hr₁.1 r₂ hr₂.1 heq
    have hsub : (Finset.range q).filter (fun v => d v ≤ 2 * h) ⊆
        Finset.Icc 0 (2 * h) ∪ Finset.Ico (q - 2 * h) q := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc,
        Finset.mem_Ico] at hv ⊢
      have : v ≤ 2 * h ∨ q - v ≤ 2 * h := by
        dsimp [d] at hv
        exact min_le_iff.mp hv.2
      omega
    have hcard_union : ((Finset.range q).filter (fun v => d v ≤ 2 * h)).card ≤
        (Finset.Icc 0 (2 * h)).card + (Finset.Ico (q - 2 * h) q).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc1 : (Finset.Icc 0 (2 * h)).card = 2 * h + 1 := by simp
    have hc2 : (Finset.Ico (q - 2 * h) q).card ≤ 2 * h := by
      rw [Nat.card_Ico]; omega
    omega
  have hS_sm_bound : ∑ r ∈ S_sm, minBound L (((m₀ + r : ℕ) : ℝ) * α) ≤
      ((4 * h + 1 : ℕ) : ℝ) * L := by
    calc ∑ r ∈ S_sm, minBound L (((m₀ + r : ℕ) : ℝ) * α)
        ≤ ∑ _r ∈ S_sm, L := Finset.sum_le_sum fun _ _ => minBound_le_left
      _ = (S_sm.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((4 * h + 1 : ℕ) : ℝ) * L := by gcongr
  let S_lg1 := S_lg.filter (fun r => u r ≤ q - u r)
  let S_lg2 := S_lg.filter (fun r => q - u r < u r)
  have hS_lg_split : ∑ r ∈ S_lg, minBound L (((m₀ + r : ℕ) : ℝ) * α) =
      (∑ r ∈ S_lg1, minBound L (((m₀ + r : ℕ) : ℝ) * α)) +
      (∑ r ∈ S_lg2, minBound L (((m₀ + r : ℕ) : ℝ) * α)) := by
    have hS_lg2 : S_lg2 = S_lg.filter (fun r => ¬(u r ≤ q - u r)) := by
      ext r; simp [S_lg2]
    rw [hS_lg2]
    exact (Finset.sum_filter_add_sum_filter_not S_lg (fun r => u r ≤ q - u r) _).symm
  have hterm_lg : ∀ r ∈ S_lg, minBound L (((m₀ + r : ℕ) : ℝ) * α) ≤ (q : ℝ) / (d (u r) : ℝ) := by
    intro r hr
    simp only [S_lg, Finset.mem_filter, Finset.mem_range] at hr
    have hge := hdist_ge r (Finset.mem_range.mpr hr.1) hr.2
    have hd_pos : 0 < d (u r) := by omega
    have hdist_pos : 0 < distInt (((m₀ + r : ℕ) : ℝ) * α) :=
      lt_of_lt_of_le (by positivity) hge
    calc minBound L (((m₀ + r : ℕ) : ℝ) * α)
        ≤ 1 / (2 * distInt (((m₀ + r : ℕ) : ℝ) * α)) :=
          minBound_le_inv_two_mul hdist_pos.ne'
      _ ≤ 1 / (2 * ((d (u r) : ℝ) / (2 * (q : ℝ)))) := by gcongr
      _ = (q : ℝ) / (d (u r) : ℝ) := by field_simp [hqR.ne', show (d (u r) : ℝ) ≠ 0 by positivity]
  have hS_lg1_bound : ∑ r ∈ S_lg1, minBound L (((m₀ + r : ℕ) : ℝ) * α) ≤
      (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have h1 : ∑ r ∈ S_lg1, minBound L (((m₀ + r : ℕ) : ℝ) * α) ≤
        ∑ r ∈ S_lg1, (q : ℝ) / (u r : ℝ) := by
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [S_lg1, Finset.mem_filter] at hr
      have hdu : d (u r) = u r := min_eq_left hr.2
      simpa [hdu] using hterm_lg r hr.1
    have h2 : ∑ r ∈ S_lg1, (q : ℝ) / (u r : ℝ) ≤ ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) := by
      have himg : ∑ r ∈ S_lg1, (q : ℝ) / (u r : ℝ) =
          ∑ j ∈ S_lg1.image u, (q : ℝ) / (j : ℝ) := by
        symm
        refine Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq => ?_
        simp only [S_lg1, S_lg, Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
        exact hu_inj r₁ hr₁.1.1 r₂ hr₂.1.1 heq
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
      rw [Finset.mem_image] at hj
      rcases hj with ⟨r, hr, rfl⟩
      simp only [S_lg1, S_lg, Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      have hdu : d (u r) = u r := min_eq_left hr.2
      have hlt := hu_lt r
      omega
    have h3 : ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) = (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc ∑ r ∈ S_lg1, minBound L (((m₀ + r : ℕ) : ℝ) * α)
        ≤ ∑ r ∈ S_lg1, (q : ℝ) / (u r : ℝ) := h1
      _ ≤ ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) := h2
      _ = (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := h3
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by gcongr; exact harmonic_le_one_add_log hq
  have hS_lg2_bound : ∑ r ∈ S_lg2, minBound L (((m₀ + r : ℕ) : ℝ) * α) ≤
      (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have h1 : ∑ r ∈ S_lg2, minBound L (((m₀ + r : ℕ) : ℝ) * α) ≤
        ∑ r ∈ S_lg2, (q : ℝ) / ((q - u r : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [S_lg2, Finset.mem_filter] at hr
      have hdu : d (u r) = q - u r := min_eq_right hr.2.le
      simpa [hdu] using hterm_lg r hr.1
    have h2 : ∑ r ∈ S_lg2, (q : ℝ) / ((q - u r : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) := by
      have himg : ∑ r ∈ S_lg2, (q : ℝ) / ((q - u r : ℕ) : ℝ) =
          ∑ j ∈ S_lg2.image (fun r => q - u r), (q : ℝ) / (j : ℝ) := by
        symm
        refine Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq => ?_
        simp only [S_lg2, S_lg, Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
        have hlt1 := hu_lt r₁
        have hlt2 := hu_lt r₂
        exact hu_inj r₁ hr₁.1.1 r₂ hr₂.1.1 (by omega)
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
      rw [Finset.mem_image] at hj
      rcases hj with ⟨r, hr, rfl⟩
      simp only [S_lg2, S_lg, Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      have hdu : d (u r) = q - u r := min_eq_right hr.2.le
      omega
    have h3 : ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) = (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc ∑ r ∈ S_lg2, minBound L (((m₀ + r : ℕ) : ℝ) * α)
        ≤ ∑ r ∈ S_lg2, (q : ℝ) / ((q - u r : ℕ) : ℝ) := h1
      _ ≤ ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) := h2
      _ = (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := h3
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by gcongr; exact harmonic_le_one_add_log hq
  linarith

lemma sum_minBound_Icc {a q h : ℕ} (hcop : Nat.Coprime a q) (hq : 1 ≤ q) (hh : 1 ≤ h)
    {α L : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ (h : ℝ) / (q : ℝ) ^ 2) (hL : 0 ≤ L) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, minBound L ((m : ℝ) * α) ≤
      2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) *
        ((M : ℝ) * L / (q : ℝ) + L + (M : ℝ) + (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hlog_ge : 1 ≤ 1 + Real.log (q : ℝ) := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    linarith
  let P := Finset.range (M / q + 1) ×ˢ Finset.range q
  let f := fun (p : ℕ × ℕ) => 1 + p.1 * q + p.2
  have hf_inj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [P, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have hmul : p₁.1 * q + p₁.2 = p₂.1 * q + p₂.2 := by dsimp [f] at heq; omega
    have hdiv1 : (p₁.1 * q + p₁.2) / q = p₁.1 := by
      rw [mul_comm p₁.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt hp₁.2, add_zero]
    have hdiv2 : (p₂.1 * q + p₂.2) / q = p₂.1 := by
      rw [mul_comm p₂.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt hp₂.2, add_zero]
    have h1 : p₁.1 = p₂.1 := by rw [← hdiv1, ← hdiv2, hmul]
    rw [h1] at hmul
    ext <;> omega
  have hcov : Finset.Icc 1 M ⊆ P.image f := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_image]
    refine ⟨((m - 1) / q, (m - 1) % q), ?_, ?_⟩
    · simp only [P, Finset.mem_product, Finset.mem_range]
      have : (m - 1) / q ≤ M / q := Nat.div_le_div_right (by omega)
      exact ⟨by omega, Nat.mod_lt _ hq⟩
    · dsimp [f]
      have hdiv := Nat.div_add_mod (m - 1) q
      rw [mul_comm]
      omega
  have hsum_cov : ∑ m ∈ Finset.Icc 1 M, minBound L ((m : ℝ) * α) ≤
      ∑ j ∈ Finset.range (M / q + 1), ∑ r ∈ Finset.range q,
        minBound L (((1 + j * q + r : ℕ) : ℝ) * α) := by
    calc ∑ m ∈ Finset.Icc 1 M, minBound L ((m : ℝ) * α)
        ≤ ∑ m ∈ P.image f, minBound L ((m : ℝ) * α) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => minBound_nonneg hL)
      _ = ∑ p ∈ P, minBound L (((f p : ℕ) : ℝ) * α) := Finset.sum_image hf_inj
      _ = ∑ j ∈ Finset.range (M / q + 1), ∑ r ∈ Finset.range q,
            minBound L (((1 + j * q + r : ℕ) : ℝ) * α) := Finset.sum_product _ _ _
  have hblk : ∀ j ∈ Finset.range (M / q + 1),
      ∑ r ∈ Finset.range q, minBound L (((1 + j * q + r : ℕ) : ℝ) * α) ≤
        ((4 * h + 1 : ℕ) : ℝ) * L + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) :=
    fun j _ => sum_minBound_block hcop hq hh hα hL (1 + j * q)
  have hblocks : ∑ j ∈ Finset.range (M / q + 1), ∑ r ∈ Finset.range q,
        minBound L (((1 + j * q + r : ℕ) : ℝ) * α) ≤
      (((M / q + 1 : ℕ) : ℝ)) *
        (((4 * h + 1 : ℕ) : ℝ) * L + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    calc _ ≤ ∑ _j ∈ Finset.range (M / q + 1),
          (((4 * h + 1 : ℕ) : ℝ) * L + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum hblk
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdiv_le : ((M / q + 1 : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) + 1 := by
    push_cast
    gcongr
    rw [le_div_iff₀ hqR]
    exact_mod_cast Nat.div_mul_le_self M q
  have h4h1 : (1 : ℝ) ≤ ((4 * h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * h + 1)
  have hprod : ((M : ℝ) / (q : ℝ) + 1) *
        (((4 * h + 1 : ℕ) : ℝ) * L + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
      2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) *
        ((M : ℝ) * L / (q : ℝ) + L + (M : ℝ) + (q : ℝ)) := by
    have hMq : ((M : ℝ) / (q : ℝ)) * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) =
        (M : ℝ) * (2 * (1 + Real.log (q : ℝ))) := by field_simp [hqR.ne']
    have hB1 : ((4 * h + 1 : ℕ) : ℝ) * L ≤
        2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * L := by
      have : L ≤ 2 * (1 + Real.log (q : ℝ)) * L := by nlinarith
      nlinarith
    have hB2 : 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
        2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * (q : ℝ) := by
      have : (1 : ℝ) * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
          ((4 * h + 1 : ℕ) : ℝ) * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        gcongr
      linarith
    have hM : (M : ℝ) * (2 * (1 + Real.log (q : ℝ))) ≤
        2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * (M : ℝ) := by
      have : 1 * ((M : ℝ) * (2 * (1 + Real.log (q : ℝ)))) ≤
          ((4 * h + 1 : ℕ) : ℝ) * ((M : ℝ) * (2 * (1 + Real.log (q : ℝ)))) := by
        gcongr
      linarith
    have hML : ((M : ℝ) / (q : ℝ)) * (((4 * h + 1 : ℕ) : ℝ) * L) ≤
        2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * ((M : ℝ) * L / (q : ℝ)) := by
      have h0 : 0 ≤ (M : ℝ) / (q : ℝ) := by positivity
      calc ((M : ℝ) / (q : ℝ)) * (((4 * h + 1 : ℕ) : ℝ) * L)
          ≤ ((M : ℝ) / (q : ℝ)) * (2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * L) :=
            mul_le_mul_of_nonneg_left hB1 h0
        _ = 2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * ((M : ℝ) * L / (q : ℝ)) := by ring
    calc ((M : ℝ) / (q : ℝ) + 1) *
          (((4 * h + 1 : ℕ) : ℝ) * L + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))
        = ((M : ℝ) / (q : ℝ)) * (((4 * h + 1 : ℕ) : ℝ) * L) +
          ((M : ℝ) / (q : ℝ)) * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) +
          (((4 * h + 1 : ℕ) : ℝ) * L + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by ring
      _ = ((M : ℝ) / (q : ℝ)) * (((4 * h + 1 : ℕ) : ℝ) * L) +
          (M : ℝ) * (2 * (1 + Real.log (q : ℝ))) +
          (((4 * h + 1 : ℕ) : ℝ) * L + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by rw [hMq]
      _ ≤ 2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * ((M : ℝ) * L / (q : ℝ)) +
          2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * (M : ℝ) +
          (2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * L +
           2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) * (q : ℝ)) := by linarith
      _ = 2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) *
            ((M : ℝ) * L / (q : ℝ) + L + (M : ℝ) + (q : ℝ)) := by ring
  have hnonneg : 0 ≤ ((4 * h + 1 : ℕ) : ℝ) * L + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    positivity
  calc ∑ m ∈ Finset.Icc 1 M, minBound L ((m : ℝ) * α)
      ≤ _ := hsum_cov
    _ ≤ _ := hblocks
    _ ≤ ((M : ℝ) / (q : ℝ) + 1) * _ := mul_le_mul_of_nonneg_right hdiv_le hnonneg
    _ ≤ _ := hprod

lemma sum_minBound_small {a q h : ℕ} (hcop : Nat.Coprime a q) (hq : 4 * h ≤ q) (hh : 1 ≤ h)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ (h : ℝ) / (q : ℝ) ^ 2) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 (q / (4 * h)), minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
      2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let m₁ := q / (4 * h)
  have hm₁_lt : m₁ < q := Nat.div_lt_self (by omega) (by omega)
  let s : ℕ → ℕ := fun m => (m * a) % q
  have hs_lt : ∀ m, s m < q := fun m => Nat.mod_lt _ hq1
  have hs_pos : ∀ m ∈ Finset.Icc 1 m₁, 1 ≤ s m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    by_contra h0
    have hs0 : s m = 0 := by omega
    have hdvd : q ∣ m * a := Nat.dvd_of_mod_eq_zero hs0
    have hdvd_m : q ∣ m := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle : q ≤ m := Nat.le_of_dvd (by omega) hdvd_m
    omega
  have hs_inj : ∀ m₁' ∈ Finset.Icc 1 m₁, ∀ m₂' ∈ Finset.Icc 1 m₁, s m₁' = s m₂' → m₁' = m₂' := by
    intro m₁' hm₁' m₂' hm₂' heq
    rw [Finset.mem_Icc] at hm₁' hm₂'
    have hdvd : (q : ℤ) ∣ ((m₁' : ℤ) - (m₂' : ℤ)) * (a : ℤ) := by
      rw [Int.dvd_iff_emod_eq_zero]
      have h1 : ((m₁' * a : ℕ) : ℤ) % (q : ℤ) = ((m₂' * a : ℕ) : ℤ) % (q : ℤ) := by
        exact_mod_cast heq
      have hmod : (((m₁' : ℤ) * (a : ℤ)) - ((m₂' : ℤ) * (a : ℤ))) % (q : ℤ) = 0 := by
        rw [Int.sub_emod]; push_cast at h1; rw [h1, sub_self, Int.zero_emod]
      simpa [sub_mul] using hmod
    have hcopZ : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdvd_m : (q : ℤ) ∣ (m₁' : ℤ) - (m₂' : ℤ) :=
      hcopZ.symm.dvd_of_dvd_mul_right hdvd
    rcases hdvd_m with ⟨k, hk⟩
    have hlt1 : -(q : ℤ) < (m₁' : ℤ) - (m₂' : ℤ) := by omega
    have hlt2 : (m₁' : ℤ) - (m₂' : ℤ) < (q : ℤ) := by omega
    rcases lt_trichotomy k 0 with hk1 | rfl | hk2
    · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
      omega
    · omega
    · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
      omega
  let d : ℕ → ℕ := fun v => min v (q - v)
  have hd_ge : ∀ m ∈ Finset.Icc 1 m₁,
      (d (s m) : ℝ) / (2 * (q : ℝ)) ≤ distInt ((m : ℝ) * α) := by
    intro m hm
    have hm_mem := hm
    rw [Finset.mem_Icc] at hm
    let z : ℤ := round ((m : ℝ) * α)
    have hm_le : (m : ℝ) * (h : ℝ) ≤ (q : ℝ) / 4 := by
      have hm4 : 4 * h * m ≤ q := by
        calc 4 * h * m ≤ 4 * h * m₁ := Nat.mul_le_mul_left _ hm.2
          _ ≤ q := Nat.mul_div_le q (4 * h)
      have hm4R : (4 : ℝ) * (h : ℝ) * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm4
      linarith
    have hrat : |(m : ℝ) * (α - (a : ℝ) / (q : ℝ))| ≤ 1 / (4 * (q : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (m : ℝ) * |α - (a : ℝ) / (q : ℝ)|
          ≤ (m : ℝ) * ((h : ℝ) / (q : ℝ) ^ 2) := by gcongr
        _ = ((m : ℝ) * (h : ℝ)) / (q : ℝ) ^ 2 := by ring
        _ ≤ ((q : ℝ) / 4) / (q : ℝ) ^ 2 := by gcongr
        _ = 1 / (4 * (q : ℝ)) := by field_simp [hqR.ne']
    have hd_Z : (d (s m) : ℤ) ≤ |(m : ℤ) * (a : ℤ) - (q : ℤ) * z| := by
      let k : ℤ := ((m : ℤ) * (a : ℤ)) / (q : ℤ)
      have hs_cast : (s m : ℤ) = ((m : ℤ) * (a : ℤ)) % (q : ℤ) := by
        dsimp [s]
      have hdiv : (m : ℤ) * (a : ℤ) = (q : ℤ) * k + (s m : ℤ) := by
        rw [hs_cast]; exact (Int.mul_ediv_add_emod _ _).symm
      have hdiff : (m : ℤ) * (a : ℤ) - (q : ℤ) * z = (q : ℤ) * (k - z) + (s m : ℤ) := by
        rw [hdiv]; ring
      have hslt := hs_lt m
      have hq_sub : ((q - s m : ℕ) : ℤ) = (q : ℤ) - (s m : ℤ) := by omega
      rw [hdiff]
      rcases lt_trichotomy (k - z) 0 with hlt | heq | hgt
      · have hkm : k - z ≤ -1 := by omega
        have hneg : (q : ℤ) * (k - z) + (s m : ℤ) ≤ -(q : ℤ) + (s m : ℤ) := by nlinarith
        have hle1 : (d (s m) : ℤ) ≤ (q : ℤ) - (s m : ℤ) := by
          dsimp [d]; rw [← hq_sub]; exact_mod_cast min_le_right (s m) (q - s m)
        have hle2 : (q : ℤ) - (s m : ℤ) ≤ |(q : ℤ) * (k - z) + (s m : ℤ)| := by
          have := neg_le_abs ((q : ℤ) * (k - z) + (s m : ℤ))
          linarith
        exact le_trans hle1 hle2
      · rw [heq, mul_zero, zero_add, abs_of_nonneg (by positivity)]
        dsimp [d]; exact_mod_cast min_le_left (s m) (q - s m)
      · have hkp : 1 ≤ k - z := by omega
        have hpos : (q : ℤ) + (s m : ℤ) ≤ (q : ℤ) * (k - z) + (s m : ℤ) := by nlinarith
        have hle1 : (d (s m) : ℤ) ≤ (q : ℤ) - (s m : ℤ) := by
          dsimp [d]; rw [← hq_sub]; exact_mod_cast min_le_right (s m) (q - s m)
        have hle2 : (q : ℤ) - (s m : ℤ) ≤ |(q : ℤ) * (k - z) + (s m : ℤ)| := by
          have := le_abs_self ((q : ℤ) * (k - z) + (s m : ℤ))
          linarith
        exact le_trans hle1 hle2
    have hd_R : (d (s m) : ℝ) ≤ (q : ℝ) * distInt ((m : ℝ) * α) + 1 / 4 := by
      have hd_R' : (d (s m) : ℝ) ≤ |(m : ℝ) * (a : ℝ) - (q : ℝ) * (z : ℝ)| := by exact_mod_cast hd_Z
      have hsplit : (m : ℝ) * (a : ℝ) - (q : ℝ) * (z : ℝ) =
          -(q : ℝ) * ((m : ℝ) * (α - (a : ℝ) / (q : ℝ))) + (q : ℝ) * ((m : ℝ) * α - (z : ℝ)) := by
        field_simp [hqR.ne']; ring
      have h1_abs : |-(q : ℝ) * ((m : ℝ) * (α - (a : ℝ) / (q : ℝ)))| =
          (q : ℝ) * |(m : ℝ) * (α - (a : ℝ) / (q : ℝ))| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hqR.le]
      have h2_abs : |(q : ℝ) * ((m : ℝ) * α - (z : ℝ))| = (q : ℝ) * distInt ((m : ℝ) * α) := by
        rw [abs_mul, abs_of_nonneg hqR.le]; rfl
      have htri : |(m : ℝ) * (a : ℝ) - (q : ℝ) * (z : ℝ)| ≤
          (q : ℝ) * |(m : ℝ) * (α - (a : ℝ) / (q : ℝ))| + (q : ℝ) * distInt ((m : ℝ) * α) := by
        rw [hsplit]
        calc |-(q : ℝ) * ((m : ℝ) * (α - (a : ℝ) / (q : ℝ))) + (q : ℝ) * ((m : ℝ) * α - (z : ℝ))|
            ≤ |-(q : ℝ) * ((m : ℝ) * (α - (a : ℝ) / (q : ℝ)))| + |(q : ℝ) * ((m : ℝ) * α - (z : ℝ))| :=
              abs_add_le _ _
          _ = (q : ℝ) * |(m : ℝ) * (α - (a : ℝ) / (q : ℝ))| + (q : ℝ) * distInt ((m : ℝ) * α) := by
              rw [h1_abs, h2_abs]
      have hqrat : (q : ℝ) * |(m : ℝ) * (α - (a : ℝ) / (q : ℝ))| ≤ 1 / 4 := by
        calc (q : ℝ) * |(m : ℝ) * (α - (a : ℝ) / (q : ℝ))|
            ≤ (q : ℝ) * (1 / (4 * (q : ℝ))) := by gcongr
          _ = 1 / 4 := by field_simp [hqR.ne']
      linarith
    have hs1 : 1 ≤ s m := hs_pos m hm_mem
    have hslt := hs_lt m
    have hd1 : (1 : ℝ) ≤ (d (s m) : ℝ) := by
      have : 1 ≤ d (s m) := by dsimp [d]; omega
      exact_mod_cast this
    have hqdist : (d (s m) : ℝ) / 2 ≤ (q : ℝ) * distInt ((m : ℝ) * α) := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hterm : ∀ m ∈ Finset.Icc 1 m₁,
      minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤ (q : ℝ) / (d (s m) : ℝ) := by
    intro m hm
    have hge := hd_ge m hm
    have hs1 := hs_pos m hm
    have hslt := hs_lt m
    have hd_pos : 0 < d (s m) := by dsimp [d]; omega
    have hdist_pos : 0 < distInt ((m : ℝ) * α) :=
      lt_of_lt_of_le (by positivity) hge
    calc minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α)
        ≤ 1 / (2 * distInt ((m : ℝ) * α)) := minBound_le_inv_two_mul hdist_pos.ne'
      _ ≤ 1 / (2 * ((d (s m) : ℝ) / (2 * (q : ℝ)))) := by gcongr
      _ = (q : ℝ) / (d (s m) : ℝ) := by field_simp [hqR.ne', show (d (s m) : ℝ) ≠ 0 by positivity]
  let S1 := (Finset.Icc 1 m₁).filter (fun m => s m ≤ q - s m)
  let S2 := (Finset.Icc 1 m₁).filter (fun m => q - s m < s m)
  have hsplit : ∑ m ∈ Finset.Icc 1 m₁, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) =
      (∑ m ∈ S1, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α)) +
      (∑ m ∈ S2, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α)) := by
    have hS2' : S2 = (Finset.Icc 1 m₁).filter (fun m => ¬(s m ≤ q - s m)) := by
      ext m; simp [S2]
    rw [hS2']
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m₁) (fun m => s m ≤ q - s m) _).symm
  have hS1 : ∑ m ∈ S1, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
      (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have h1 : ∑ m ∈ S1, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
        ∑ m ∈ S1, (q : ℝ) / (s m : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [S1, Finset.mem_filter] at hm
      have hds : d (s m) = s m := min_eq_left hm.2
      simpa [hds] using hterm m hm.1
    have h2 : ∑ m ∈ S1, (q : ℝ) / (s m : ℝ) ≤ ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) := by
      have himg : ∑ m ∈ S1, (q : ℝ) / (s m : ℝ) = ∑ j ∈ S1.image s, (q : ℝ) / (j : ℝ) := by
        symm
        refine Finset.sum_image fun x hx y hy heq => ?_
        simp only [S1, Finset.mem_coe, Finset.mem_filter] at hx hy
        exact hs_inj x hx.1 y hy.1 heq
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
      rw [Finset.mem_image] at hj
      rcases hj with ⟨m, hm, rfl⟩
      simp only [S1, Finset.mem_filter] at hm
      rw [Finset.mem_Icc]
      exact ⟨hs_pos m hm.1, (hs_lt m).le⟩
    have h3 : ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) = (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log hq1
  have hS2 : ∑ m ∈ S2, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
      (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have h1 : ∑ m ∈ S2, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
        ∑ m ∈ S2, (q : ℝ) / ((q - s m : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [S2, Finset.mem_filter] at hm
      have hds : d (s m) = q - s m := min_eq_right hm.2.le
      simpa [hds] using hterm m hm.1
    have h2 : ∑ m ∈ S2, (q : ℝ) / ((q - s m : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) := by
      have himg : ∑ m ∈ S2, (q : ℝ) / ((q - s m : ℕ) : ℝ) =
          ∑ j ∈ S2.image (fun m => q - s m), (q : ℝ) / (j : ℝ) := by
        symm
        refine Finset.sum_image fun x hx y hy heq => ?_
        simp only [S2, Finset.mem_coe, Finset.mem_filter] at hx hy
        have hxlt := hs_lt x
        have hylt := hs_lt y
        exact hs_inj x hx.1 y hy.1 (by omega)
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
      rw [Finset.mem_image] at hj
      rcases hj with ⟨m, hm, rfl⟩
      simp only [S2, Finset.mem_filter] at hm
      rw [Finset.mem_Icc]
      have hlt := hs_lt m
      omega
    have h3 : ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (j : ℝ) = (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log hq1
  linarith

lemma sum_minBound_div {a q h : ℕ} (hcop : Nat.Coprime a q) (hq : 4 * h ≤ q) (hh : 1 ≤ h)
    {α : ℝ} (hα : |α - (a : ℝ) / (q : ℝ)| ≤ (h : ℝ) / (q : ℝ) ^ 2) (N M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
      2 * (q : ℝ) * (1 + Real.log (q : ℝ)) +
      2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) *
        ((M : ℝ) * (4 * (h : ℝ) * (N : ℝ) / (q : ℝ)) / (q : ℝ) +
          4 * (h : ℝ) * (N : ℝ) / (q : ℝ) + (M : ℝ) + (q : ℝ)) := by
  have hq1 : 1 ≤ q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let m₁ := q / (4 * h)
  let L : ℝ := 4 * (h : ℝ) * (N : ℝ) / (q : ℝ)
  have hL : 0 ≤ L := by positivity
  let S_low := (Finset.Icc 1 M).filter (fun m => m ≤ m₁)
  let S_hi := (Finset.Icc 1 M).filter (fun m => m₁ < m)
  have hsplit : ∑ m ∈ Finset.Icc 1 M, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) =
      (∑ m ∈ S_low, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α)) +
      (∑ m ∈ S_hi, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α)) := by
    have hS_hi' : S_hi = (Finset.Icc 1 M).filter (fun m => ¬(m ≤ m₁)) := by
      ext m; simp [S_hi]
    rw [hS_hi']
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun m => m ≤ m₁) _).symm
  have hlow : ∑ m ∈ S_low, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
      2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hsub : S_low ⊆ Finset.Icc 1 m₁ := by
      intro m hm; simp only [S_low, Finset.mem_filter, Finset.mem_Icc] at hm ⊢; exact ⟨hm.1.1, hm.2⟩
    have hle : ∑ m ∈ S_low, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
        ∑ m ∈ Finset.Icc 1 m₁, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
        minBound_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg m))
    exact hle.trans (sum_minBound_small hcop hq hh hα N)
  have hhi : ∑ m ∈ S_hi, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
      2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) *
        ((M : ℝ) * L / (q : ℝ) + L + (M : ℝ) + (q : ℝ)) := by
    have hterm : ∀ m ∈ S_hi, minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
        minBound L ((m : ℝ) * α) := by
      intro m hm
      simp only [S_hi, Finset.mem_filter, Finset.mem_Icc] at hm
      refine minBound_mono ?_
      have hm_gt : m₁ + 1 ≤ m := hm.2
      have hq_lt : q < (m₁ + 1) * (4 * h) := by
        have hlt := Nat.lt_div_mul_add (by omega : 0 < 4 * h) (a := q)
        dsimp [m₁]
        linarith
      have hq_lt_m : (q : ℝ) < 4 * (h : ℝ) * (m : ℝ) := by
        have : q < m * (4 * h) := lt_of_lt_of_le hq_lt (Nat.mul_le_mul_right _ hm_gt)
        exact_mod_cast (by linarith : q < 4 * h * m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1.1
      rw [div_le_div_iff₀ hm_pos hqR]
      calc (N : ℝ) * (q : ℝ) ≤ (N : ℝ) * (4 * (h : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hq_lt_m.le (Nat.cast_nonneg N)
        _ = 4 * (h : ℝ) * (N : ℝ) * (m : ℝ) := by ring
    have h1 := Finset.sum_le_sum hterm
    have hsub : S_hi ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
    have h2 : ∑ m ∈ S_hi, minBound L ((m : ℝ) * α) ≤
        ∑ m ∈ Finset.Icc 1 M, minBound L ((m : ℝ) * α) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => minBound_nonneg hL
    exact (h1.trans h2).trans (sum_minBound_Icc hcop hq1 hh hα hL M)
  linarith

/-! ## Section 4: Vaughan's identity and Type I exponential sum bounds -/

/-- Truncation of `Λ` to `n ≤ U`. -/
noncomputable def lamLe (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩

/-- Truncation of `Λ` to `U < n`. -/
noncomputable def lamGt (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then Λ n else 0, by simp⟩

/-- Truncation of `μ` to `n ≤ V`. -/
noncomputable def muLe (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ V then (μ n : ℝ) else 0, by simp⟩

/-- Truncation of `μ` to `V < n`. -/
noncomputable def muGt (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if V < n then (μ n : ℝ) else 0, by simp⟩

lemma lamLe_add_lamGt (U : ℕ) : lamLe U + lamGt U = Λ := by
  ext n
  rw [ArithmeticFunction.add_apply]
  dsimp [lamLe, lamGt]
  split_ifs with h1 h2
  · omega
  · ring
  · ring
  · omega

lemma muLe_add_muGt (V : ℕ) : muLe V + muGt V = (μ : ArithmeticFunction ℝ) := by
  ext n
  rw [ArithmeticFunction.add_apply, ArithmeticFunction.intCoe_apply]
  dsimp [muLe, muGt]
  split_ifs with h1 h2
  · omega
  · ring
  · ring
  · omega

/-- Vaughan's identity in `ArithmeticFunction ℝ`. -/
lemma vaughan_identity (U V : ℕ) :
    lamGt U = muLe V * ArithmeticFunction.log -
      (muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ) +
      muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U) := by
  have hlog : ArithmeticFunction.log = (lamLe U + lamGt U) * (ζ : ArithmeticFunction ℝ) := by
    rw [lamLe_add_lamGt, ArithmeticFunction.vonMangoldt_mul_zeta]
  have hmu : (muLe V + muGt V) * (ζ : ArithmeticFunction ℝ) = (1 : ArithmeticFunction ℝ) := by
    rw [muLe_add_muGt]
    exact ArithmeticFunction.coe_moebius_mul_coe_zeta
  symm
  calc muLe V * ArithmeticFunction.log - (muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ) +
        muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U)
      = muLe V * ((lamLe U + lamGt U) * (ζ : ArithmeticFunction ℝ)) -
          (muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ) +
          muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U) := by rw [← hlog]
    _ = ((muLe V + muGt V) * (ζ : ArithmeticFunction ℝ)) * lamGt U := by ring
    _ = (1 : ArithmeticFunction ℝ) * lamGt U := by rw [hmu]
    _ = lamGt U := one_mul _

/-- Rearranging a Dirichlet convolution sum over `Finset.Icc 1 N`. -/
lemma sum_Icc_conv_mul (f g : ArithmeticFunction ℝ) (F : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((f * g) n : ℂ) * F n =
      ∑ d ∈ Finset.Icc 1 N, (f d : ℂ) * ∑ k ∈ Finset.Icc 1 (N / d), (g k : ℂ) * F (d * k) := by
  have hL : ∑ n ∈ Finset.Icc 1 N, ((f * g) n : ℂ) * F n =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun n => Nat.divisorsAntidiagonal n),
        (f p.2.1 : ℂ) * (g p.2.2 : ℂ) * F (p.2.1 * p.2.2) := by
    symm
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    symm
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [Complex.ofReal_mul, hprod]
  have hR : ∑ d ∈ Finset.Icc 1 N, (f d : ℂ) * ∑ k ∈ Finset.Icc 1 (N / d), (g k : ℂ) * F (d * k) =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)),
        (f p.1 : ℂ) * (g p.2 : ℂ) * F (p.1 * p.2) := by
    symm
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p => ⟨p.2.1, p.2.2⟩) (fun q => ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨n, ⟨d, k⟩⟩
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp
    rcases hp with ⟨⟨hn1, hnN⟩, hdk, hn0⟩
    dsimp only at hn1 hnN hdk hn0 ⊢
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun hd0 => by simp [hd0] at hdk; omega)
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => by simp [hk0] at hdk; omega)
    have hd_le : d ≤ N := by
      calc d = d * 1 := (mul_one d).symm
        _ ≤ d * k := Nat.mul_le_mul_left d hk_pos
        _ = n := hdk
        _ ≤ N := hnN
    have hk_le : k ≤ N / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hdk]; exact hnN)
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hd_pos, hd_le⟩, ⟨hk_pos, hk_le⟩⟩
  · intro q hq
    rcases q with ⟨d, k⟩
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, hdN⟩, ⟨hk1, hkN⟩⟩
    dsimp only at hd1 hdN hk1 hkN ⊢
    have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd1 hk1
    have hdk_le : d * k ≤ N := by
      calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hkN
        _ ≤ N := Nat.mul_div_le N d
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hdk_pos, hdk_le⟩, rfl, Nat.ne_of_gt hdk_pos⟩
  · intro p hp
    rcases p with ⟨n, ⟨d, k⟩⟩
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    dsimp only at hp ⊢
    ext <;> simp [hp.2.1]
  · intro q _
    rcases q with ⟨d, k⟩
    rfl
  · intro p _
    rfl

/-- Discrete summation by parts for `∑_{k=1}^K (log k) e(k β)`. -/
lemma norm_sum_Icc_log_mul_e_le (K : ℕ) (β : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 K, (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * β)‖ ≤
      2 * Real.log ((max K 1 : ℕ) : ℝ) * minBound (K : ℝ) β := by
  let P : ℕ → ℂ := fun m => ∑ k ∈ Finset.Icc 1 m, e ((k : ℝ) * β)
  have hSBP : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 1 M, (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * β) =
        (Real.log (M : ℝ) : ℂ) * P M -
          ∑ m ∈ Finset.Ico 1 M,
            ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * P m := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp [P]
    | succ M hM ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
      rw [Finset.sum_Ico_succ_top hM]
      have hPM : P (M + 1) = P M + e (((M + 1 : ℕ) : ℝ) * β) := by
        dsimp [P]
        exact Finset.sum_Icc_succ_top (f := fun k => e ((k : ℝ) * β)) (by omega : 1 ≤ M + 1)
      rw [hPM]
      push_cast
      ring
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  rw [max_eq_left hK]
  rw [hSBP K hK]
  have htele_gen : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.Ico 1 M, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
        Real.log (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_Ico_succ_top hM, ih]
      ring
  have htele : ∑ m ∈ Finset.Ico 1 K, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
      Real.log (K : ℝ) := htele_gen K hK
  have hPm : ∀ m ∈ Finset.Ico 1 K, ‖P m‖ ≤ minBound (K : ℝ) β := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    exact norm_sum_Icc_e_le m (by exact_mod_cast hm.2.le) β
  have hPK : ‖P K‖ ≤ minBound (K : ℝ) β := norm_sum_Icc_e_le K le_rfl β
  have hlogK0 : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  have hdiff0 : ∀ m ∈ Finset.Ico 1 K, 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
    have hm2 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    exact sub_nonneg.mpr (Real.log_le_log hm1 hm2)
  have hsum_norm : ‖∑ m ∈ Finset.Ico 1 K,
      ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * P m‖ ≤
      Real.log (K : ℝ) * minBound (K : ℝ) β := by
    calc ‖∑ m ∈ Finset.Ico 1 K,
          ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * P m‖
        ≤ ∑ m ∈ Finset.Ico 1 K,
            ‖((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * P m‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico 1 K,
            (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) * minBound (K : ℝ) β := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff0 m hm)]
          exact mul_le_mul_of_nonneg_left (hPm m hm) (hdiff0 m hm)
      _ = (∑ m ∈ Finset.Ico 1 K, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) *
            minBound (K : ℝ) β := (Finset.sum_mul _ _ _).symm
      _ = Real.log (K : ℝ) * minBound (K : ℝ) β := by rw [htele]
  calc ‖(Real.log (K : ℝ) : ℂ) * P K -
        ∑ m ∈ Finset.Ico 1 K,
          ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * P m‖
      ≤ ‖(Real.log (K : ℝ) : ℂ) * P K‖ +
        ‖∑ m ∈ Finset.Ico 1 K,
          ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * P m‖ := norm_sub_le _ _
    _ ≤ Real.log (K : ℝ) * minBound (K : ℝ) β + Real.log (K : ℝ) * minBound (K : ℝ) β := by
        gcongr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogK0]
        exact mul_le_mul_of_nonneg_left hPK hlogK0
    _ = 2 * Real.log (K : ℝ) * minBound (K : ℝ) β := by ring

lemma abs_muLe_mul_lamLe_le (U V m : ℕ) :
    |(muLe V * lamLe U) m| ≤ Real.log (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => muLe V x * lamLe U y)]
  calc |∑ d ∈ m.divisors, muLe V (m / d) * lamLe U d|
      ≤ ∑ d ∈ m.divisors, |muLe V (m / d) * lamLe U d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ m.divisors, Λ d := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul]
        have hmu : |muLe V (m / d)| ≤ 1 := by
          dsimp [muLe]
          split_ifs
          · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m / d)
          · simp
        have hlam : |lamLe U d| ≤ Λ d := by
          dsimp [lamLe]
          split_ifs
          · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          · simp [ArithmeticFunction.vonMangoldt_nonneg]
        calc |muLe V (m / d)| * |lamLe U d| ≤ 1 * Λ d :=
              mul_le_mul hmu hlam (abs_nonneg _) zero_le_one
          _ = Λ d := one_mul _
    _ = Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_sum

lemma muLe_mul_lamLe_eq_zero_of_lt {U V m : ℕ} (hm : U * V < m) :
    (muLe V * lamLe U) m = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  have hcases : V < p.1 ∨ U < p.2 := by
    by_contra h
    push Not at h
    have hle : p.1 * p.2 ≤ V * U := Nat.mul_le_mul h.1 h.2
    rw [hp.1, mul_comm V U] at hle
    omega
  rcases hcases with h1 | h2
  · simp [muLe, not_le.mpr h1]
  · simp [lamLe, not_le.mpr h2]

lemma zeta_mul_lamGt_nonneg (U k : ℕ) :
    0 ≤ ((ζ : ArithmeticFunction ℝ) * lamGt U) k := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ ?_
  · simp [ArithmeticFunction.zeta_apply]; split_ifs <;> norm_num
  · dsimp [lamGt]; split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; rfl]

lemma zeta_mul_lamGt_le_log (U k : ℕ) :
    ((ζ : ArithmeticFunction ℝ) * lamGt U) k ≤ Real.log (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (ζ : ArithmeticFunction ℝ) x * lamGt U y)]
  calc ∑ d ∈ k.divisors, (ζ : ArithmeticFunction ℝ) (k / d) * lamGt U d
      ≤ ∑ d ∈ k.divisors, Λ d := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hkd_pos : k / d ≠ 0 := by
          have hd_dvd := Nat.dvd_of_mem_divisors hd
          have := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) (Nat.pos_of_mem_divisors hd)
          omega
        simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hkd_pos,
          Nat.cast_one, one_mul, lamGt, coe_mk]
        split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_sum

lemma zeta_mul_lamGt_eq_zero_of_le {U k : ℕ} (hk : k ≤ U) :
    ((ζ : ArithmeticFunction ℝ) * lamGt U) k = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  have hp2 : p.2 ≤ k := by
    have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hp; exact hp.2 hp.1.symm
    calc p.2 = 1 * p.2 := (one_mul _).symm
      _ ≤ p.1 * p.2 := Nat.mul_le_mul_right _ hp1
      _ = k := hp.1
  simp [lamGt, show ¬(U < p.2) by omega]

lemma typeI_S0_bound (N V : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α)‖ ≤
      2 * Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 (min V N), minBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
  rw [sum_Icc_conv_mul]
  have htrunc : ∑ d ∈ Finset.Icc 1 N, (muLe V d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), (ArithmeticFunction.log k : ℂ) * e (((d * k : ℕ) : ℝ) * α) =
      ∑ d ∈ Finset.Icc 1 (min V N), (muLe V d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α)) := by
    have hsub : Finset.Icc 1 (min V N) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (min_le_right _ _)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ArithmeticFunction.log_apply]
      congr 1; congr 1; push_cast; ring
    · intro d hd hd_not
      rw [Finset.mem_Icc] at hd hd_not
      have hVd : V < d := by omega
      simp [muLe, not_le.mpr hVd]
  rw [htrunc]
  calc ‖∑ d ∈ Finset.Icc 1 (min V N), (muLe V d : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α))‖
      ≤ ∑ d ∈ Finset.Icc 1 (min V N), ‖(muLe V d : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 (min V N),
          2 * Real.log (N : ℝ) * minBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hmu : |muLe V d| ≤ 1 := by
          dsimp [muLe]; split_ifs
          · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          · simp
        have hsbp := norm_sum_Icc_log_mul_e_le (N / d) ((d : ℝ) * α)
        have hlog_le : Real.log ((max (N / d) 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
          refine Real.log_le_log (by positivity) ?_
          have hNd : N / d ≤ N := Nat.div_le_self N d
          exact_mod_cast max_le hNd hN
        have hmb_le : minBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) ≤
            minBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
          refine minBound_mono ?_
          rw [le_div_iff₀ (by exact_mod_cast hd.1)]
          exact_mod_cast Nat.div_mul_le_self N d
        have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
        have hmbNd : 0 ≤ minBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α) :=
          minBound_nonneg (Nat.cast_nonneg _)
        have hmb0 : 0 ≤ minBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) :=
          minBound_nonneg (by positivity)
        calc |muLe V d| * ‖∑ k ∈ Finset.Icc 1 (N / d), (Real.log (k : ℝ) : ℂ) * e ((k : ℝ) * ((d : ℝ) * α))‖
            ≤ 1 * (2 * Real.log ((max (N / d) 1 : ℕ) : ℝ) * minBound ((N / d : ℕ) : ℝ) ((d : ℝ) * α)) :=
              mul_le_mul hmu hsbp (norm_nonneg _) zero_le_one
          _ ≤ 2 * Real.log (N : ℝ) * minBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
              rw [one_mul]; gcongr
    _ = 2 * Real.log (N : ℝ) * ∑ d ∈ Finset.Icc 1 (min V N), minBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
        rw [Finset.mul_sum]

lemma typeI_S1_bound (N U V : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N,
        (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)‖ ≤
      Real.log (N : ℝ) *
        ∑ m ∈ Finset.Icc 1 (min (U * V) N), minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) := by
  rw [sum_Icc_conv_mul]
  have htrunc : ∑ d ∈ Finset.Icc 1 N, ((muLe V * lamLe U) d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / d), ((ζ : ArithmeticFunction ℝ) k : ℂ) * e (((d * k : ℕ) : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 (min (U * V) N), ((muLe V * lamLe U) m : ℂ) *
        ∑ k ∈ Finset.Icc 1 (N / m), e ((k : ℝ) * ((m : ℝ) * α)) := by
    have hsub : Finset.Icc 1 (min (U * V) N) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (min_le_right _ _)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hk0,
        Nat.cast_one, Complex.ofReal_one, one_mul]
      congr 1; push_cast; ring
    · intro d hd hd_not
      rw [Finset.mem_Icc] at hd hd_not
      have hUVd : U * V < d := by omega
      simp [muLe_mul_lamLe_eq_zero_of_lt hUVd]
  rw [htrunc]
  calc ‖∑ m ∈ Finset.Icc 1 (min (U * V) N), ((muLe V * lamLe U) m : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / m), e ((k : ℝ) * ((m : ℝ) * α))‖
      ≤ ∑ m ∈ Finset.Icc 1 (min (U * V) N), ‖((muLe V * lamLe U) m : ℂ) *
          ∑ k ∈ Finset.Icc 1 (N / m), e ((k : ℝ) * ((m : ℝ) * α))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 (min (U * V) N),
          Real.log (N : ℝ) * minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hm_le_N : m ≤ N := le_trans hm.2 (min_le_right _ _)
        have hcoeff : |(muLe V * lamLe U) m| ≤ Real.log (N : ℝ) :=
          (abs_muLe_mul_lamLe_le U V m).trans
            (Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm_le_N))
        have hsum_e : ‖∑ k ∈ Finset.Icc 1 (N / m), e ((k : ℝ) * ((m : ℝ) * α))‖ ≤
            minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) := by
          refine norm_sum_Icc_e_le (N / m) ?_ ((m : ℝ) * α)
          rw [le_div_iff₀ (by exact_mod_cast hm.1)]
          exact_mod_cast Nat.div_mul_le_self N m
        exact mul_le_mul hcoeff hsum_e (norm_nonneg _)
          (Real.log_nonneg (by exact_mod_cast hN))
    _ = Real.log (N : ℝ) *
          ∑ m ∈ Finset.Icc 1 (min (U * V) N), minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) := by
        rw [Finset.mul_sum]

/-! ## Section 5: Type II bilinear bound and proof of `expSum_vonMangoldt_bound` -/

lemma typeII_dyadic_bound {N U D D' : ℕ} (hN : 1 ≤ N) (hU : 1 ≤ U) (hD : 1 ≤ D)
    (hDD' : D ≤ D') (hD'2 : D' ≤ 2 * D) (α : ℝ) :
    ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) *
        ∑ k ∈ Finset.Ioc U (N / d), (((ζ : ArithmeticFunction ℝ) * lamGt U) k : ℂ) *
          e (((d * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
      (D : ℝ) * (Real.log (N : ℝ)) ^ 2 *
        (((N / D : ℕ) : ℝ) * (D : ℝ) +
          2 * ((N / D : ℕ) : ℝ) * ∑ m ∈ Finset.Icc 1 (N / D), minBound (D : ℝ) ((m : ℝ) * α)) := by
  let b : ℕ → ℝ := fun k => ((ζ : ArithmeticFunction ℝ) * lamGt U) k
  let g : ℕ → ℂ := fun d =>
    ∑ k ∈ Finset.Ioc U (N / d), (b k : ℂ) * e (((d * k : ℕ) : ℝ) * α)
  let K : ℕ := N / D
  have hcs1 : ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) * g d‖ ≤ ∑ d ∈ Finset.Ioc D D', (1 : ℝ) * ‖g d‖ := by
    calc ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) * g d‖
        ≤ ∑ d ∈ Finset.Ioc D D', ‖(μ d : ℂ) * g d‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Ioc D D', (1 : ℝ) * ‖g d‖ := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [norm_mul]
          have hmu : ‖(μ d : ℂ)‖ ≤ 1 := by
            rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          exact mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
  have hcs2 : ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) * g d‖ ^ 2 ≤
      (D : ℝ) * ∑ d ∈ Finset.Ioc D D', ‖g d‖ ^ 2 := by
    have hsq1 : ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) * g d‖ ^ 2 ≤
        (∑ d ∈ Finset.Ioc D D', (1 : ℝ) * ‖g d‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs1 2
    have hsq2 : (∑ d ∈ Finset.Ioc D D', (1 : ℝ) * ‖g d‖) ^ 2 ≤
        (∑ _d ∈ Finset.Ioc D D', (1 : ℝ) ^ 2) * (∑ d ∈ Finset.Ioc D D', ‖g d‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hcard : (∑ _d ∈ Finset.Ioc D D', (1 : ℝ) ^ 2) ≤ (D : ℝ) := by
      simp only [one_pow, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : D' - D ≤ D)
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.Ioc D D', ‖g d‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hsq1.trans (hsq2.trans (mul_le_mul_of_nonneg_right hcard hsum_nn))
  have hgd_eq : ∀ d ∈ Finset.Ioc D D',
      g d = ∑ k ∈ Finset.Ioc U K, if d ≤ N / k then (b k : ℂ) * e (((d * k : ℕ) : ℝ) * α) else 0 := by
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hNd_le : N / d ≤ K := Nat.div_le_div_left hd.1.le (by omega)
    have hsub : Finset.Ioc U (N / d) ⊆ Finset.Ioc U K := Finset.Ioc_subset_Ioc_right hNd_le
    dsimp [g]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ioc] at hk
      have hk_pos : 1 ≤ k := by omega
      have hd_le : d ≤ N / k := (Nat.le_div_iff_mul_le hk_pos).mpr
        (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hk.2)
      rw [if_pos hd_le]
    · intro k hk hk_not
      rw [Finset.mem_Ioc] at hk hk_not
      have hk_pos : 1 ≤ k := by omega
      have hnot : ¬(d ≤ N / k) := by
        intro hd_le
        have : k ≤ N / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
          (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk_pos).mp hd_le)
        exact hk_not ⟨hk.1, this⟩
      rw [if_neg hnot]
  have hC_expand : ((∑ d ∈ Finset.Ioc D D', ‖g d‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K, (b k₁ * b k₂ : ℂ) *
        ∑ d ∈ Finset.Ioc D (min D' (min (N / k₁) (N / k₂))),
          e ((d : ℝ) * ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α)) := by
    have hterm : ∀ d ∈ Finset.Ioc D D', ((‖g d‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K,
          if d ≤ min (N / k₁) (N / k₂) then
            (b k₁ * b k₂ : ℂ) * e ((d : ℝ) * ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α))
          else 0 := by
      intro d hd
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hgd_eq d hd]
      rw [map_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases h1 : d ≤ N / k₁ <;> by_cases h2 : d ≤ N / k₂
      · have hmin : d ≤ min (N / k₁) (N / k₂) := le_min h1 h2
        rw [if_pos h1, if_pos h2, if_pos hmin]
        have hstar : (starRingEnd ℂ) ((b k₂ : ℂ) * e (((d * k₂ : ℕ) : ℝ) * α)) =
            (b k₂ : ℂ) * e (-(((d * k₂ : ℕ) : ℝ) * α)) := by
          rw [map_mul, Complex.conj_ofReal]
          congr 1
          exact star_e _
        rw [hstar]
        have he : e (((d * k₁ : ℕ) : ℝ) * α) * e (-(((d * k₂ : ℕ) : ℝ) * α)) =
            e ((d : ℝ) * ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α)) := by
          rw [← e_add]
          congr 1; push_cast; ring
        calc ((b k₁ : ℂ) * e (((d * k₁ : ℕ) : ℝ) * α)) *
              ((b k₂ : ℂ) * e (-(((d * k₂ : ℕ) : ℝ) * α)))
            = (b k₁ * b k₂ : ℂ) * (e (((d * k₁ : ℕ) : ℝ) * α) * e (-(((d * k₂ : ℕ) : ℝ) * α))) := by
              push_cast; ring
          _ = (b k₁ * b k₂ : ℂ) * e ((d : ℝ) * ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α)) := by rw [he]
      · have hmin : ¬(d ≤ min (N / k₁) (N / k₂)) := by omega
        simp [h1, h2, hmin]
      · have hmin : ¬(d ≤ min (N / k₁) (N / k₂)) := by omega
        simp [h1, h2, hmin]
      · have hmin : ¬(d ≤ min (N / k₁) (N / k₂)) := by omega
        simp [h1, h2, hmin]
    rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt : (Finset.Ioc D D').filter (fun d => d ≤ min (N / k₁) (N / k₂)) =
        Finset.Ioc D (min D' (min (N / k₁) (N / k₂))) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hfilt]
  have hsum_sq_le : ∑ d ∈ Finset.Ioc D D', ‖g d‖ ^ 2 ≤
      (Real.log (N : ℝ)) ^ 2 *
        ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K,
          minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α) := by
    have hnorm_lhs : ∑ d ∈ Finset.Ioc D D', ‖g d‖ ^ 2 =
        ‖((∑ d ∈ Finset.Ioc D D', ‖g d‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hnorm_lhs, hC_expand]
    calc ‖∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K, (b k₁ * b k₂ : ℂ) *
            ∑ d ∈ Finset.Ioc D (min D' (min (N / k₁) (N / k₂))),
              e ((d : ℝ) * ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α))‖
        ≤ ∑ k₁ ∈ Finset.Ioc U K, ‖∑ k₂ ∈ Finset.Ioc U K, (b k₁ * b k₂ : ℂ) *
            ∑ d ∈ Finset.Ioc D (min D' (min (N / k₁) (N / k₂))),
              e ((d : ℝ) * ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α))‖ := norm_sum_le _ _
      _ ≤ ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K, ‖(b k₁ * b k₂ : ℂ) *
            ∑ d ∈ Finset.Ioc D (min D' (min (N / k₁) (N / k₂))),
              e ((d : ℝ) * ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α))‖ := by
          refine Finset.sum_le_sum fun k₁ _ => norm_sum_le _ _
      _ ≤ ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K,
            (Real.log (N : ℝ)) ^ 2 * minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α) := by
          refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_
          rw [Finset.mem_Ioc] at hk₁ hk₂
          have hk1N : k₁ ≤ N := le_trans hk₁.2 (Nat.div_le_self N D)
          have hk2N : k₂ ≤ N := le_trans hk₂.2 (Nat.div_le_self N D)
          have hb1 : 0 ≤ b k₁ ∧ b k₁ ≤ Real.log (N : ℝ) :=
            ⟨zeta_mul_lamGt_nonneg U k₁, (zeta_mul_lamGt_le_log U k₁).trans
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < k₁)) (by exact_mod_cast hk1N))⟩
          have hb2 : 0 ≤ b k₂ ∧ b k₂ ≤ Real.log (N : ℝ) :=
            ⟨zeta_mul_lamGt_nonneg U k₂, (zeta_mul_lamGt_le_log U k₂).trans
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < k₂)) (by exact_mod_cast hk2N))⟩
          have hbb : ‖(b k₁ * b k₂ : ℂ)‖ ≤ (Real.log (N : ℝ)) ^ 2 := by
            rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hb1.1 hb2.1), sq]
            exact mul_le_mul hb1.2 hb2.2 hb2.1 (Real.log_nonneg (by exact_mod_cast hN))
          have hde : ‖∑ d ∈ Finset.Ioc D (min D' (min (N / k₁) (N / k₂))),
              e ((d : ℝ) * ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α))‖ ≤
              minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α) := by
            refine norm_sum_Ioc_e_le D (min D' (min (N / k₁) (N / k₂))) ?_ _
            exact_mod_cast (by omega : min D' (min (N / k₁) (N / k₂)) - D ≤ D)
          rw [norm_mul]
          exact mul_le_mul hbb hde (norm_nonneg _) (sq_nonneg _)
      _ = (Real.log (N : ℝ)) ^ 2 *
            ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K,
              minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => (Finset.mul_sum _ _ _).symm
  have hkk_bound : ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K,
        minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α) ≤
      (K : ℝ) * (D : ℝ) + 2 * (K : ℝ) * ∑ m ∈ Finset.Icc 1 K, minBound (D : ℝ) ((m : ℝ) * α) := by
    have hIoc_sub : Finset.Ioc U K ⊆ Finset.Icc 1 K := by
      intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; exact ⟨by omega, hk.2⟩
    have hext : ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K,
          minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α) ≤
        ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
          minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) := by
      have hprod_eq : ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
            minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) =
          ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
            minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α) :=
        Finset.sum_product (Finset.Icc 1 K) (Finset.Icc 1 K)
          (fun p => minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α))
      rw [hprod_eq]
      calc ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K,
            minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α)
          ≤ ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Icc 1 K,
              minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α) :=
            Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hIoc_sub
              (fun _ _ _ => minBound_nonneg (Nat.cast_nonneg D))
        _ ≤ ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
              minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hIoc_sub
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => minBound_nonneg (Nat.cast_nonneg D))
    let P := Finset.Icc 1 K ×ˢ Finset.Icc 1 K
    let P0 := P.filter (fun p => p.1 = p.2)
    let Ppos := P.filter (fun p => p.2 < p.1)
    let Pneg := P.filter (fun p => p.1 < p.2)
    have hpart : P = P0 ∪ (Ppos ∪ Pneg) := by
      ext p; simp only [P0, Ppos, Pneg, Finset.mem_union, Finset.mem_filter]
      by_cases hp : p ∈ P
      · simp only [hp, true_and]
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · simp [hlt]
        · simp [heq]
        · simp [hgt]
      · simp [hp]
    have hd1 : Disjoint P0 (Ppos ∪ Pneg) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [P0, Ppos, Pneg, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint Ppos Pneg := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Ppos, Pneg, Finset.mem_filter] at h1 h2; omega
    have hP0 : ∑ p ∈ P0, minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) ≤ (K : ℝ) * (D : ℝ) := by
      have hcard : P0.card ≤ K := by
        have hsub : P0.image Prod.fst ⊆ Finset.Icc 1 K := by
          intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨p, hp, rfl⟩
          simp only [P0, P, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        have hinj : Set.InjOn Prod.fst (P0 : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          simp only [P0, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          ext <;> [exact heq; exact hp₁.2.symm.trans (heq.trans hp₂.2)]
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (by simp)
      calc ∑ p ∈ P0, minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α)
          ≤ ∑ _p ∈ P0, (D : ℝ) := Finset.sum_le_sum fun _ _ => minBound_le_left
        _ = (P0.card : ℝ) * (D : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (D : ℝ) := by gcongr
    have hPpos : ∑ p ∈ Ppos, minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) ≤
        (K : ℝ) * ∑ m ∈ Finset.Icc 1 K, minBound (D : ℝ) ((m : ℝ) * α) := by
      have hfib : ∑ p ∈ Ppos, minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) =
          ∑ m ∈ Finset.Icc 1 K, ∑ p ∈ Ppos.filter (fun p => p.1 - p.2 = m),
            minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to ?_ _
        intro p hp
        simp only [Ppos, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [Finset.mem_Icc]; omega
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have hcard : (Ppos.filter (fun p => p.1 - p.2 = m)).card ≤ K := by
        have hsub : (Ppos.filter (fun p => p.1 - p.2 = m)).image Prod.snd ⊆ Finset.Icc 1 K := by
          intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨p, hp, rfl⟩
          simp only [Ppos, P, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1.2
        have hinj : Set.InjOn Prod.snd ((Ppos.filter (fun p => p.1 - p.2 = m) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          simp only [Ppos, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          ext <;> [omega; exact heq]
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (by simp)
      have hconst : ∑ p ∈ Ppos.filter (fun p => p.1 - p.2 = m),
            minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) =
          ((Ppos.filter (fun p => p.1 - p.2 = m)).card : ℝ) * minBound (D : ℝ) ((m : ℝ) * α) := by
        calc ∑ p ∈ Ppos.filter (fun p => p.1 - p.2 = m),
              minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α)
            = ∑ _p ∈ Ppos.filter (fun p => p.1 - p.2 = m), minBound (D : ℝ) ((m : ℝ) * α) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              simp only [Ppos, Finset.mem_filter] at hp
              congr 2
              exact_mod_cast (by omega : (p.1 : ℤ) - (p.2 : ℤ) = (m : ℤ))
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (minBound_nonneg (Nat.cast_nonneg D))
    have hPneg : ∑ p ∈ Pneg, minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) ≤
        (K : ℝ) * ∑ m ∈ Finset.Icc 1 K, minBound (D : ℝ) ((m : ℝ) * α) := by
      have hfib : ∑ p ∈ Pneg, minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) =
          ∑ m ∈ Finset.Icc 1 K, ∑ p ∈ Pneg.filter (fun p => p.2 - p.1 = m),
            minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to ?_ _
        intro p hp
        simp only [Pneg, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [Finset.mem_Icc]; omega
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have hcard : (Pneg.filter (fun p => p.2 - p.1 = m)).card ≤ K := by
        have hsub : (Pneg.filter (fun p => p.2 - p.1 = m)).image Prod.fst ⊆ Finset.Icc 1 K := by
          intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨p, hp, rfl⟩
          simp only [Pneg, P, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1.1
        have hinj : Set.InjOn Prod.fst ((Pneg.filter (fun p => p.2 - p.1 = m) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          simp only [Pneg, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          ext <;> [exact heq; omega]
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub).trans (by simp)
      have hconst : ∑ p ∈ Pneg.filter (fun p => p.2 - p.1 = m),
            minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) =
          ((Pneg.filter (fun p => p.2 - p.1 = m)).card : ℝ) * minBound (D : ℝ) ((m : ℝ) * α) := by
        calc ∑ p ∈ Pneg.filter (fun p => p.2 - p.1 = m),
              minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α)
            = ∑ _p ∈ Pneg.filter (fun p => p.2 - p.1 = m), minBound (D : ℝ) ((m : ℝ) * α) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              simp only [Pneg, Finset.mem_filter] at hp
              have hsub : (p.1 : ℤ) - (p.2 : ℤ) = -(m : ℤ) := by omega
              have hcast : (((p.1 : ℤ) : ℝ) - ((p.2 : ℤ) : ℝ)) * α = -((m : ℝ) * α) := by
                rw [← Int.cast_sub, hsub, Int.cast_neg, Int.cast_natCast]; ring
              rw [hcast, minBound_neg]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (minBound_nonneg (Nat.cast_nonneg D))
    calc ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K,
          minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α)
        ≤ ∑ p ∈ P, minBound (D : ℝ) ((((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) * α) := hext
      _ = ∑ p ∈ P0, _ + (∑ p ∈ Ppos, _ + ∑ p ∈ Pneg, _) := by
          rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
      _ ≤ (K : ℝ) * (D : ℝ) + ((K : ℝ) * ∑ m ∈ Finset.Icc 1 K, minBound (D : ℝ) ((m : ℝ) * α) +
            (K : ℝ) * ∑ m ∈ Finset.Icc 1 K, minBound (D : ℝ) ((m : ℝ) * α)) := by
          gcongr
      _ = _ := by ring
  calc ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) * g d‖ ^ 2
      ≤ (D : ℝ) * ∑ d ∈ Finset.Ioc D D', ‖g d‖ ^ 2 := hcs2
    _ ≤ (D : ℝ) * ((Real.log (N : ℝ)) ^ 2 *
          ∑ k₁ ∈ Finset.Ioc U K, ∑ k₂ ∈ Finset.Ioc U K,
            minBound (D : ℝ) ((((k₁ : ℤ) - (k₂ : ℤ)) : ℝ) * α)) := by
        gcongr
    _ ≤ (D : ℝ) * ((Real.log (N : ℝ)) ^ 2 *
          ((K : ℝ) * (D : ℝ) + 2 * (K : ℝ) * ∑ m ∈ Finset.Icc 1 K, minBound (D : ℝ) ((m : ℝ) * α))) := by
        gcongr
    _ = (D : ℝ) * (Real.log (N : ℝ)) ^ 2 *
          ((K : ℝ) * (D : ℝ) + 2 * (K : ℝ) * ∑ m ∈ Finset.Icc 1 K, minBound (D : ℝ) ((m : ℝ) * α)) := by
        ring

lemma sum_Ioc_partition_add (g : ℕ → ℕ) (hg : Monotone g) (f : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ d ∈ Finset.Ioc (g j) (g (j + 1)), f d =
      ∑ d ∈ Finset.Ioc (g 0) (g n), f d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hdisj : Disjoint (Finset.Ioc (g 0) (g n)) (Finset.Ioc (g n) (g (n + 1))) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      rw [Finset.mem_Ioc] at h1 h2; omega
    have hunion : Finset.Ioc (g 0) (g n) ∪ Finset.Ioc (g n) (g (n + 1)) =
        Finset.Ioc (g 0) (g (n + 1)) := by
      have h0n : g 0 ≤ g n := hg (Nat.zero_le n)
      have hn1 : g n ≤ g (n + 1) := hg (Nat.le_succ n)
      ext d; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    rw [← Finset.sum_union hdisj, hunion]

lemma typeII_S2_rew (t h : ℕ) (ht10 : 10 ≤ t) :
    ∑ n ∈ Finset.Icc 1 (t ^ 30),
        ((muGt (t ^ 10) * ((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10))) n : ℂ) *
          e ((n : ℝ) * ((h : ℝ) * φ)) =
      ∑ d ∈ Finset.Ioc (t ^ 10) (t ^ 20), (μ d : ℂ) *
        ∑ k ∈ Finset.Ioc (t ^ 10) (t ^ 30 / d),
          (((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10)) k : ℂ) *
            e (((d * k : ℕ) : ℝ) * ((h : ℝ) * φ)) := by
  rw [sum_Icc_conv_mul]
  have hsub_d : Finset.Ioc (t ^ 10) (t ^ 20) ⊆ Finset.Icc 1 (t ^ 30) := by
    intro d hd; rw [Finset.mem_Ioc] at hd; rw [Finset.mem_Icc]
    exact ⟨by omega, le_trans hd.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩
  rw [← Finset.sum_subset hsub_d]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Ioc] at hd
    have hVd : t ^ 10 < d := hd.1
    have hmu : ((muGt (t ^ 10) d : ℝ) : ℂ) = (μ d : ℂ) := by simp [muGt, hVd]
    rw [hmu]
    congr 1
    have hsub_k : Finset.Ioc (t ^ 10) (t ^ 30 / d) ⊆ Finset.Icc 1 (t ^ 30 / d) := by
      intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; exact ⟨by omega, hk.2⟩
    rw [← Finset.sum_subset hsub_k]
    intro k hk hk_not
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ioc] at hk_not
    have hkU : k ≤ t ^ 10 := by omega
    simp [zeta_mul_lamGt_eq_zero_of_le hkU]
  · intro d hd hd_not
    rw [Finset.mem_Icc] at hd
    rw [Finset.mem_Ioc] at hd_not
    by_cases hVd : t ^ 10 < d
    · have hd_gt : t ^ 20 < d := by omega
      have hNd_le : t ^ 30 / d ≤ t ^ 10 := by
        have hlt : t ^ 30 < d * (t ^ 10 + 1) := by
          have h1 : t ^ 20 + 1 ≤ d := hd_gt
          have hpow : t ^ 30 = t ^ 20 * t ^ 10 := by ring
          have hexp : (t ^ 20 + 1) * (t ^ 10 + 1) = t ^ 20 * t ^ 10 + t ^ 20 + t ^ 10 + 1 := by ring
          have hmul : (t ^ 20 + 1) * (t ^ 10 + 1) ≤ d * (t ^ 10 + 1) := Nat.mul_le_mul_right _ h1
          omega
        by_contra hbig
        have hle : d * (t ^ 10 + 1) ≤ t ^ 30 :=
          le_trans (Nat.mul_le_mul_left d (by omega)) (Nat.mul_div_le (t ^ 30) d)
        omega
      have hinner0 : ∑ k ∈ Finset.Icc 1 (t ^ 30 / d),
          (((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10)) k : ℂ) *
            e (((d * k : ℕ) : ℝ) * ((h : ℝ) * φ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hkU : k ≤ t ^ 10 := by omega
        simp [zeta_mul_lamGt_eq_zero_of_le hkU]
      rw [hinner0, mul_zero]
    · have hmu0 : ((muGt (t ^ 10) d : ℝ) : ℂ) = 0 := by simp [muGt, hVd]
      rw [hmu0, zero_mul]

lemma typeII_S2_block {t h a q D D' : ℕ} (hh : 1 ≤ h) (ht10 : 10 ≤ t)
    (hD_ge : t ^ 10 ≤ D) (hD_le : D ≤ t ^ 20) (hDD' : D ≤ D') (hD'2 : D' ≤ 2 * D)
    (hcop : Nat.Coprime a q) (hq1 : 1 ≤ q)
    (hq_ge : ((t ^ 15 : ℕ) : ℝ) / (h : ℝ) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ 2 * ((t ^ 15 : ℕ) : ℝ))
    (hα : |(h : ℝ) * φ - (a : ℝ) / (q : ℝ)| ≤ (h : ℝ) / (q : ℝ) ^ 2)
    (hlogN : Real.log ((t ^ 30 : ℕ) : ℝ) ≤ 30 * (t : ℝ))
    (hlogq : 1 + Real.log (q : ℝ) ≤ 17 * (t : ℝ)) :
    ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) *
        ∑ k ∈ Finset.Ioc (t ^ 10) (t ^ 30 / d),
          (((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10)) k : ℂ) *
            e (((d * k : ℕ) : ℝ) * ((h : ℝ) * φ))‖ ≤
      Real.sqrt (900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4))) * (t : ℝ) ^ 27 := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have hN1 : 1 ≤ t ^ 30 := one_le_pow₀ (by omega : 1 ≤ t)
  have hU1 : 1 ≤ t ^ 10 := one_le_pow₀ (by omega : 1 ≤ t)
  have hD1 : 1 ≤ D := le_trans hU1 hD_ge
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hdy := typeII_dyadic_bound (N := t ^ 30) (U := t ^ 10) hN1 hU1 hD1 hDD' hD'2 ((h : ℝ) * φ)
  have hKD : (t ^ 30 / D) * D ≤ t ^ 30 := Nat.div_mul_le_self (t ^ 30) D
  have hK_le : t ^ 30 / D ≤ t ^ 20 := by
    calc t ^ 30 / D ≤ t ^ 30 / t ^ 10 := Nat.div_le_div_left hD_ge (by positivity)
      _ = t ^ 20 := by
          rw [show t ^ 30 = t ^ 10 * t ^ 20 by ring, Nat.mul_div_right _ (by positivity)]
  have hIcc := sum_minBound_Icc hcop hq1 hh hα (Nat.cast_nonneg D) (t ^ 30 / D)
  have hKD_R : ((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ) ≤ (t : ℝ) ^ 30 := by
    have hNcast : ((t ^ 30 : ℕ) : ℝ) = (t : ℝ) ^ 30 := by push_cast; ring
    rw [← hNcast]; exact_mod_cast hKD
  have hD_R : (D : ℝ) ≤ (t : ℝ) ^ 20 := by exact_mod_cast hD_le
  have hK_R : ((t ^ 30 / D : ℕ) : ℝ) ≤ (t : ℝ) ^ 20 := by exact_mod_cast hK_le
  have hq_R : (q : ℝ) ≤ 2 * (t : ℝ) ^ 15 := by
    have hYcast : ((t ^ 15 : ℕ) : ℝ) = (t : ℝ) ^ 15 := by push_cast; ring
    simpa [hYcast] using hq_le
  have hinvq : 1 / (q : ℝ) ≤ (h : ℝ) / (t : ℝ) ^ 15 := by
    have hYcast : ((t ^ 15 : ℕ) : ℝ) = (t : ℝ) ^ 15 := by push_cast; ring
    have h1 : (t : ℝ) ^ 15 / (h : ℝ) ≤ (q : ℝ) := by simpa [hYcast] using hq_ge
    rw [one_div, inv_le_comm₀ hqR (by positivity)]
    simpa [one_div] using h1
  have h4terms : ((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ) / (q : ℝ) + (D : ℝ) +
        ((t ^ 30 / D : ℕ) : ℝ) + (q : ℝ) ≤ ((h : ℝ) + 4) * (t : ℝ) ^ 20 := by
    have ht15_20 : (t : ℝ) ^ 15 ≤ (t : ℝ) ^ 20 := pow_le_pow_right₀ ht1 (by omega)
    have h1 : ((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ) / (q : ℝ) ≤ (h : ℝ) * (t : ℝ) ^ 20 := by
      calc ((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ) / (q : ℝ)
          = (((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ)) * (1 / (q : ℝ)) := by ring
        _ ≤ (t : ℝ) ^ 30 * ((h : ℝ) / (t : ℝ) ^ 15) := by gcongr
        _ = (h : ℝ) * (t : ℝ) ^ 15 := by field_simp [show (t : ℝ) ^ 15 ≠ 0 by positivity]
        _ ≤ (h : ℝ) * (t : ℝ) ^ 20 := by gcongr
    linarith
  have h4h1 : ((4 * h + 1 : ℕ) : ℝ) = 4 * (h : ℝ) + 1 := by push_cast; ring
  have hIcc_bd : ∑ m ∈ Finset.Icc 1 (t ^ 30 / D), minBound (D : ℝ) ((m : ℝ) * ((h : ℝ) * φ)) ≤
      34 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4) * (t : ℝ) ^ 21 := by
    have hmul : 2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) *
          (((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ) / (q : ℝ) + (D : ℝ) + ((t ^ 30 / D : ℕ) : ℝ) + (q : ℝ)) ≤
        2 * (4 * (h : ℝ) + 1) * (17 * (t : ℝ)) * (((h : ℝ) + 4) * (t : ℝ) ^ 20) := by
      rw [h4h1]; gcongr
    have heq : 2 * (4 * (h : ℝ) + 1) * (17 * (t : ℝ)) * (((h : ℝ) + 4) * (t : ℝ) ^ 20) =
        34 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4) * (t : ℝ) ^ 21 := by ring
    exact hIcc.trans (hmul.trans_eq heq)
  have hDK_Icc : (D : ℝ) * (2 * ((t ^ 30 / D : ℕ) : ℝ) *
        ∑ m ∈ Finset.Icc 1 (t ^ 30 / D), minBound (D : ℝ) ((m : ℝ) * ((h : ℝ) * φ))) ≤
      68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4) * (t : ℝ) ^ 51 := by
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (t ^ 30 / D), minBound (D : ℝ) ((m : ℝ) * ((h : ℝ) * φ)) :=
      Finset.sum_nonneg fun m _ => minBound_nonneg (Nat.cast_nonneg D)
    calc (D : ℝ) * (2 * ((t ^ 30 / D : ℕ) : ℝ) *
          ∑ m ∈ Finset.Icc 1 (t ^ 30 / D), minBound (D : ℝ) ((m : ℝ) * ((h : ℝ) * φ)))
        = 2 * (((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (t ^ 30 / D), minBound (D : ℝ) ((m : ℝ) * ((h : ℝ) * φ)) := by ring
      _ ≤ 2 * (t : ℝ) ^ 30 * (34 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4) * (t : ℝ) ^ 21) := by gcongr
      _ = 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4) * (t : ℝ) ^ 51 := by ring
  have hDKD : (D : ℝ) * (((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ)) ≤ (t : ℝ) ^ 51 := by
    have h50 : (t : ℝ) ^ 50 ≤ (t : ℝ) ^ 51 := pow_le_pow_right₀ ht1 (by omega)
    calc (D : ℝ) * (((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ)) ≤ (t : ℝ) ^ 20 * (t : ℝ) ^ 30 := by gcongr
      _ = (t : ℝ) ^ 50 := by ring
      _ ≤ (t : ℝ) ^ 51 := h50
  have hsq_bd : ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) *
        ∑ k ∈ Finset.Ioc (t ^ 10) (t ^ 30 / d),
          (((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10)) k : ℂ) *
            e (((d * k : ℕ) : ℝ) * ((h : ℝ) * φ))‖ ^ 2 ≤
      900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4)) * ((t : ℝ) ^ 27) ^ 2 := by
    have h53_54 : (t : ℝ) ^ 53 ≤ ((t : ℝ) ^ 27) ^ 2 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ ht1 (by omega)
    have hsum_nn2 : 0 ≤ (D : ℝ) * (((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ)) +
        (D : ℝ) * (2 * ((t ^ 30 / D : ℕ) : ℝ) *
          ∑ m ∈ Finset.Icc 1 (t ^ 30 / D), minBound (D : ℝ) ((m : ℝ) * ((h : ℝ) * φ))) :=
      add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg D)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => minBound_nonneg (Nat.cast_nonneg D))))
    have hlogN0 : 0 ≤ Real.log ((t ^ 30 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    calc ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) *
            ∑ k ∈ Finset.Ioc (t ^ 10) (t ^ 30 / d),
              (((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10)) k : ℂ) *
                e (((d * k : ℕ) : ℝ) * ((h : ℝ) * φ))‖ ^ 2
        ≤ (D : ℝ) * (Real.log ((t ^ 30 : ℕ) : ℝ)) ^ 2 *
            (((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ) +
              2 * ((t ^ 30 / D : ℕ) : ℝ) *
                ∑ m ∈ Finset.Icc 1 (t ^ 30 / D), minBound (D : ℝ) ((m : ℝ) * ((h : ℝ) * φ))) := hdy
      _ = (Real.log ((t ^ 30 : ℕ) : ℝ)) ^ 2 *
            ((D : ℝ) * (((t ^ 30 / D : ℕ) : ℝ) * (D : ℝ)) +
              (D : ℝ) * (2 * ((t ^ 30 / D : ℕ) : ℝ) *
                ∑ m ∈ Finset.Icc 1 (t ^ 30 / D), minBound (D : ℝ) ((m : ℝ) * ((h : ℝ) * φ)))) := by ring
      _ ≤ (30 * (t : ℝ)) ^ 2 *
            ((t : ℝ) ^ 51 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4) * (t : ℝ) ^ 51) := by gcongr
      _ = 900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4)) * (t : ℝ) ^ 53 := by ring
      _ ≤ 900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4)) * ((t : ℝ) ^ 27) ^ 2 := by
          have hCsq : 0 ≤ 900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4)) := by positivity
          gcongr
  calc ‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) *
          ∑ k ∈ Finset.Ioc (t ^ 10) (t ^ 30 / d),
            (((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10)) k : ℂ) *
              e (((d * k : ℕ) : ℝ) * ((h : ℝ) * φ))‖
      = Real.sqrt (‖∑ d ∈ Finset.Ioc D D', (μ d : ℂ) *
          ∑ k ∈ Finset.Ioc (t ^ 10) (t ^ 30 / d),
            (((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10)) k : ℂ) *
              e (((d * k : ℕ) : ℝ) * ((h : ℝ) * φ))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4)) * ((t : ℝ) ^ 27) ^ 2) :=
        Real.sqrt_le_sqrt hsq_bd
    _ = Real.sqrt (900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4))) * (t : ℝ) ^ 27 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma typeII_S2_bound {t h a q : ℕ} (hh : 1 ≤ h) (ht10 : 10 ≤ t)
    (hcop : Nat.Coprime a q) (hq1 : 1 ≤ q)
    (hq_ge : ((t ^ 15 : ℕ) : ℝ) / (h : ℝ) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ 2 * ((t ^ 15 : ℕ) : ℝ))
    (hα : |(h : ℝ) * φ - (a : ℝ) / (q : ℝ)| ≤ (h : ℝ) / (q : ℝ) ^ 2)
    (hlogN : Real.log ((t ^ 30 : ℕ) : ℝ) ≤ 30 * (t : ℝ))
    (hlogq : 1 + Real.log (q : ℝ) ≤ 17 * (t : ℝ)) :
    ‖∑ n ∈ Finset.Icc 1 (t ^ 30),
        ((muGt (t ^ 10) * ((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10))) n : ℂ) *
          e ((n : ℝ) * ((h : ℝ) * φ))‖ ≤
      10 * Real.sqrt (900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4))) * (t : ℝ) ^ 28 := by
  rw [typeII_S2_rew t h ht10]
  let g : ℕ → ℕ := fun j => min (t ^ 10 * 2 ^ j) (t ^ 20)
  have hg_mono : Monotone g := by
    intro i j hij; dsimp [g]
    exact min_le_min (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hij)) le_rfl
  have hg0 : g 0 = t ^ 10 := by
    simp [g, Nat.pow_le_pow_right (by omega : 1 ≤ t) (by omega : 10 ≤ 20)]
  have hg_top : g (10 * t) = t ^ 20 := by
    dsimp [g]
    have ht2pow : t ≤ 2 ^ t := (Nat.lt_two_pow_self (n := t)).le
    have hpow10 : t ^ 10 ≤ (2 ^ t) ^ 10 := Nat.pow_le_pow_left ht2pow 10
    have h2eq : (2 ^ t) ^ 10 = 2 ^ (10 * t) := by rw [← pow_mul, mul_comm t 10]
    have hmul : t ^ 20 ≤ t ^ 10 * 2 ^ (10 * t) := by
      calc t ^ 20 = t ^ 10 * t ^ 10 := by ring
        _ ≤ t ^ 10 * 2 ^ (10 * t) := Nat.mul_le_mul_left _ (h2eq ▸ hpow10)
    exact min_eq_right hmul
  let F : ℕ → ℂ := fun d => (μ d : ℂ) *
    ∑ k ∈ Finset.Ioc (t ^ 10) (t ^ 30 / d),
      (((ζ : ArithmeticFunction ℝ) * lamGt (t ^ 10)) k : ℂ) *
        e (((d * k : ℕ) : ℝ) * ((h : ℝ) * φ))
  have hpart : ∑ d ∈ Finset.Ioc (t ^ 10) (t ^ 20), F d =
      ∑ j ∈ Finset.range (10 * t), ∑ d ∈ Finset.Ioc (g j) (g (j + 1)), F d := by
    have hp := sum_Ioc_partition_add g hg_mono F (10 * t)
    rw [hg0, hg_top] at hp
    exact hp.symm
  change ‖∑ d ∈ Finset.Ioc (t ^ 10) (t ^ 20), F d‖ ≤ _
  rw [hpart]
  have hblock : ∀ j ∈ Finset.range (10 * t),
      ‖∑ d ∈ Finset.Ioc (g j) (g (j + 1)), F d‖ ≤
        Real.sqrt (900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4))) * (t : ℝ) ^ 27 := by
    intro j _
    have hDD' : g j ≤ g (j + 1) := hg_mono (Nat.le_succ j)
    rcases eq_or_lt_of_le hDD' with hEq | hLt
    · simp [hEq]; positivity
    have hD_ge : t ^ 10 ≤ g j := by rw [← hg0]; exact hg_mono (Nat.zero_le j)
    have hD_le : g j ≤ t ^ 20 := min_le_right _ _
    have hD_lt : g j < t ^ 20 := lt_of_lt_of_le hLt (min_le_right _ _)
    have hD_eq : g j = t ^ 10 * 2 ^ j := by
      dsimp [g] at hD_lt ⊢
      have hlt_left : t ^ 10 * 2 ^ j < t ^ 20 := by
        by_contra hnot
        push Not at hnot
        rw [min_eq_right hnot] at hD_lt
        exact lt_irrefl _ hD_lt
      exact min_eq_left hlt_left.le
    have hD'2 : g (j + 1) ≤ 2 * g j := by
      calc g (j + 1) ≤ t ^ 10 * 2 ^ (j + 1) := min_le_left _ _
        _ = 2 * (t ^ 10 * 2 ^ j) := by ring
        _ = 2 * g j := by rw [hD_eq]
    exact typeII_S2_block hh ht10 hD_ge hD_le hDD' hD'2 hcop hq1 hq_ge hq_le hα hlogN hlogq
  calc ‖∑ j ∈ Finset.range (10 * t), ∑ d ∈ Finset.Ioc (g j) (g (j + 1)), F d‖
      ≤ ∑ j ∈ Finset.range (10 * t), ‖∑ d ∈ Finset.Ioc (g j) (g (j + 1)), F d‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (10 * t),
          (Real.sqrt (900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4))) * (t : ℝ) ^ 27) :=
        Finset.sum_le_sum hblock
    _ = ((10 * t : ℕ) : ℝ) *
          (Real.sqrt (900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4))) * (t : ℝ) ^ 27) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 10 * Real.sqrt (900 * (1 + 68 * (4 * (h : ℝ) + 1) * ((h : ℝ) + 4))) * (t : ℝ) ^ 28 := by
        push_cast; ring

lemma expSum_vonMangoldt_bound (h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 4 * h + 10 ≤ t →
      ‖∑ n ∈ Finset.Icc 1 (t ^ 30), (Λ n : ℂ) * e ((n : ℝ) * ((h : ℝ) * φ))‖ ≤ C * (t : ℝ) ^ 28 := by
  let hR : ℝ := (h : ℝ)
  let C0 : ℝ := 30
  let C1 : ℝ := 60 * (68 + 2 * (4 * hR + 1) * 17 * (4 * hR ^ 3 + 4 * hR ^ 2 + 3))
  let C2 : ℝ := 30 * (68 + 2 * (4 * hR + 1) * 17 * (4 * hR ^ 3 + 4 * hR ^ 2 + 3))
  let Csq : ℝ := 900 * (1 + 68 * (4 * hR + 1) * (hR + 4))
  let C3 : ℝ := 10 * Real.sqrt Csq
  refine ⟨C0 + C1 + C2 + C3, by positivity, ?_⟩
  intro t ht
  have ht10 : 10 ≤ t := by omega
  have htR : (10 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht10
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
  have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
  let N : ℕ := t ^ 30
  let U : ℕ := t ^ 10
  let V : ℕ := t ^ 10
  let Y : ℕ := t ^ 15
  let α : ℝ := (h : ℝ) * φ
  have hN1 : 1 ≤ N := one_le_pow₀ (by omega : 1 ≤ t)
  have hU1 : 1 ≤ U := one_le_pow₀ (by omega : 1 ≤ t)
  have hV1 : 1 ≤ V := one_le_pow₀ (by omega : 1 ≤ t)
  have hY2 : 2 ≤ Y := by
    have : 2 ≤ t := by omega
    calc 2 ≤ t := this
      _ = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a, q, hcop, hq1, hq_ge, hq_le, hα⟩ := exists_fib_approx hh hY2
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_4h : 4 * h ≤ q := by
    have h4h2 : 4 * h ^ 2 ≤ t ^ 2 := by nlinarith
    have ht2_15 : t ^ 2 ≤ t ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (4 * h : ℝ) * (h : ℝ) ≤ (Y : ℝ) := by
      have : 4 * h * h ≤ Y := by dsimp [Y]; nlinarith
      exact_mod_cast this
    have hdiv : (4 * h : ℝ) ≤ (Y : ℝ) / (h : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast hh)).mpr hmul
    exact_mod_cast hdiv.trans hq_ge
  have hlogN : Real.log (N : ℝ) ≤ 30 * (t : ℝ) := by
    have hNcast : (N : ℝ) = (t : ℝ) ^ 30 := by dsimp [N]; push_cast; ring
    rw [hNcast, Real.log_pow]
    norm_num
    have := Real.log_le_sub_one_of_pos ht0
    linarith
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlogq : 1 + Real.log (q : ℝ) ≤ 17 * (t : ℝ) := by
    have hq_t16 : (q : ℝ) ≤ (t : ℝ) ^ 16 := by
      have hYcast : (Y : ℝ) = (t : ℝ) ^ 15 := by dsimp [Y]; push_cast; ring
      have h2t : (2 : ℝ) ≤ (t : ℝ) := by linarith
      calc (q : ℝ) ≤ 2 * (Y : ℝ) := hq_le
        _ = 2 * (t : ℝ) ^ 15 := by rw [hYcast]
        _ ≤ (t : ℝ) * (t : ℝ) ^ 15 := by gcongr
        _ = (t : ℝ) ^ 16 := by ring
    have hlq : Real.log (q : ℝ) ≤ Real.log ((t : ℝ) ^ 16) :=
      Real.log_le_log hqR hq_t16
    have hlt16 : Real.log ((t : ℝ) ^ 16) ≤ 16 * (t : ℝ) := by
      rw [Real.log_pow]; norm_num
      have := Real.log_le_sub_one_of_pos ht0
      linarith
    linarith
  have hNq_le : (N : ℝ) / (q : ℝ) ≤ hR * (t : ℝ) ^ 15 := by
    have hYcast : (Y : ℝ) = (t : ℝ) ^ 15 := by dsimp [Y]; push_cast; ring
    have hNcast : (N : ℝ) = (t : ℝ) ^ 30 := by dsimp [N]; push_cast; ring
    have ht15_pos : (0 : ℝ) < (t : ℝ) ^ 15 := by positivity
    have h1 : (t : ℝ) ^ 15 / hR ≤ (q : ℝ) := by simpa [hYcast, hR] using hq_ge
    calc (N : ℝ) / (q : ℝ) ≤ (t : ℝ) ^ 30 / ((t : ℝ) ^ 15 / hR) := by
          rw [hNcast]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1
      _ = hR * (t : ℝ) ^ 15 := by field_simp [ht15_pos.ne', show hR ≠ 0 by positivity]
  -- Decompose ∑ Λ(n) e(n α) via Vaughan's identity
  have hdecomp : ∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) * e ((n : ℝ) * α) =
      (∑ n ∈ Finset.Icc 1 N, (lamLe U n : ℂ) * e ((n : ℝ) * α)) +
      (∑ n ∈ Finset.Icc 1 N, ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α)) -
      (∑ n ∈ Finset.Icc 1 N, (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)) +
      (∑ n ∈ Finset.Icc 1 N, ((muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U)) n : ℂ) * e ((n : ℝ) * α)) := by
    have hpt : ∀ n : ℕ, (Λ n : ℂ) =
        ((lamLe U n : ℂ) + ((muLe V * ArithmeticFunction.log) n : ℂ) -
        (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ)) +
        ((muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U)) n : ℂ) := by
      intro n
      have h1 : Λ n = lamLe U n + lamGt U n := by
        rw [← ArithmeticFunction.add_apply, lamLe_add_lamGt]
      have hv : lamGt U + (muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ) =
          muLe V * ArithmeticFunction.log + muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U) := by
        nth_rw 1 [vaughan_identity U V]; ring
      have h2 := congr_fun (congr_arg DFunLike.coe hv) n
      simp only [ArithmeticFunction.add_apply] at h2
      have hr : Λ n = lamLe U n + (muLe V * ArithmeticFunction.log) n -
          ((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n +
          (muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U)) n := by
        linarith
      exact_mod_cast hr
    calc ∑ n ∈ Finset.Icc 1 N, (Λ n : ℂ) * e ((n : ℝ) * α)
        = ∑ n ∈ Finset.Icc 1 N,
            (((lamLe U n : ℂ) * e ((n : ℝ) * α) +
              ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α) -
              (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)) +
              ((muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U)) n : ℂ) * e ((n : ℝ) * α)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [hpt n]; ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Bound 1: S_small (lamLe U)
  have hS_small : ‖∑ n ∈ Finset.Icc 1 N, (lamLe U n : ℂ) * e ((n : ℝ) * α)‖ ≤ C0 * (t : ℝ) ^ 28 := by
    have hsub : Finset.Icc 1 U ⊆ Finset.Icc 1 N := by
      refine Finset.Icc_subset_Icc_right ?_
      dsimp [U, N]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have htr : ∑ n ∈ Finset.Icc 1 N, (lamLe U n : ℂ) * e ((n : ℝ) * α) =
        ∑ n ∈ Finset.Icc 1 U, (Λ n : ℂ) * e ((n : ℝ) * α) := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        simp [lamLe, hn.2]
      · intro n hn hn_not
        rw [Finset.mem_Icc] at hn hn_not
        simp [lamLe, show ¬(n ≤ U) by omega]
    rw [htr]
    calc ‖∑ n ∈ Finset.Icc 1 U, (Λ n : ℂ) * e ((n : ℝ) * α)‖
        ≤ ∑ n ∈ Finset.Icc 1 U, ‖(Λ n : ℂ) * e ((n : ℝ) * α)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 U, (30 * (t : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hnN : n ≤ N := le_trans hn.2 (by dsimp [U, N]; exact Nat.pow_le_pow_right (by omega) (by omega))
          have hln := ArithmeticFunction.vonMangoldt_le_log (n := n)
          have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hn.1)
          have hle := Real.log_le_log hn_pos (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hnN)
          linarith
      _ = (U : ℝ) * (30 * (t : ℝ)) := by simp [Nat.card_Icc]
      _ ≤ C0 * (t : ℝ) ^ 28 := by
          have hUcast : (U : ℝ) = (t : ℝ) ^ 10 := by dsimp [U]; push_cast; ring
          rw [hUcast]
          have : (t : ℝ) ^ 11 ≤ (t : ℝ) ^ 28 := pow_le_pow_right₀ ht1 (by omega)
          dsimp [C0]; linarith [show (t : ℝ) ^ 10 * (30 * (t : ℝ)) = 30 * (t : ℝ) ^ 11 by ring]
  -- Bound 2: S0 (muLe V * log)
  have hS0 : ‖∑ n ∈ Finset.Icc 1 N, ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α)‖ ≤
      C1 * (t : ℝ) ^ 28 := by
    have h1 := typeI_S0_bound N V hN1 α
    have hmin : min V N = t ^ 10 := by
      dsimp [V, N]; exact min_eq_left (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hmin] at h1
    have hdiv := sum_minBound_div hcop hq_4h hh hα N (t ^ 10)
    have ht10_cast : ((t ^ 10 : ℕ) : ℝ) = (t : ℝ) ^ 10 := by push_cast; ring
    have hterm1 : 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤ 68 * (t : ℝ) ^ 16 := by
      have hYcast : (Y : ℝ) = (t : ℝ) ^ 15 := by dsimp [Y]; push_cast; ring
      have hq2 : (q : ℝ) ≤ 2 * (t : ℝ) ^ 15 := by simpa [hYcast] using hq_le
      nlinarith [pow_nonneg ht0.le 15]
    have hterm2 : ((t ^ 10 : ℕ) : ℝ) * (4 * hR * (N : ℝ) / (q : ℝ)) / (q : ℝ) +
          4 * hR * (N : ℝ) / (q : ℝ) + ((t ^ 10 : ℕ) : ℝ) + (q : ℝ) ≤
        (4 * hR ^ 3 + 4 * hR ^ 2 + 3) * (t : ℝ) ^ 15 := by
      have hYcast : (Y : ℝ) = (t : ℝ) ^ 15 := by dsimp [Y]; push_cast; ring
      have hq1_div : 1 / (q : ℝ) ≤ hR / (t : ℝ) ^ 15 := by
        have h1 : (t : ℝ) ^ 15 / hR ≤ (q : ℝ) := by simpa [hYcast, hR] using hq_ge
        rw [one_div, inv_le_comm₀ hqR (by positivity)]
        simpa [one_div] using h1
      have hpart1 : ((t ^ 10 : ℕ) : ℝ) * (4 * hR * (N : ℝ) / (q : ℝ)) / (q : ℝ) ≤
          4 * hR ^ 3 * (t : ℝ) ^ 10 := by
        rw [ht10_cast]
        calc (t : ℝ) ^ 10 * (4 * hR * (N : ℝ) / (q : ℝ)) / (q : ℝ)
            = (t : ℝ) ^ 10 * (4 * hR * ((N : ℝ) / (q : ℝ))) * (1 / (q : ℝ)) := by ring
          _ ≤ (t : ℝ) ^ 10 * (4 * hR * (hR * (t : ℝ) ^ 15)) * (hR / (t : ℝ) ^ 15) := by
              gcongr
          _ = 4 * hR ^ 3 * (t : ℝ) ^ 10 := by field_simp [show (t : ℝ) ^ 15 ≠ 0 by positivity]
      have hpart2 : 4 * hR * (N : ℝ) / (q : ℝ) ≤ 4 * hR ^ 2 * (t : ℝ) ^ 15 := by
        calc 4 * hR * (N : ℝ) / (q : ℝ) = 4 * hR * ((N : ℝ) / (q : ℝ)) := by ring
          _ ≤ 4 * hR * (hR * (t : ℝ) ^ 15) := by gcongr
          _ = 4 * hR ^ 2 * (t : ℝ) ^ 15 := by ring
      have hpart3 : ((t ^ 10 : ℕ) : ℝ) ≤ (t : ℝ) ^ 15 := by
        rw [ht10_cast]; exact pow_le_pow_right₀ ht1 (by omega)
      have hpart4 : (q : ℝ) ≤ 2 * (t : ℝ) ^ 15 := by simpa [hYcast] using hq_le
      have hpart1' : 4 * hR ^ 3 * (t : ℝ) ^ 10 ≤ 4 * hR ^ 3 * (t : ℝ) ^ 15 := by
        have : (t : ℝ) ^ 10 ≤ (t : ℝ) ^ 15 := pow_le_pow_right₀ ht1 (by omega)
        gcongr
      linarith
    have hsum_bd : ∑ d ∈ Finset.Icc 1 (t ^ 10), minBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) ≤
        (68 + 2 * (4 * hR + 1) * 17 * (4 * hR ^ 3 + 4 * hR ^ 2 + 3)) * (t : ℝ) ^ 16 := by
      have h4h1 : ((4 * h + 1 : ℕ) : ℝ) = 4 * hR + 1 := by dsimp [hR]; push_cast; ring
      have hmul : 2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) *
            (((t ^ 10 : ℕ) : ℝ) * (4 * hR * (N : ℝ) / (q : ℝ)) / (q : ℝ) +
              4 * hR * (N : ℝ) / (q : ℝ) + ((t ^ 10 : ℕ) : ℝ) + (q : ℝ)) ≤
          2 * (4 * hR + 1) * (17 * (t : ℝ)) * ((4 * hR ^ 3 + 4 * hR ^ 2 + 3) * (t : ℝ) ^ 15) := by
        rw [h4h1]
        gcongr
      have hdiv' : ∑ m ∈ Finset.Icc 1 (t ^ 10), minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
          68 * (t : ℝ) ^ 16 +
          2 * (4 * hR + 1) * (17 * (t : ℝ)) * ((4 * hR ^ 3 + 4 * hR ^ 2 + 3) * (t : ℝ) ^ 15) := by
        linarith
      linarith [show 2 * (4 * hR + 1) * (17 * (t : ℝ)) * ((4 * hR ^ 3 + 4 * hR ^ 2 + 3) * (t : ℝ) ^ 15) =
        2 * (4 * hR + 1) * 17 * (4 * hR ^ 3 + 4 * hR ^ 2 + 3) * (t : ℝ) ^ 16 by ring]
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 (t ^ 10), minBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) :=
      Finset.sum_nonneg fun d _ => minBound_nonneg (by positivity)
    have hpow17 : (t : ℝ) ^ 17 ≤ (t : ℝ) ^ 28 := pow_le_pow_right₀ ht1 (by omega)
    calc ‖∑ n ∈ Finset.Icc 1 N, ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α)‖
        ≤ 2 * Real.log (N : ℝ) *
            ∑ d ∈ Finset.Icc 1 (t ^ 10), minBound ((N : ℝ) / (d : ℝ)) ((d : ℝ) * α) := h1
      _ ≤ 2 * (30 * (t : ℝ)) *
            ((68 + 2 * (4 * hR + 1) * 17 * (4 * hR ^ 3 + 4 * hR ^ 2 + 3)) * (t : ℝ) ^ 16) := by
          gcongr
      _ = C1 * (t : ℝ) ^ 17 := by dsimp [C1]; ring
      _ ≤ C1 * (t : ℝ) ^ 28 := by
          have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
          gcongr
  -- Bound 3: S1 ((muLe V * lamLe U) * zeta)
  have hS1 : ‖∑ n ∈ Finset.Icc 1 N,
      (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)‖ ≤
      C2 * (t : ℝ) ^ 28 := by
    have h1 := typeI_S1_bound N U V hN1 α
    have hmin : min (U * V) N = t ^ 20 := by
      dsimp [U, V, N]
      rw [← pow_add]
      exact min_eq_left (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hmin] at h1
    have hdiv := sum_minBound_div hcop hq_4h hh hα N (t ^ 20)
    have ht20_cast : ((t ^ 20 : ℕ) : ℝ) = (t : ℝ) ^ 20 := by push_cast; ring
    have hterm1 : 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤ 68 * (t : ℝ) ^ 20 := by
      have hYcast : (Y : ℝ) = (t : ℝ) ^ 15 := by dsimp [Y]; push_cast; ring
      have hq2 : (q : ℝ) ≤ 2 * (t : ℝ) ^ 15 := by simpa [hYcast] using hq_le
      have h16 : (t : ℝ) ^ 16 ≤ (t : ℝ) ^ 20 := pow_le_pow_right₀ ht1 (by omega)
      nlinarith [pow_nonneg ht0.le 15]
    have hterm2 : ((t ^ 20 : ℕ) : ℝ) * (4 * hR * (N : ℝ) / (q : ℝ)) / (q : ℝ) +
          4 * hR * (N : ℝ) / (q : ℝ) + ((t ^ 20 : ℕ) : ℝ) + (q : ℝ) ≤
        (4 * hR ^ 3 + 4 * hR ^ 2 + 3) * (t : ℝ) ^ 20 := by
      have hYcast : (Y : ℝ) = (t : ℝ) ^ 15 := by dsimp [Y]; push_cast; ring
      have hq1_div : 1 / (q : ℝ) ≤ hR / (t : ℝ) ^ 15 := by
        have h1 : (t : ℝ) ^ 15 / hR ≤ (q : ℝ) := by simpa [hYcast, hR] using hq_ge
        rw [one_div, inv_le_comm₀ hqR (by positivity)]
        simpa [one_div] using h1
      have hpart1 : ((t ^ 20 : ℕ) : ℝ) * (4 * hR * (N : ℝ) / (q : ℝ)) / (q : ℝ) ≤
          4 * hR ^ 3 * (t : ℝ) ^ 20 := by
        rw [ht20_cast]
        calc (t : ℝ) ^ 20 * (4 * hR * (N : ℝ) / (q : ℝ)) / (q : ℝ)
            = (t : ℝ) ^ 20 * (4 * hR * ((N : ℝ) / (q : ℝ))) * (1 / (q : ℝ)) := by ring
          _ ≤ (t : ℝ) ^ 20 * (4 * hR * (hR * (t : ℝ) ^ 15)) * (hR / (t : ℝ) ^ 15) := by
              gcongr
          _ = 4 * hR ^ 3 * (t : ℝ) ^ 20 := by field_simp [show (t : ℝ) ^ 15 ≠ 0 by positivity]
      have hpart2 : 4 * hR * (N : ℝ) / (q : ℝ) ≤ 4 * hR ^ 2 * (t : ℝ) ^ 20 := by
        have h15_20 : (t : ℝ) ^ 15 ≤ (t : ℝ) ^ 20 := pow_le_pow_right₀ ht1 (by omega)
        calc 4 * hR * (N : ℝ) / (q : ℝ) = 4 * hR * ((N : ℝ) / (q : ℝ)) := by ring
          _ ≤ 4 * hR * (hR * (t : ℝ) ^ 15) := by gcongr
          _ ≤ 4 * hR * (hR * (t : ℝ) ^ 20) := by gcongr
          _ = 4 * hR ^ 2 * (t : ℝ) ^ 20 := by ring
      have hpart4 : (q : ℝ) ≤ 2 * (t : ℝ) ^ 20 := by
        have h15_20 : (t : ℝ) ^ 15 ≤ (t : ℝ) ^ 20 := pow_le_pow_right₀ ht1 (by omega)
        have hq2 : (q : ℝ) ≤ 2 * (t : ℝ) ^ 15 := by simpa [hYcast] using hq_le
        linarith
      rw [ht20_cast] at hpart1 ⊢
      linarith
    have hsum_bd : ∑ m ∈ Finset.Icc 1 (t ^ 20), minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) ≤
        (68 + 2 * (4 * hR + 1) * 17 * (4 * hR ^ 3 + 4 * hR ^ 2 + 3)) * (t : ℝ) ^ 21 := by
      have h4h1 : ((4 * h + 1 : ℕ) : ℝ) = 4 * hR + 1 := by dsimp [hR]; push_cast; ring
      have hmul : 2 * ((4 * h + 1 : ℕ) : ℝ) * (1 + Real.log (q : ℝ)) *
            (((t ^ 20 : ℕ) : ℝ) * (4 * hR * (N : ℝ) / (q : ℝ)) / (q : ℝ) +
              4 * hR * (N : ℝ) / (q : ℝ) + ((t ^ 20 : ℕ) : ℝ) + (q : ℝ)) ≤
          2 * (4 * hR + 1) * (17 * (t : ℝ)) * ((4 * hR ^ 3 + 4 * hR ^ 2 + 3) * (t : ℝ) ^ 20) := by
        rw [h4h1]
        gcongr
      have h20_21 : (t : ℝ) ^ 20 ≤ (t : ℝ) ^ 21 := pow_le_pow_right₀ ht1 (by omega)
      linarith [show 2 * (4 * hR + 1) * (17 * (t : ℝ)) * ((4 * hR ^ 3 + 4 * hR ^ 2 + 3) * (t : ℝ) ^ 20) =
        2 * (4 * hR + 1) * 17 * (4 * hR ^ 3 + 4 * hR ^ 2 + 3) * (t : ℝ) ^ 21 by ring]
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (t ^ 20), minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) :=
      Finset.sum_nonneg fun m _ => minBound_nonneg (by positivity)
    have hpow22 : (t : ℝ) ^ 22 ≤ (t : ℝ) ^ 28 := pow_le_pow_right₀ ht1 (by omega)
    calc ‖∑ n ∈ Finset.Icc 1 N,
            (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)‖
        ≤ Real.log (N : ℝ) *
            ∑ m ∈ Finset.Icc 1 (t ^ 20), minBound ((N : ℝ) / (m : ℝ)) ((m : ℝ) * α) := h1
      _ ≤ (30 * (t : ℝ)) *
            ((68 + 2 * (4 * hR + 1) * 17 * (4 * hR ^ 3 + 4 * hR ^ 2 + 3)) * (t : ℝ) ^ 21) := by
          gcongr
      _ = C2 * (t : ℝ) ^ 22 := by dsimp [C2]; ring
      _ ≤ C2 * (t : ℝ) ^ 28 := by
          have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
          gcongr
  -- Bound 4: S2 (Type II bilinear sum)
  have hS2 : ‖∑ n ∈ Finset.Icc 1 N,
      ((muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U)) n : ℂ) * e ((n : ℝ) * α)‖ ≤
      C3 * (t : ℝ) ^ 28 :=
    typeII_S2_bound hh ht10 hcop hq1 hq_ge hq_le hα hlogN hlogq
  rw [hdecomp]
  calc ‖(∑ n ∈ Finset.Icc 1 N, (lamLe U n : ℂ) * e ((n : ℝ) * α)) +
        (∑ n ∈ Finset.Icc 1 N, ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α)) -
        (∑ n ∈ Finset.Icc 1 N, (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)) +
        (∑ n ∈ Finset.Icc 1 N, ((muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U)) n : ℂ) * e ((n : ℝ) * α))‖
      ≤ ‖∑ n ∈ Finset.Icc 1 N, (lamLe U n : ℂ) * e ((n : ℝ) * α)‖ +
        ‖∑ n ∈ Finset.Icc 1 N, ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α)‖ +
        ‖∑ n ∈ Finset.Icc 1 N, (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)‖ +
        ‖∑ n ∈ Finset.Icc 1 N, ((muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U)) n : ℂ) * e ((n : ℝ) * α)‖ := by
          linarith [norm_add_le
              ((∑ n ∈ Finset.Icc 1 N, (lamLe U n : ℂ) * e ((n : ℝ) * α)) +
                (∑ n ∈ Finset.Icc 1 N, ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α)) -
                (∑ n ∈ Finset.Icc 1 N, (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)))
              (∑ n ∈ Finset.Icc 1 N, ((muGt V * ((ζ : ArithmeticFunction ℝ) * lamGt U)) n : ℂ) * e ((n : ℝ) * α)),
            norm_sub_le
              ((∑ n ∈ Finset.Icc 1 N, (lamLe U n : ℂ) * e ((n : ℝ) * α)) +
                (∑ n ∈ Finset.Icc 1 N, ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α)))
              (∑ n ∈ Finset.Icc 1 N, (((muLe V * lamLe U) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * e ((n : ℝ) * α)),
            norm_add_le
              (∑ n ∈ Finset.Icc 1 N, (lamLe U n : ℂ) * e ((n : ℝ) * α))
              (∑ n ∈ Finset.Icc 1 N, ((muLe V * ArithmeticFunction.log) n : ℂ) * e ((n : ℝ) * α))]
    _ ≤ C0 * (t : ℝ) ^ 28 + C1 * (t : ℝ) ^ 28 + C2 * (t : ℝ) ^ 28 + C3 * (t : ℝ) ^ 28 := by gcongr
    _ = (C0 + C1 + C2 + C3) * (t : ℝ) ^ 28 := by ring

lemma exists_prime_gt_fract_mem {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ a < Int.fract ((p : ℝ) * φ) ∧ Int.fract ((p : ℝ) * φ) < b := by
  let x₀ : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let H : ℕ := ⌈1 / (2 * δ ^ 2)⌉₊ + 1
  have hH : 1 ≤ H := Nat.succ_le_succ (Nat.zero_le _)
  have hH_ge : 1 / (2 * δ ^ 2) ≤ (H : ℝ) := by
    calc 1 / (2 * δ ^ 2) ≤ (⌈1 / (2 * δ ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (H : ℝ) := by exact_mod_cast Nat.le_succ _
  have hfejer_out : ∀ n : ℕ, ¬(a < Int.fract ((n : ℝ) * φ) ∧ Int.fract ((n : ℝ) * φ) < b) →
      fejerKernel H ((n : ℝ) * φ - x₀) ≤ 1 / 2 := by
    intro n hn
    have hdist : δ ≤ distInt ((n : ℝ) * φ - x₀) :=
      distInt_sub_mid_ge ha hab hb hn
    have hk := fejerKernel_le_of_distInt hH hδ hdist
    have h4 : 1 / (4 * δ ^ 2 * H) ≤ 1 / 2 := by
      have hmul : 2 ≤ 4 * δ ^ 2 * (H : ℝ) := by
        calc (2 : ℝ) = 4 * δ ^ 2 * (1 / (2 * δ ^ 2)) := by field_simp [hδ.ne']; ring
          _ ≤ 4 * δ ^ 2 * (H : ℝ) := by gcongr
      exact one_div_le_one_div_of_le (by positivity) hmul
    linarith
  have hC : ∃ C_tot : ℝ, 0 ≤ C_tot ∧ ∀ t : ℕ, 4 * H + 10 ≤ t →
      ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Icc 1 (t ^ 30), (Λ n : ℂ) * e ((n : ℝ) * ((h : ℝ) * φ))‖ ≤
        C_tot * (t : ℝ) ^ 28 := by
    choose C hC0 hCb using fun (h : ℕ) (hh : h ∈ Finset.Ico 1 H) =>
      expSum_vonMangoldt_bound h (Finset.mem_Ico.mp hh).1
    refine ⟨∑ h ∈ Finset.Ico 1 H, if hh : h ∈ Finset.Ico 1 H then C h hh else 0, ?_, ?_⟩
    · refine Finset.sum_nonneg fun h hh => ?_
      rw [dif_pos hh]; exact hC0 h hh
    · intro t ht
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun h hh => ?_
      rw [dif_pos hh]
      have hht : 4 * h + 10 ≤ t := by
        have := (Finset.mem_Ico.mp hh).2
        omega
      exact hCb h hh t hht
  rcases hC with ⟨C_tot, hC_tot0, hC_tot⟩
  obtain ⟨C_pt, hC_pt⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  by_contra hnone
  push Not at hnone
  have hmain : ∀ t : ℕ, 4 * H + 10 ≤ t →
      (1 / 4 : ℝ) * (t : ℝ) ^ 30 - 2 * C_tot * (t : ℝ) ^ 28 ≤
        (B : ℝ) * (H : ℝ) * (30 * (t : ℝ)) + C_pt * (H : ℝ) * (t : ℝ) ^ 15 := by
    intro t ht
    let N : ℕ := t ^ 30
    have ht10 : (10 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 10 ≤ t)
    have ht0 : (0 : ℝ) < t := by linarith
    have hNpos : 1 ≤ N := one_le_pow₀ (by omega : 1 ≤ t)
    -- Lower bound on ∑ Λ(n) * (K_H - 1/2)
    have hfejer := fejer_weighted_sum_ge H N hH x₀
    have hpsi_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ Chebyshev.psi N := by
      have hcheb := Chebyshev.psi_ge N
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlogN : Real.log ((N : ℝ) + 1) ≤ (N : ℝ) * (0.1 : ℝ) := by
        have h1 : Real.log ((N : ℝ) + 1) ≤ (N : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)
          linarith
        -- Better: log(t^30 + 1) ≤ log(2 * t^30) = log 2 + 30 * log t ≤ 1 + 30 * t ≤ 0.1 * t^30
        have hN_ge : (10 : ℝ) ^ 30 ≤ (N : ℝ) := by
          dsimp [N]; push_cast; gcongr
        have hlogt : Real.log (t : ℝ) ≤ (t : ℝ) - 1 := Real.log_le_sub_one_of_pos ht0
        have hN2 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
        have hNcast : (N : ℝ) = (t : ℝ) ^ 30 := by dsimp [N]; push_cast; ring
        calc Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (N : ℝ)) :=
              Real.log_le_log (by positivity) hN2
          _ = Real.log 2 + Real.log ((t : ℝ) ^ 30) := by
              rw [Real.log_mul (by norm_num) (by positivity), hNcast]
          _ ≤ 1 + 30 * (t : ℝ) := by
              have hl2 : Real.log 2 ≤ 1 := by
                have := Real.log_le_sub_one_of_pos zero_lt_two
                linarith
              rw [Real.log_pow]
              norm_num
              linarith
          _ ≤ (N : ℝ) * (0.1 : ℝ) := by
              have ht29 : (10 : ℝ) ^ 29 ≤ (t : ℝ) ^ 29 := by gcongr
              have h31 : 1 + 30 * (t : ℝ) ≤ 31 * (t : ℝ) := by linarith
              have hpow : (N : ℝ) = (t : ℝ) * (t : ℝ) ^ 29 := by rw [hNcast]; ring
              nlinarith
      have hNcast : ((N : ℕ) : ℝ) = (t : ℝ) ^ 30 := by dsimp [N]; push_cast; ring
      rw [hNcast] at hcheb hlogN ⊢
      nlinarith
    have hsub_ge : (1 / 4 : ℝ) * (t : ℝ) ^ 30 - 2 * C_tot * (t : ℝ) ^ 28 ≤
        ∑ n ∈ Finset.Icc 1 N, Λ n * (fejerKernel H ((n : ℝ) * φ - x₀) - 1 / 2) := by
      have hpsi_sum : Chebyshev.psi N = ∑ n ∈ Finset.Icc 1 N, Λ n := by
        unfold Chebyshev.psi
        rw [Nat.floor_natCast]
        exact Finset.sum_congr (by ext n; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega) (fun _ _ => rfl)
      have hrew : ∑ n ∈ Finset.Icc 1 N, Λ n * (fejerKernel H ((n : ℝ) * φ - x₀) - 1 / 2) =
          (∑ n ∈ Finset.Icc 1 N, Λ n * fejerKernel H ((n : ℝ) * φ - x₀)) - (1 / 2) * Chebyshev.psi N := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hpsi_sum]
        ring
      rw [hrew]
      have hsum_exp := hC_tot t ht
      have hNcast : ((N : ℕ) : ℝ) = (t : ℝ) ^ 30 := by dsimp [N]; push_cast; ring
      linarith
    -- Upper bound on ∑ Λ(n) * (K_H - 1/2)
    have hsub_le : ∑ n ∈ Finset.Icc 1 N, Λ n * (fejerKernel H ((n : ℝ) * φ - x₀) - 1 / 2) ≤
        (B : ℝ) * (H : ℝ) * (30 * (t : ℝ)) + C_pt * (H : ℝ) * (t : ℝ) ^ 15 := by
      have hterm_le : ∀ n ∈ Finset.Icc 1 N,
          Λ n * (fejerKernel H ((n : ℝ) * φ - x₀) - 1 / 2) ≤
            if n.Prime then (if n ≤ B then Λ n * (H : ℝ) else 0) else Λ n * (H : ℝ) := by
        intro n hn
        have hK_le : fejerKernel H ((n : ℝ) * φ - x₀) - 1 / 2 ≤ (H : ℝ) := by
          linarith [fejerKernel_le hH ((n : ℝ) * φ - x₀)]
        have hL0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        split_ifs with hp hB
        · exact mul_le_mul_of_nonneg_left hK_le hL0
        · have hnot : ¬(a < Int.fract ((n : ℝ) * φ) ∧ Int.fract ((n : ℝ) * φ) < b) :=
            fun hmem => not_le_of_gt hmem.2 (hnone n hp (by omega) hmem.1)
          have hk := hfejer_out n hnot
          exact mul_nonpos_of_nonneg_of_nonpos hL0 (by linarith)
        · exact mul_le_mul_of_nonneg_left hK_le hL0
      have hsum1 : ∑ n ∈ Finset.Icc 1 N, Λ n * (fejerKernel H ((n : ℝ) * φ - x₀) - 1 / 2) ≤
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≤ B), Λ n * (H : ℝ)) +
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬n.Prime), Λ n * (H : ℝ)) := by
        calc ∑ n ∈ Finset.Icc 1 N, Λ n * (fejerKernel H ((n : ℝ) * φ - x₀) - 1 / 2)
            ≤ ∑ n ∈ Finset.Icc 1 N,
                (if n.Prime then (if n ≤ B then Λ n * (H : ℝ) else 0) else Λ n * (H : ℝ)) :=
              Finset.sum_le_sum hterm_le
          _ = (∑ n ∈ Finset.Icc 1 N, if n.Prime ∧ n ≤ B then Λ n * (H : ℝ) else 0) +
              (∑ n ∈ Finset.Icc 1 N, if ¬n.Prime then Λ n * (H : ℝ) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n _ => ?_
              by_cases hp : n.Prime <;> by_cases hB : n ≤ B <;> simp [hp, hB]
          _ = _ := by simp [Finset.sum_filter]
      have hp_bound : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≤ B), Λ n * (H : ℝ) ≤
          (B : ℝ) * (H : ℝ) * (30 * (t : ℝ)) := by
        have hle_each : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≤ B),
            Λ n * (H : ℝ) ≤ (30 * (t : ℝ)) * (H : ℝ) := by
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          have hln : Λ n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
          have hlN : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2)
          have hlogt : Real.log (N : ℝ) ≤ 30 * (t : ℝ) := by
            have hNcast : (N : ℝ) = (t : ℝ) ^ 30 := by dsimp [N]; push_cast; ring
            rw [hNcast, Real.log_pow]
            norm_num
            have := Real.log_le_sub_one_of_pos ht0
            linarith
          have hH0 : (0 : ℝ) ≤ H := by positivity
          exact mul_le_mul_of_nonneg_right (hln.trans (hlN.trans hlogt)) hH0
        have hcard : ((Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≤ B)).card ≤ B := by
          calc ((Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≤ B)).card
              ≤ (Finset.Icc 1 B).card := Finset.card_le_card (fun n hn => by
                rw [Finset.mem_filter] at hn; rw [Finset.mem_Icc]; exact ⟨(Finset.mem_Icc.mp hn.1).1, hn.2.2⟩)
            _ = B := by simp
        calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≤ B), Λ n * (H : ℝ)
            ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≤ B), (30 * (t : ℝ)) * (H : ℝ) :=
              Finset.sum_le_sum hle_each
          _ = (((Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≤ B)).card : ℝ) * ((30 * (t : ℝ)) * (H : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (B : ℝ) * ((30 * (t : ℝ)) * (H : ℝ)) := by
              gcongr
          _ = (B : ℝ) * (H : ℝ) * (30 * (t : ℝ)) := by ring
      have hnp_bound : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬n.Prime), Λ n * (H : ℝ) ≤
          C_pt * (H : ℝ) * (t : ℝ) ^ 15 := by
        have hsum_np : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬n.Prime), Λ n =
            Chebyshev.psi N - Chebyshev.theta N := by
          have hpsi_eq : Chebyshev.psi N = ∑ n ∈ Finset.Icc 1 N, Λ n := by
            unfold Chebyshev.psi; rw [Nat.floor_natCast]
            exact Finset.sum_congr (by ext x; simp; omega) (fun _ _ => rfl)
          have hth_eq : Chebyshev.theta N =
              ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime), Λ p := by
            unfold Chebyshev.theta
            rw [Nat.floor_natCast]
            have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by ext x; simp; omega
            rw [hI]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.mem_filter] at hp
            exact (ArithmeticFunction.vonMangoldt_apply_prime hp.2).symm
          have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => n.Prime) Λ
          rw [← hpsi_eq, ← hth_eq] at hsplit
          linarith
        have hsqrt : √(N : ℝ) = (t : ℝ) ^ 15 := by
          have hNcast : (N : ℝ) = ((t : ℝ) ^ 15) ^ 2 := by dsimp [N]; push_cast; ring
          rw [hNcast, Real.sqrt_sq (by positivity)]
        rw [← Finset.sum_mul, hsum_np]
        calc (Chebyshev.psi N - Chebyshev.theta N) * (H : ℝ)
            ≤ (C_pt * √(N : ℝ)) * (H : ℝ) := by gcongr; exact hC_pt N
          _ = C_pt * (H : ℝ) * (t : ℝ) ^ 15 := by rw [hsqrt]; ring
      linarith
    linarith
  -- Choose `t` sufficiently large to get a contradiction
  let M_bd : ℝ := 32 * C_tot + 480 * (B : ℝ) * (H : ℝ) + 16 * |C_pt| * (H : ℝ) + (4 * H + 10 : ℕ) + 1
  obtain ⟨t, ht_ge⟩ := exists_nat_gt M_bd
  have ht_min : 4 * H + 10 ≤ t := by
    have h4H : ((4 * H + 10 : ℕ) : ℝ) ≤ M_bd := by
      dsimp [M_bd]
      have h0 : (0 : ℝ) ≤ 32 * C_tot + 480 * (B : ℝ) * (H : ℝ) + 16 * |C_pt| * (H : ℝ) + 1 := by
        positivity
      linarith
    have : ((4 * H + 10 : ℕ) : ℝ) < (t : ℝ) := lt_of_le_of_lt h4H ht_ge
    exact_mod_cast this.le
  have hcontra := hmain t ht_min
  have ht_gt : 32 * C_tot + 480 * (B : ℝ) * (H : ℝ) + 16 * |C_pt| * (H : ℝ) + 1 ≤ (t : ℝ) := by
    have h4H : (0 : ℝ) ≤ ((4 * H + 10 : ℕ) : ℝ) := by positivity
    dsimp [M_bd] at ht_ge
    linarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
    have : (0 : ℝ) ≤ 32 * C_tot + 480 * (B : ℝ) * (H : ℝ) + 16 * |C_pt| * (H : ℝ) := by positivity
    linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have h_err1 : 2 * C_tot * (t : ℝ) ^ 28 ≤ (1 / 16 : ℝ) * (t : ℝ) ^ 30 := by
    have h1 : 32 * C_tot ≤ (t : ℝ) := by
      have : (0 : ℝ) ≤ 480 * (B : ℝ) * (H : ℝ) + 16 * |C_pt| * (H : ℝ) + 1 := by positivity
      linarith
    have h2 : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have hC1 : 2 * C_tot ≤ (1 / 16 : ℝ) * (t : ℝ) ^ 2 := by linarith
    have hpow : (t : ℝ) ^ 30 = (t : ℝ) ^ 2 * (t : ℝ) ^ 28 := by ring
    rw [hpow]
    calc 2 * C_tot * (t : ℝ) ^ 28 ≤ ((1 / 16 : ℝ) * (t : ℝ) ^ 2) * (t : ℝ) ^ 28 := by gcongr
      _ = (1 / 16 : ℝ) * ((t : ℝ) ^ 2 * (t : ℝ) ^ 28) := by ring
  have h_err2 : (B : ℝ) * (H : ℝ) * (30 * (t : ℝ)) ≤ (1 / 16 : ℝ) * (t : ℝ) ^ 30 := by
    have hBH : 480 * (B : ℝ) * (H : ℝ) ≤ (t : ℝ) := by
      have : (0 : ℝ) ≤ 32 * C_tot + 16 * |C_pt| * (H : ℝ) + 1 := by positivity
      linarith
    have hpow28 : (1 : ℝ) ≤ (t : ℝ) ^ 28 := one_le_pow₀ ht1
    have hpow : (t : ℝ) ^ 30 = (t : ℝ) ^ 2 * (t : ℝ) ^ 28 := by ring
    calc (B : ℝ) * (H : ℝ) * (30 * (t : ℝ))
        = (1 / 16 : ℝ) * ((480 * (B : ℝ) * (H : ℝ)) * (t : ℝ)) := by ring
      _ ≤ (1 / 16 : ℝ) * ((t : ℝ) * (t : ℝ)) := by gcongr
      _ = (1 / 16 : ℝ) * ((t : ℝ) ^ 2 * 1) := by ring
      _ ≤ (1 / 16 : ℝ) * ((t : ℝ) ^ 2 * (t : ℝ) ^ 28) := by gcongr
      _ = (1 / 16 : ℝ) * (t : ℝ) ^ 30 := by rw [← hpow]
  have h_err3 : C_pt * (H : ℝ) * (t : ℝ) ^ 15 ≤ (1 / 16 : ℝ) * (t : ℝ) ^ 30 := by
    have hCH : 16 * |C_pt| * (H : ℝ) ≤ (t : ℝ) := by
      have : (0 : ℝ) ≤ 32 * C_tot + 480 * (B : ℝ) * (H : ℝ) + 1 := by positivity
      linarith
    have hpow14 : (1 : ℝ) ≤ (t : ℝ) ^ 14 := one_le_pow₀ ht1
    have hpow : (t : ℝ) ^ 30 = (t : ℝ) * (t : ℝ) ^ 14 * (t : ℝ) ^ 15 := by ring
    calc C_pt * (H : ℝ) * (t : ℝ) ^ 15
        ≤ |C_pt| * (H : ℝ) * (t : ℝ) ^ 15 := by gcongr; exact le_abs_self C_pt
      _ = (1 / 16 : ℝ) * ((16 * |C_pt| * (H : ℝ)) * (t : ℝ) ^ 15) := by ring
      _ ≤ (1 / 16 : ℝ) * ((t : ℝ) * (t : ℝ) ^ 15) := by gcongr
      _ = (1 / 16 : ℝ) * ((t : ℝ) * 1 * (t : ℝ) ^ 15) := by ring
      _ ≤ (1 / 16 : ℝ) * ((t : ℝ) * (t : ℝ) ^ 14 * (t : ℝ) ^ 15) := by gcongr
      _ = (1 / 16 : ℝ) * (t : ℝ) ^ 30 := by rw [← hpow]
  have ht30_pos : (0 : ℝ) < (t : ℝ) ^ 30 := pow_pos ht0 30
  linarith

end OEISA360378

theorem OMA.solution : type_of% @OMA.S_oeis_a360378.main := by
  intro c hc
  rcases OEISA360378.col_interval_valid hc with ⟨ha, hab, hb⟩
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  let B := Nat.nth Nat.Prime M
  obtain ⟨p, hp, hBp, hlo, hhi⟩ := OEISA360378.exists_prime_gt_fract_mem ha hab hb B
  obtain ⟨r, hr, hwr⟩ := OEISA360378.wythoff_of_fract_mem hc hp.one_le hlo hhi
  refine ⟨Nat.count Nat.Prime p + 1, ⟨Nat.succ_pos _, r, hr, ?_⟩, ?_⟩
  · simpa using hwr.trans (Nat.nth_count hp).symm
  · by_contra hle
    have hlt : Nat.count Nat.Prime p < M := by omega
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime hlt
    rw [Nat.nth_count hp] at hmono
    exact absurd hBp (not_lt.mpr hmono.le)
