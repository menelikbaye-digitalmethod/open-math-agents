import OMAReductions.R_opg_continous_analogue_of_hirsch_conjecture_R1

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Set Filter Finset Real InnerProductGeometry
open OMA.S_opg_continous_analogue_of_hirsch_conjecture
namespace ContHirsch

/- Coordinate and zz9 estimates for the Allamigeon–Benchimol–Gaubert–Joswig polytope.
   Credit: @mbilenko03, merged proof of the continuous analogue of the Hirsch conjecture. -/
def expPair (lam : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lam, 1)
  | j + 1 =>
      let p := expPair lam j
      (1 + min p.1 p.2, 1 - (1 / 2 : ℝ) ^ (j + 1) + max p.1 p.2)

def uExp (lam : ℝ) (j : ℕ) : ℝ := (expPair lam j).1

def vExp (lam : ℝ) (j : ℕ) : ℝ := (expPair lam j).2

def zz14 (lam : ℝ) (j : ℕ) : ℝ := vExp lam j - uExp lam j

@[simp] lemma uExp_zero (lam : ℝ) : uExp lam 0 = lam := rfl

@[simp] lemma vExp_zero (lam : ℝ) : vExp lam 0 = 1 := rfl

lemma uExp_succ (lam : ℝ) (j : ℕ) :
    uExp lam (j + 1) = 1 + min (uExp lam j) (vExp lam j) := by
  simp [uExp, vExp, expPair]

lemma vExp_succ (lam : ℝ) (j : ℕ) :
    vExp lam (j + 1) =
      1 - (1 / 2 : ℝ) ^ (j + 1) + max (uExp lam j) (vExp lam j) := by
  simp [uExp, vExp, expPair]

lemma min_add_max_eq (a b : ℝ) : min a b + max a b = a + b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

lemma max_sub_min_eq_abs (a b : ℝ) : max a b - min a b = |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

lemma sum_exp (lam : ℝ) (j : ℕ) :
    uExp lam j + vExp lam j = 2 * (j : ℝ) + lam + (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp [uExp_zero, vExp_zero]
  | succ j ih =>
      rw [uExp_succ, vExp_succ]
      have hsum := min_add_max_eq (uExp lam j) (vExp lam j)
      have hpow : (1 / 2 : ℝ) ^ j = 2 * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        ring
      rw [Nat.cast_succ]
      linarith [hsum, ih, hpow]

lemma diff_zero (lam : ℝ) : zz14 lam 0 = 1 - lam := by
  simp [zz14]

lemma diff_succ (lam : ℝ) (j : ℕ) :
    zz14 lam (j + 1) = |zz14 lam j| - (1 / 2 : ℝ) ^ (j + 1) := by
  rw [zz14, vExp_succ, uExp_succ, zz14]
  have hsub := max_sub_min_eq_abs (uExp lam j) (vExp lam j)
  have habs : |uExp lam j - vExp lam j| = |vExp lam j - uExp lam j| := abs_sub_comm _ _
  linarith [hsub, habs]

lemma abs_diff_le {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (j : ℕ) :
    |zz14 lam j| ≤ (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero =>
      rw [diff_zero, pow_zero]
      rw [abs_le]
      constructor <;> linarith
  | succ j ih =>
      rw [diff_succ]
      have hpow : (1 / 2 : ℝ) ^ j = 2 * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        ring
      rw [abs_le]
      constructor <;> linarith [ih, abs_nonneg (zz14 lam j)]

lemma half_exp_bound {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (j : ℕ) :
    uExp lam j ≤ (j : ℝ) + lam / 2 + (1 / 2 : ℝ) ^ j ∧
      vExp lam j ≤ (j : ℝ) + lam / 2 + (1 / 2 : ℝ) ^ j := by
  have hsum := sum_exp lam j
  have habs := abs_diff_le h0 h2 j
  have hu : uExp lam j = (uExp lam j + vExp lam j) / 2 - zz14 lam j / 2 := by
    rw [zz14]
    ring
  have hv : vExp lam j = (uExp lam j + vExp lam j) / 2 + zz14 lam j / 2 := by
    rw [zz14]
    ring
  have hD : |zz14 lam j| / 2 ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    have : |zz14 lam j| / 2 ≤ ((1 / 2 : ℝ) ^ j) / 2 := by
      exact div_le_div_of_nonneg_right habs (by norm_num)
    linarith
  constructor
  · rw [hu, hsum]
    have : -(zz14 lam j) / 2 ≤ |zz14 lam j| / 2 := by
      have : -(zz14 lam j) ≤ |zz14 lam j| := neg_le_abs _
      linarith
    linarith
  · rw [hv, hsum]
    have : zz14 lam j / 2 ≤ |zz14 lam j| / 2 := by
      have : zz14 lam j ≤ |zz14 lam j| := le_abs_self _
      linarith
    linarith

def foldStep : ℕ → ℤ → ℤ
  | 0, u => u
  | k + 1, u => foldStep k (|u| - (2 : ℤ) ^ k)

lemma foldStep_two (q : ℤ) (hq : |q| ≤ 2) :
    foldStep 2 (2 * q) = if Even q then 1 else -1 := by
  have hb : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 := by
    rw [abs_le] at hq
    omega
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

lemma zz31 (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
  have hm' : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm']
  rw [pow_succ, mul_comm]

lemma even_two_pow (m : ℕ) (hm : 1 ≤ m) : Even ((2 : ℤ) ^ m) := by
  rw [even_iff_two_dvd]
  exact dvd_pow_self 2 (by omega)

lemma foldStep_sign {m : ℕ} {q : ℤ} (hm : 2 ≤ m) (hq : |q| ≤ (2 : ℤ) ^ (m - 1)) :
    foldStep m (2 * q) = if Even q then 1 else -1 := by
  induction m using Nat.strong_induction_on generalizing q with
  | _ m ih =>
      by_cases h2 : m = 2
      · subst h2
        exact foldStep_two q (by simpa using hq)
      · have hm3 : 3 ≤ m := by omega
        let q' : ℤ := |q| - (2 : ℤ) ^ (m - 2)
        have hfold : foldStep m (2 * q) = foldStep (m - 1) (2 * q') := by
          have hm1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm1]
          simp only [foldStep]
          apply congrArg (foldStep (m - 1))
          rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by omega)]
          rw [zz31 (m - 1) (by omega)]
          have hsub : (m - 1) - 1 = m - 2 := by omega
          rw [hsub]
          rw [show q' = |q| - (2 : ℤ) ^ (m - 2) from rfl]
          ring
        have hq' : |q'| ≤ (2 : ℤ) ^ ((m - 1) - 1) := by
          have hsub : (m - 1) - 1 = m - 2 := by omega
          rw [hsub, abs_le]
          have habs : |q| ≤ 2 * (2 : ℤ) ^ (m - 2) := by
            calc
              |q| ≤ (2 : ℤ) ^ (m - 1) := hq
              _ = 2 * (2 : ℤ) ^ ((m - 1) - 1) := zz31 (m - 1) (by omega)
              _ = 2 * (2 : ℤ) ^ (m - 2) := by rw [hsub]
          constructor <;> linarith [abs_nonneg q]
        have hpar : Even q' ↔ Even q := by
          have he : Even ((2 : ℤ) ^ (m - 2)) := even_two_pow (m - 2) (by omega)
          have habs : Even |q| ↔ Even q := by
            rcases le_total (0 : ℤ) q with hq0 | hq0
            · rw [abs_of_nonneg hq0]
            · rw [abs_of_nonpos hq0, even_neg]
          rw [show q' = |q| - (2 : ℤ) ^ (m - 2) from rfl, Int.even_sub, habs]
          simp [he]
        have hm' : 2 ≤ m - 1 := by omega
        rw [hfold, ih (m - 1) (by omega) hm' hq']
        by_cases hqE : Even q
        · simp [hqE, hpar]
        · simp [hqE, hpar]

def aSeq (r s : ℕ) : ℕ → ℤ
  | 0 => (2 : ℤ) ^ (r - 1) - 2 * (s : ℤ)
  | j + 1 => |aSeq r s j| - (2 : ℤ) ^ (r - 2 - j)

lemma foldStep_aSeq (r s k : ℕ) (hr : 3 ≤ r) (hk : k ≤ r - 1) :
    foldStep k (aSeq r s (r - 1 - k)) = aSeq r s (r - 1) := by
  induction k with
  | zero =>
      simp [foldStep]
  | succ k ih =>
      have hk2 : k ≤ r - 2 := by omega
      have hpred : r - 1 - (k + 1) = r - 2 - k := by omega
      have hsucc : r - 1 - k = (r - 2 - k) + 1 := by omega
      have hexp : r - 2 - (r - 2 - k) = k := by omega
      rw [foldStep, hpred]
      have hrec : |aSeq r s (r - 2 - k)| - (2 : ℤ) ^ k = aSeq r s ((r - 2 - k) + 1) := by
        simp only [aSeq]
        exact congrArg (fun n : ℕ => |aSeq r s (r - 2 - k)| - (2 : ℤ) ^ n) hexp.symm
      rw [hrec, ← hsucc]
      exact ih (by omega)

lemma aSeq_last (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    aSeq r s (r - 1) = if Even (s : ℤ) then 1 else -1 := by
  let q : ℤ := (2 : ℤ) ^ (r - 2) - (s : ℤ)
  have ha0 : aSeq r s 0 = 2 * q := by
    simp only [aSeq, q]
    rw [zz31 (r - 1) (by omega)]
    have : (r - 1) - 1 = r - 2 := by omega
    rw [this]
    ring
  have hq : |q| ≤ (2 : ℤ) ^ ((r - 1) - 1) := by
    have hsub : (r - 1) - 1 = r - 2 := by omega
    rw [hsub, abs_le]
    have hsZ : (s : ℤ) ≤ (2 : ℤ) ^ (r - 1) := by exact_mod_cast hs
    have hs0 : (0 : ℤ) ≤ (s : ℤ) := by exact_mod_cast Nat.zero_le s
    have hpow : (2 : ℤ) ^ (r - 1) = 2 * (2 : ℤ) ^ (r - 2) :=
      zz31 (r - 1) (by omega)
    constructor <;> linarith
  have hfold := foldStep_aSeq r s (r - 1) hr le_rfl
  have hsign := foldStep_sign (m := r - 1) (q := q) (by omega) hq
  rw [show r - 1 - (r - 1) = 0 by omega] at hfold
  rw [← hfold, ha0, hsign]
  have he : Even ((2 : ℤ) ^ (r - 2)) := even_two_pow (r - 2) (by omega)
  have hpar : Even q ↔ Even (s : ℤ) := by
    rw [show q = (2 : ℤ) ^ (r - 2) - (s : ℤ) from rfl, Int.even_sub]
    simp [he]
  by_cases hsE : Even (s : ℤ)
  · simp [hsE, hpar]
  · simp [hsE, hpar]

def zz20 (r s : ℕ) : ℝ := (2 * (s : ℝ)) / (2 : ℝ) ^ (r - 1)

lemma scaled_diff (r s j : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hj : j ≤ r - 1) :
    (2 : ℝ) ^ (r - 1) * zz14 (zz20 r s) j = (aSeq r s j : ℝ) := by
  induction j with
  | zero =>
      simp only [zz14, uExp_zero, vExp_zero, aSeq, zz20]
      have hN : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
      field_simp [hN]
      norm_cast
  | succ j ih =>
      have hj1 : j + 1 ≤ r - 1 := hj
      have hj0 : j ≤ r - 1 := by omega
      have hD := diff_succ (zz20 r s) j
      rw [hD]
      have ih' := ih hj0
      have hNpos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
      have habs : (2 : ℝ) ^ (r - 1) * |zz14 (zz20 r s) j| = |(aSeq r s j : ℝ)| := by
        rw [← abs_of_pos hNpos, ← abs_mul, ih']
      have hpow : (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (r - 2 - j) := by
        have hsplit : r - 1 = (r - 2 - j) + (j + 1) := by omega
        rw [one_div, inv_pow]
        calc
          (2 : ℝ) ^ (r - 1) * ((2 : ℝ) ^ (j + 1))⁻¹
              = (2 : ℝ) ^ ((r - 2 - j) + (j + 1)) * ((2 : ℝ) ^ (j + 1))⁻¹ := by rw [hsplit]
          _ = (2 : ℝ) ^ (r - 2 - j) * (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (j + 1))⁻¹ := by
                rw [pow_add]
          _ = (2 : ℝ) ^ (r - 2 - j) := by
                rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), mul_one]
      have hcast : (aSeq r s (j + 1) : ℝ) =
          |(aSeq r s j : ℝ)| - (2 : ℝ) ^ (r - 2 - j) := by
        simp only [aSeq, Int.cast_sub, Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
      calc
        (2 : ℝ) ^ (r - 1) * (|zz14 (zz20 r s) j| - (1 / 2 : ℝ) ^ (j + 1))
            = (2 : ℝ) ^ (r - 1) * |zz14 (zz20 r s) j|
                - (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) ^ (j + 1) := by ring
        _ = |(aSeq r s j : ℝ)| - (2 : ℝ) ^ (r - 2 - j) := by rw [habs, hpow]
        _ = (aSeq r s (j + 1) : ℝ) := by rw [hcast]

lemma diff_dyadic (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    zz14 (zz20 r s) (r - 1) =
      (if Even s then (1 : ℝ) else -1) / (2 : ℝ) ^ (r - 1) := by
  have hsc := scaled_diff r s (r - 1) hr hs le_rfl
  rw [aSeq_last r s hr hs] at hsc
  have hE : Even (s : ℤ) ↔ Even s := Int.even_coe_nat s
  have hN : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
  by_cases hsE : Even s
  · rw [if_pos (hE.mpr hsE)] at hsc
    have hsc' : zz14 (zz20 r s) (r - 1) * (2 : ℝ) ^ (r - 1) = 1 := by
      simpa [Int.cast_one, mul_comm] using hsc
    rw [if_pos hsE]
    exact ((div_eq_iff hN).mpr hsc'.symm).symm
  · have hsZ : ¬ Even (s : ℤ) := fun h => hsE (hE.mp h)
    rw [if_neg hsZ] at hsc
    have hsc' : zz14 (zz20 r s) (r - 1) * (2 : ℝ) ^ (r - 1) = -1 := by
      simpa [Int.cast_neg, Int.cast_one, mul_comm] using hsc
    rw [if_neg hsE]
    exact ((div_eq_iff hN).mpr hsc'.symm).symm

lemma lamOf_mem (r s : ℕ) (hs : s ≤ 2 ^ (r - 1)) (_hr : 1 ≤ r) :
    0 ≤ zz20 r s ∧ zz20 r s ≤ 2 := by
  unfold zz20
  have hN : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  constructor
  · apply div_nonneg
    · positivity
    · exact le_of_lt hN
  · rw [div_le_iff₀ hN]
    have hs' : (s : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by exact_mod_cast hs
    linarith

lemma half_pow_div (n : ℕ) : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
  rw [div_pow, one_pow]

lemma half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma lam_half (r s : ℕ) (hr : 1 ≤ r) :
    zz20 r s / 2 = (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
  unfold zz20
  have hN : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
  calc
    (2 * (s : ℝ) / (2 : ℝ) ^ (r - 1)) / 2
        = (s : ℝ) / (2 : ℝ) ^ (r - 1) := by field_simp [hN]
    _ = (s : ℝ) * (1 / (2 : ℝ) ^ (r - 1)) := by rw [div_eq_mul_one_div]
    _ = (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by rw [half_pow_div]

lemma dom_exponents (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    uExp (zz20 r s) (r - 1) =
        ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) +
          (if Even s then 0 else (1 / 2 : ℝ) ^ (r - 1)) ∧
      vExp (zz20 r s) (r - 1) =
        ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) +
          (if Even s then (1 / 2 : ℝ) ^ (r - 1) else 0) := by
  set lam := zz20 r s
  have hsum := sum_exp lam (r - 1)
  have hdiff := diff_dyadic r s hr hs
  have hhalf := lam_half r s (by omega)
  have hδ : (1 / 2 : ℝ) ^ (r - 1) = 1 / (2 : ℝ) ^ (r - 1) := half_pow_div _
  have hu : uExp lam (r - 1) =
      (uExp lam (r - 1) + vExp lam (r - 1)) / 2 - zz14 lam (r - 1) / 2 := by
    rw [zz14]
    ring
  have hv : vExp lam (r - 1) =
      (uExp lam (r - 1) + vExp lam (r - 1)) / 2 + zz14 lam (r - 1) / 2 := by
    rw [zz14]
    ring
  by_cases hsE : Even s
  · rw [if_pos hsE] at hdiff
    constructor
    · have hu' : uExp lam (r - 1) = ↑(r - 1) + lam / 2 := by
        rw [hu, hsum, hdiff, hδ]
        ring
      rw [if_pos hsE, hu', hhalf]
      ring
    · have hv' : vExp lam (r - 1) =
          ↑(r - 1) + lam / 2 + 1 / (2 : ℝ) ^ (r - 1) := by
        rw [hv, hsum, hdiff, hδ]
        ring
      rw [if_pos hsE, hv', hhalf, hδ]
  · rw [if_neg hsE] at hdiff
    constructor
    · have hu' : uExp lam (r - 1) =
          ↑(r - 1) + lam / 2 + (1 / 2 : ℝ) ^ (r - 1) := by
        rw [hu, hsum, hdiff, hδ]
        ring
      rw [if_neg hsE, hu', hhalf]
    · have hv' : vExp lam (r - 1) = ↑(r - 1) + lam / 2 := by
        rw [hv, hsum, hdiff, hδ]
        ring
      rw [if_neg hsE, hv', hhalf]
      ring

lemma early_exp_le (r s j : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hj : j ≤ r - 2) :
    uExp (zz20 r s) j ≤ ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) ∧
      vExp (zz20 r s) j ≤ ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
  have hmem := lamOf_mem r s hs (by omega)
  have hb := half_exp_bound hmem.1 hmem.2 j
  have hhalf := lam_half r s (by omega)
  have hpow := half_pow_le_one j
  have hjc : (j : ℝ) ≤ ↑(r - 2) := by exact_mod_cast (show j ≤ r - 2 by omega)
  have hsub : ↑(r - 2) + (1 : ℝ) = ↑(r - 1) := by
    rw [Nat.cast_sub (show 2 ≤ r by omega), Nat.cast_sub (show 1 ≤ r by omega)]
    ring
  constructor
  · linarith [hb.1, hhalf, hpow, hjc, hsub]
  · linarith [hb.2, hhalf, hpow, hjc, hsub]

def zz6 (i : ℕ) : ℕ := (i - 2) / 3 + 1

def zz7 (i : ℕ) : ℕ := (i - 2) % 3

lemma levelIndex_pos (i : ℕ) : 1 ≤ zz6 i := by
  unfold zz6
  omega

lemma idx_sub_u (j : ℕ) (hj : 1 ≤ j) : 3 * j - 1 - 2 = 3 * (j - 1) := by omega

lemma levelIndex_u (j : ℕ) (hj : 1 ≤ j) : zz6 (3 * j - 1) = j := by
  unfold zz6
  rw [idx_sub_u j hj, Nat.mul_div_cancel_left (j - 1) (by decide : 0 < 3)]
  omega

lemma kindIndex_u (j : ℕ) (hj : 1 ≤ j) : zz7 (3 * j - 1) = 0 := by
  unfold zz7
  rw [idx_sub_u j hj]
  simp

lemma levelIndex_v (j : ℕ) (hj : 1 ≤ j) : zz6 (3 * j) = j := by
  unfold zz6
  have h : 3 * j - 2 = 1 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_div_right 1 (j - 1) (by decide : 0 < 3)]
  have : 1 / 3 = 0 := by decide
  rw [this]
  omega

lemma kindIndex_v (j : ℕ) (hj : 1 ≤ j) : zz7 (3 * j) = 1 := by
  unfold zz7
  have h : 3 * j - 2 = 1 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_mod_self_right]

lemma levelIndex_w (j : ℕ) (hj : 1 ≤ j) : zz6 (3 * j + 1) = j := by
  unfold zz6
  have h : 3 * j + 1 - 2 = 2 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_div_right 2 (j - 1) (by decide : 0 < 3)]
  have : 2 / 3 = 0 := by decide
  rw [this]
  omega

lemma kindIndex_w (j : ℕ) (hj : 1 ≤ j) : zz7 (3 * j + 1) = 2 := by
  unfold zz7
  have h : 3 * j + 1 - 2 = 2 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_mod_self_right]

lemma levelIndex_le (r i : ℕ) (hi : i < 3 * r + 1) (h0 : i ≠ 0) (h1 : i ≠ 1)
    (ht1 : i ≠ 3 * r - 1) (ht2 : i ≠ 3 * r) : zz6 i ≤ r - 1 := by
  have hr : 2 ≤ r := by
    by_contra hr
    interval_cases r <;> omega
  have hiU : i ≤ 3 * r - 2 := by omega
  have hsub : i - 2 ≤ 3 * r - 4 := by omega
  have h4 : 3 * r - 4 = 2 + (r - 2) * 3 := by omega
  have hdivR : (3 * r - 4) / 3 = r - 2 := by
    rw [h4, Nat.add_mul_div_right 2 (r - 2) (by decide : 0 < 3)]
    have h0 : 2 / 3 = 0 := by decide
    rw [h0, zero_add]
  have hq : (i - 2) / 3 ≤ r - 2 := by
    by_contra hq
    have hgt : r - 1 ≤ (i - 2) / 3 := by omega
    have hdecomp : 3 * ((i - 2) / 3) + (i - 2) % 3 = i - 2 := Nat.div_add_mod (i - 2) 3
    have hmul : 3 * (r - 1) ≤ 3 * ((i - 2) / 3) := Nat.mul_le_mul_left 3 hgt
    have : 3 * (r - 1) ≤ i - 2 := by
      calc
        3 * (r - 1) ≤ 3 * ((i - 2) / 3) := hmul
        _ ≤ 3 * ((i - 2) / 3) + (i - 2) % 3 := Nat.le_add_right _ _
        _ = i - 2 := hdecomp
    omega
  unfold zz6
  omega

def zz26 (r : ℕ) (t : ℝ) (i k : ℕ) : ℝ :=
  if i = 0 then
    if k = 0 then 1 else 0
  else if i = 1 then
    if k = 1 then 1 else 0
  else if i = 3 * r - 1 then
    if k = 2 * r - 2 then -1 else 0
  else if i = 3 * r then
    if k = 2 * r - 1 then -1 else 0
  else if zz7 i = 0 then
    if k = 2 * zz6 i then 1
    else if k = 2 * zz6 i - 2 then -t else 0
  else if zz7 i = 1 then
    if k = 2 * zz6 i then 1
    else if k = 2 * zz6 i - 1 then -t else 0
  else
    let j := zz6 i
    let coeff := t ^ (1 - (1 / 2 : ℝ) ^ j)
    if k = 2 * j + 1 then 1
    else if k = 2 * j - 2 then -coeff
    else if k = 2 * j - 1 then -coeff else 0

def row (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) : Space (2 * r) :=
  WithLp.toLp 2 (fun k : Fin (2 * r) => zz26 r t i.val k.val)

def rhs (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) : ℝ :=
  if i.val = 0 then t ^ 2 else if i.val = 1 then t else 0

lemma inner_row (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) (x : Space (2 * r)) :
    inner ℝ (row r t i) x = ∑ k : Fin (2 * r), zz26 r t i.val k.val * x k := by
  simp only [row, PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [Real.inner_apply]

lemma zz27 {d : ℕ} (k0 : Fin d) (a : ℝ) (x : Space d) :
    ∑ k : Fin d, (if k = k0 then a else 0) * x k = a * x k0 := by
  rw [Finset.sum_eq_single k0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hk
    exact absurd (Finset.mem_univ k0) hk

lemma sum_sparse2 {d : ℕ} (k1 k2 : Fin d) (hk : k1 ≠ k2) (a b : ℝ) (x : Space d) :
    ∑ k : Fin d, (if k = k1 then a else if k = k2 then b else 0) * x k =
      a * x k1 + b * x k2 := by
  have hfun : ∀ k, (if k = k1 then a else if k = k2 then b else 0) * x k =
      (if k = k1 then a else 0) * x k + (if k = k2 then b else 0) * x k := by
    intro k
    by_cases h1 : k = k1
    · subst h1
      simp only [if_pos rfl, if_true, if_neg hk, add_zero, zero_add, zero_mul, mul_zero]
    · by_cases h2 : k = k2
      · subst h2
        simp only [if_neg h1, if_pos rfl, if_true, zero_add, add_zero, zero_mul, mul_zero]
      · simp only [if_neg h1, if_neg h2, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => hfun k), Finset.sum_add_distrib, zz27, zz27]

lemma sum_sparse3 {d : ℕ} (k1 k2 k3 : Fin d) (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (a b c : ℝ) (x : Space d) :
    ∑ k : Fin d,
        (if k = k1 then a else if k = k2 then b else if k = k3 then c else 0) * x k =
      a * x k1 + b * x k2 + c * x k3 := by
  have hfun : ∀ k,
      (if k = k1 then a else if k = k2 then b else if k = k3 then c else 0) * x k =
        ((if k = k1 then a else 0) * x k + (if k = k2 then b else 0) * x k) +
          (if k = k3 then c else 0) * x k := by
    intro k
    by_cases h1 : k = k1
    · subst h1
      simp only [if_pos rfl, if_true, if_neg h12, if_neg h13, add_zero, zero_add, zero_mul, mul_zero]
    · by_cases h2 : k = k2
      · subst h2
        simp only [if_neg h1, if_pos rfl, if_true, if_neg h23, zero_add, add_zero, zero_mul, mul_zero]
      · by_cases h3 : k = k3
        · subst h3
          simp only [if_neg h1, if_neg h2, if_pos rfl, if_true, zero_add, add_zero, zero_mul, mul_zero]
        · simp only [if_neg h1, if_neg h2, if_neg h3, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => hfun k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    zz27, zz27, zz27]

lemma inner_headU {r : ℕ} (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1)) (hi : i.val = 0)
    (k : Fin (2 * r)) (hk : k.val = 0) : inner ℝ (row r t i) x = x k := by
  rw [inner_row]
  have hform : ∀ j : Fin (2 * r), zz26 r t i.val j.val = if j = k then 1 else 0 := by
    intro j
    have h0 : zz26 r t 0 j.val = if j.val = 0 then 1 else 0 := by simp [zz26]
    rw [hi, h0]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 0 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, zz27]
  simp

lemma inner_headV {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1))
    (hi : i.val = 1) (k : Fin (2 * r)) (hk : k.val = 1) : inner ℝ (row r t i) x = x k := by
  rw [inner_row]
  have hform : ∀ j : Fin (2 * r), zz26 r t i.val j.val = if j = k then 1 else 0 := by
    intro j
    have h1 : zz26 r t 1 j.val = if j.val = 1 then 1 else 0 := by
      simp [zz26]
    rw [hi, h1]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 1 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, zz27]
  simp

lemma inner_tailU {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1))
    (hi : i.val = 3 * r - 1) (k : Fin (2 * r)) (hk : k.val = 2 * r - 2) :
    inner ℝ (row r t i) x = -x k := by
  rw [inner_row]
  have hdis0 : i.val ≠ 0 := by omega
  have hdis1 : i.val ≠ 1 := by omega
  have hform : ∀ j : Fin (2 * r), zz26 r t i.val j.val = if j = k then -1 else 0 := by
    intro j
    simp only [zz26, if_neg hdis0, if_neg hdis1, if_pos hi]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 2 * r - 2 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, zz27]
  simp

lemma inner_tailV {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1))
    (hi : i.val = 3 * r) (k : Fin (2 * r)) (hk : k.val = 2 * r - 1) :
    inner ℝ (row r t i) x = -x k := by
  rw [inner_row]
  have hdis0 : i.val ≠ 0 := by omega
  have hdis1 : i.val ≠ 1 := by omega
  have hdisT : i.val ≠ 3 * r - 1 := by omega
  have hform : ∀ j : Fin (2 * r), zz26 r t i.val j.val = if j = k then -1 else 0 := by
    intro j
    simp only [zz26, if_neg hdis0, if_neg hdis1, if_neg hdisT, if_pos hi]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 2 * r - 1 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, zz27]
  simp

lemma inner_stepU {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (x : Space (2 * r)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 1) (i : Fin (3 * r + 1)) (hi : i.val = 3 * j - 1) (ku kp : Fin (2 * r))
    (hu : ku.val = 2 * j) (hp : kp.val = 2 * j - 2) :
    inner ℝ (row r t i) x = x ku - t * x kp := by
  rw [inner_row]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have ht1 : i.val ≠ 3 * r - 1 := by omega
  have ht2 : i.val ≠ 3 * r := by omega
  have hne : ku ≠ kp := by
    intro h
    apply_fun Fin.val at h
    omega
  have hform : ∀ k : Fin (2 * r), zz26 r t i.val k.val =
      if k = ku then 1 else if k = kp then -t else 0 := by
    intro k
    simp only [zz26, if_neg h0, if_neg h1, if_neg ht1, if_neg ht2]
    have hc : zz7 i.val = 0 := by simpa [hi] using kindIndex_u j hj1
    have hl : zz6 i.val = j := by simpa [hi] using levelIndex_u j hj1
    simp only [hc, if_true, hl]
    by_cases hku : k = ku
    · subst hku
      have hnat : (2 * j) ≠ 2 * j - 2 := by omega
      simp [hu, hnat, hne]
    · have hku' : k.val ≠ 2 * j := by
        intro hv
        apply hku
        exact Fin.ext (hv.trans hu.symm)
      by_cases hkp : k = kp
      · subst hkp
        have hnat : 2 * j - 2 ≠ 2 * j := by omega
        simp [hp, hnat, hku]
      · have hkp' : k.val ≠ 2 * j - 2 := by
          intro hv
          apply hkp
          exact Fin.ext (hv.trans hp.symm)
        simp [hku, hkp, hku', hkp']
  simp_rw [hform, sum_sparse2 ku kp hne]
  ring

lemma inner_stepV {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (x : Space (2 * r)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 1) (i : Fin (3 * r + 1)) (hi : i.val = 3 * j) (ku kp : Fin (2 * r))
    (hu : ku.val = 2 * j) (hp : kp.val = 2 * j - 1) :
    inner ℝ (row r t i) x = x ku - t * x kp := by
  rw [inner_row]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have ht1 : i.val ≠ 3 * r - 1 := by omega
  have ht2 : i.val ≠ 3 * r := by omega
  have hc0 : zz7 i.val ≠ 0 := by
    have : zz7 i.val = 1 := by simpa [hi] using kindIndex_v j hj1
    omega
  have hne : ku ≠ kp := by
    intro h
    apply_fun Fin.val at h
    omega
  have hform : ∀ k : Fin (2 * r), zz26 r t i.val k.val =
      if k = ku then 1 else if k = kp then -t else 0 := by
    intro k
    simp only [zz26, if_neg h0, if_neg h1, if_neg ht1, if_neg ht2, if_neg hc0]
    have hc : zz7 i.val = 1 := by simpa [hi] using kindIndex_v j hj1
    have hl : zz6 i.val = j := by simpa [hi] using levelIndex_v j hj1
    simp only [hc, if_true, hl]
    by_cases hku : k = ku
    · subst hku
      have hnat : (2 * j) ≠ 2 * j - 1 := by omega
      simp [hu, hnat, hne]
    · have hku' : k.val ≠ 2 * j := by
        intro hv
        apply hku
        exact Fin.ext (hv.trans hu.symm)
      by_cases hkp : k = kp
      · subst hkp
        have hnat : 2 * j - 1 ≠ 2 * j := by omega
        simp [hp, hnat, hku]
      · have hkp' : k.val ≠ 2 * j - 1 := by
          intro hv
          apply hkp
          exact Fin.ext (hv.trans hp.symm)
        simp [hku, hkp, hku', hkp']
  simp_rw [hform, sum_sparse2 ku kp hne]
  ring

lemma inner_stepW {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (x : Space (2 * r)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 1) (i : Fin (3 * r + 1)) (hi : i.val = 3 * j + 1)
    (kw ka kb : Fin (2 * r)) (hw : kw.val = 2 * j + 1) (ha : ka.val = 2 * j - 2)
    (hb : kb.val = 2 * j - 1) :
    inner ℝ (row r t i) x =
      x kw - t ^ (1 - (1 / 2 : ℝ) ^ j) * x ka - t ^ (1 - (1 / 2 : ℝ) ^ j) * x kb := by
  rw [inner_row]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have ht1 : i.val ≠ 3 * r - 1 := by omega
  have ht2 : i.val ≠ 3 * r := by omega
  have hc0 : zz7 i.val ≠ 0 := by
    have : zz7 i.val = 2 := by simpa [hi] using kindIndex_w j hj1
    omega
  have hc1 : zz7 i.val ≠ 1 := by
    have : zz7 i.val = 2 := by simpa [hi] using kindIndex_w j hj1
    omega
  have h12 : kw ≠ ka := by
    intro h
    apply_fun Fin.val at h
    omega
  have h13 : kw ≠ kb := by
    intro h
    apply_fun Fin.val at h
    omega
  have h23 : ka ≠ kb := by
    intro h
    apply_fun Fin.val at h
    omega
  set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j) with hcoeff
  have hform : ∀ k : Fin (2 * r), zz26 r t i.val k.val =
      if k = kw then 1 else if k = ka then -coeff else if k = kb then -coeff else 0 := by
    intro k
    simp only [zz26, if_neg h0, if_neg h1, if_neg ht1, if_neg ht2, if_neg hc0, if_neg hc1]
    have hl : zz6 i.val = j := by simpa [hi] using levelIndex_w j hj1
    simp only [hl, hcoeff]
    by_cases hkw : k = kw
    · subst hkw
      have hna : (2 * j + 1) ≠ 2 * j - 2 := by omega
      have hnb : (2 * j + 1) ≠ 2 * j - 1 := by omega
      simp [hw, hna, hnb, h12, h13]
    · have hkw' : k.val ≠ 2 * j + 1 := by
        intro hv
        apply hkw
        exact Fin.ext (hv.trans hw.symm)
      by_cases hka : k = ka
      · subst hka
        have hnat : 2 * j - 2 ≠ 2 * j + 1 := by omega
        have hnb : 2 * j - 2 ≠ 2 * j - 1 := by omega
        simp [ha, hnat, hnb, hkw, h23]
      · have hka' : k.val ≠ 2 * j - 2 := by
          intro hv
          apply hka
          exact Fin.ext (hv.trans ha.symm)
        by_cases hkb : k = kb
        · subst hkb
          have hna : 2 * j - 1 ≠ 2 * j + 1 := by omega
          have hnb : 2 * j - 1 ≠ 2 * j - 2 := by omega
          simp [hb, hna, hnb, hkw, hka]
        · have hkb' : k.val ≠ 2 * j - 1 := by
            intro hv
            apply hkb
            exact Fin.ext (hv.trans hb.symm)
          simp [hkw, hka, hkb, hkw', hka', hkb']
  simp_rw [hform, sum_sparse3 kw ka kb h12 h13 h23]
  ring

def zz1 {d : ℕ} (x : Space d) (k : ℕ) : ℝ :=
  if h : k < d then x ⟨k, h⟩ else 0

lemma zz29 {d : ℕ} (x : Space d) (k : ℕ) (hk : k < d) :
    zz1 x k = x ⟨k, hk⟩ := by
  unfold zz1
  rw [dif_pos hk]

lemma zz2 {d : ℕ} (x : Space d) (k : Fin d) : x k = zz1 x k.val := by
  unfold zz1
  rw [dif_pos k.isLt]

def zz8 (r : ℕ) : Space (2 * r) :=
  WithLp.toLp 2 (fun k : Fin (2 * r) => if k.val = 0 then (1 : ℝ) else 0)

lemma objective_eq_row (r : ℕ) (t : ℝ) :
    zz8 r = row r t ⟨0, by omega⟩ := by
  ext k
  simp [zz8, row, zz26]

lemma inner_objective {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) :
    inner ℝ (zz8 r) x = zz1 x 0 := by
  rw [objective_eq_row r t, inner_headU t x ⟨0, by omega⟩ rfl ⟨0, by omega⟩ rfl, zz2]

def zz13 (r : ℕ) (t : ℝ) : Space (2 * r) :=
  WithLp.toLp 2 (fun _ : Fin (2 * r) => t⁻¹)

lemma zz18 {r : ℕ} (t : ℝ) (k : ℕ) (hk : k < 2 * r) :
    zz1 (zz13 r t) k = t⁻¹ := by
  rw [zz29 _ _ hk]
  simp [zz13]

def grow (t : ℝ) (k : ℕ) : ℝ := t ^ 2 * (2 * t) ^ k

def zz28 (t : ℝ) (r : ℕ) : ℝ := t ^ 2 * (2 * t) ^ (2 * r)

def zz3 (r : ℕ) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1)) : ℝ :=
  rhs r t i - inner ℝ (row r t i) x

lemma feas_headU {r : ℕ} {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (hr : 1 ≤ r) : zz1 x 0 ≤ t ^ 2 := by
  have hle := hx ⟨0, by omega⟩
  rw [inner_headU t x ⟨0, by omega⟩ rfl ⟨0, by omega⟩ rfl, zz2] at hle
  simpa [rhs] using hle

lemma feas_headV {r : ℕ} {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (hr : 1 ≤ r) : zz1 x 1 ≤ t := by
  have hle := hx ⟨1, by omega⟩
  rw [inner_headV hr t x ⟨1, by omega⟩ rfl ⟨1, by omega⟩ rfl, zz2] at hle
  have hrhs : rhs r t ⟨1, by omega⟩ = t := by simp [rhs]
  linarith

lemma feas_tailU {r : ℕ} (hr : 1 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    0 ≤ zz1 x (2 * r - 2) := by
  let i : Fin (3 * r + 1) := ⟨3 * r - 1, by omega⟩
  let k : Fin (2 * r) := ⟨2 * r - 2, by omega⟩
  have hle := hx i
  rw [inner_tailU hr t x i rfl k rfl, zz2 x k] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * r - 1 := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * r - 1 ≠ 0), if_neg (by omega : 3 * r - 1 ≠ 1)]
  linarith

lemma feas_tailV {r : ℕ} (hr : 1 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    0 ≤ zz1 x (2 * r - 1) := by
  let i : Fin (3 * r + 1) := ⟨3 * r, by omega⟩
  let k : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
  have hle := hx i
  rw [inner_tailV hr t x i rfl k rfl, zz2 x k] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * r := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * r ≠ 0), if_neg (by omega : 3 * r ≠ 1)]
  linarith

lemma feas_stepU {r : ℕ} (hr : 2 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r - 1) :
    zz1 x (2 * j) ≤ t * zz1 x (2 * j - 2) := by
  let i : Fin (3 * r + 1) := ⟨3 * j - 1, by omega⟩
  let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
  let kp : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
  have hle := hx i
  rw [inner_stepU hr t x j hj1 hj2 i rfl ku kp rfl rfl, zz2 x ku, zz2 x kp] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * j - 1 := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * j - 1 ≠ 0), if_neg (by omega : 3 * j - 1 ≠ 1)]
  linarith

lemma feas_stepV {r : ℕ} (hr : 2 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r - 1) :
    zz1 x (2 * j) ≤ t * zz1 x (2 * j - 1) := by
  let i : Fin (3 * r + 1) := ⟨3 * j, by omega⟩
  let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
  let kp : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
  have hle := hx i
  rw [inner_stepV hr t x j hj1 hj2 i rfl ku kp rfl rfl, zz2 x ku, zz2 x kp] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * j := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * j ≠ 0), if_neg (by omega : 3 * j ≠ 1)]
  linarith

lemma feas_stepW {r : ℕ} (hr : 2 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r - 1) :
    zz1 x (2 * j + 1) ≤
      t ^ (1 - (1 / 2 : ℝ) ^ j) * (zz1 x (2 * j - 2) + zz1 x (2 * j - 1)) := by
  let i : Fin (3 * r + 1) := ⟨3 * j + 1, by omega⟩
  let kw : Fin (2 * r) := ⟨2 * j + 1, by omega⟩
  let ka : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
  let kb : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
  have hle := hx i
  rw [inner_stepW hr t x j hj1 hj2 i rfl kw ka kb rfl rfl rfl, zz2 x kw,
    zz2 x ka, zz2 x kb] at hle
  have hrhs : rhs r t i = 0 := by
    have hi : i.val = 3 * j + 1 := rfl
    simp only [rhs, hi, if_neg (by omega : 3 * j + 1 ≠ 0), if_neg (by omega : 3 * j + 1 ≠ 1)]
  linarith

lemma coeff_le {t : ℝ} (ht : 1 ≤ t) (j : ℕ) :
    t ^ (1 - (1 / 2 : ℝ) ^ j) ≤ t := by
  have hexp : 1 - (1 / 2 : ℝ) ^ j ≤ 1 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht hexp

lemma rowFun_abs_le {r : ℕ} {t : ℝ} (ht : 1 ≤ t) (i k : ℕ) : |zz26 r t i k| ≤ t := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  dsimp only [zz26]
  split_ifs
  all_goals
    first
    | (simp only [abs_zero]; linarith)
    | (simp only [abs_one]; linarith)
    | (simp only [abs_neg, abs_one]; linarith)
    | (simp only [abs_neg, abs_of_nonneg ht0]; linarith)
    | (simp only [abs_neg, abs_of_nonneg (Real.rpow_nonneg ht0 _)]; exact coeff_le ht _)

lemma grow_step (t : ℝ) (ht : 1 < t) (m : ℕ) : t * grow t m ≤ grow t (m + 2) := by
  have hpow : (2 * t) ^ (m + 2) = (2 * t) ^ m * (2 * t) ^ 2 := by rw [pow_add]
  have hcoef : t ^ 3 ≤ 4 * t ^ 4 := by
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have h1 : (1 : ℝ) ≤ 4 * t := by linarith
    calc
      t ^ 3 = 1 * t ^ 3 := by ring
      _ ≤ (4 * t) * t ^ 3 := mul_le_mul_of_nonneg_right h1 ht3
      _ = 4 * t ^ 4 := by ring
  have hnn : 0 ≤ (2 * t) ^ m := by positivity
  have hsq : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
  unfold grow
  calc
    t * (t ^ 2 * (2 * t) ^ m) = t ^ 3 * (2 * t) ^ m := by ring
    _ ≤ (4 * t ^ 4) * (2 * t) ^ m := mul_le_mul_of_nonneg_right hcoef hnn
    _ = t ^ 2 * ((2 * t) ^ m * (2 * t) ^ 2) := by rw [hsq]; ring
    _ = t ^ 2 * (2 * t) ^ (m + 2) := by rw [← hpow]

lemma grow_w (t : ℝ) (ht : 1 < t) (m : ℕ) :
    t * (grow t m + grow t (m + 1)) ≤ grow t (m + 3) := by
  have hcoef : t ^ 3 * (1 + 2 * t) ≤ 8 * t ^ 5 := by
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have h1 : (1 : ℝ) + 2 * t ≤ 4 * t := by linarith
    have h2 : 4 * t ≤ 4 * t ^ 2 := by
      have ht1 : (1 : ℝ) ≤ t := by linarith
      have := mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ 4 * t)
      linarith
    have h3 : 4 * t ^ 2 ≤ 8 * t ^ 2 := by linarith
    have hlt : (1 : ℝ) + 2 * t ≤ 8 * t ^ 2 := by linarith
    calc
      t ^ 3 * (1 + 2 * t) = (1 + 2 * t) * t ^ 3 := by ring
      _ ≤ (8 * t ^ 2) * t ^ 3 := mul_le_mul_of_nonneg_right hlt ht3
      _ = 8 * t ^ 5 := by ring
  have hnn : 0 ≤ (2 * t) ^ m := by positivity
  have hpow : (2 * t) ^ (m + 3) = (2 * t) ^ m * (2 * t) ^ 3 := by rw [pow_add]
  have hcube : (2 * t) ^ 3 = 8 * t ^ 3 := by ring
  unfold grow
  have hsum : t ^ 2 * (2 * t) ^ m + t ^ 2 * (2 * t) ^ (m + 1) =
      t ^ 2 * (2 * t) ^ m * (1 + 2 * t) := by
    rw [pow_succ]
    ring
  calc
    t * (t ^ 2 * (2 * t) ^ m + t ^ 2 * (2 * t) ^ (m + 1))
        = t ^ 3 * (1 + 2 * t) * (2 * t) ^ m := by rw [hsum]; ring
    _ ≤ (8 * t ^ 5) * (2 * t) ^ m := mul_le_mul_of_nonneg_right hcoef hnn
    _ = t ^ 2 * ((2 * t) ^ m * (2 * t) ^ 3) := by rw [hcube]; ring
    _ = t ^ 2 * (2 * t) ^ (m + 3) := by rw [← hpow]

lemma coord_nonneg {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 0 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    ∀ k, k < 2 * r → 0 ≤ zz1 x k := by
  have aux : ∀ n, (∀ m < n, ∀ k, k < 2 * r → 2 * r - k = m → 0 ≤ zz1 x k) →
      ∀ k, k < 2 * r → 2 * r - k = n → 0 ≤ zz1 x k := by
    intro n ih k hk hn
    by_cases hV : k = 2 * r - 1
    · rw [hV]
      exact feas_tailV (by omega) hx
    · by_cases hU : k = 2 * r - 2
      · rw [hU]
        exact feas_tailU (by omega) hx
      · by_cases hE : Even k
        · rcases hE with ⟨j, hj⟩
          have hk2 : k = 2 * j := by simpa [Nat.two_mul] using hj
          have hstep := feas_stepU hr hx (j + 1) (by omega) (by omega)
          have hpos : 0 ≤ zz1 x (k + 2) :=
            ih (2 * r - (k + 2)) (by omega) (k + 2) (by omega) rfl
          have hA : 2 * (j + 1) = k + 2 := by omega
          have hB : 2 * (j + 1) - 2 = k := by omega
          have hstep' : zz1 x (k + 2) ≤ t * zz1 x k := by
            simpa [hA, hB] using hstep
          nlinarith
        · have hO : Odd k := Nat.not_even_iff_odd.mp hE
          rcases hO with ⟨j, hj⟩
          have hstep := feas_stepV hr hx (j + 1) (by omega) (by omega)
          have hpos : 0 ≤ zz1 x (k + 1) :=
            ih (2 * r - (k + 1)) (by omega) (k + 1) (by omega) rfl
          have hA : 2 * (j + 1) = k + 1 := by omega
          have hB : 2 * (j + 1) - 1 = k := by omega
          have hstep' : zz1 x (k + 1) ≤ t * zz1 x k := by
            simpa [hA, hB] using hstep
          nlinarith
  intro k hk
  exact Nat.strong_induction_on
    (p := fun n => ∀ k, k < 2 * r → 2 * r - k = n → 0 ≤ zz1 x k)
    (2 * r - k) aux k hk rfl

lemma coord_le_grow {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    ∀ k, k < 2 * r → zz1 x k ≤ grow t k := by
  have aux : ∀ k, (∀ m < k, m < 2 * r → zz1 x m ≤ grow t m) →
      k < 2 * r → zz1 x k ≤ grow t k := by
    intro k ih hk
    by_cases h0 : k = 0
    · rw [h0]
      rw [show grow t 0 = t ^ 2 by simp [grow]]
      exact feas_headU hx (by omega)
    · by_cases h1 : k = 1
      · rw [h1]
        have hv := feas_headV hx (by omega)
        have hgrow : t ≤ grow t 1 := by
          unfold grow
          have : (1 : ℝ) ≤ 2 * t ^ 2 := by nlinarith
          nlinarith
        linarith
      · by_cases hE : Even k
        · rcases hE with ⟨j, hj⟩
          have hk2 : k = 2 * j := by simpa [Nat.two_mul] using hj
          have hstep := feas_stepU hr hx j (by omega) (by omega)
          have hprev : zz1 x (2 * j - 2) ≤ grow t (2 * j - 2) := by
            apply ih (2 * j - 2) (by omega) (by omega)
          have hmul : t * zz1 x (2 * j - 2) ≤ t * grow t (2 * j - 2) := by
            exact mul_le_mul_of_nonneg_left hprev (by linarith)
          have hidx : 2 * j - 2 + 2 = k := by omega
          have hgrow := grow_step t ht (2 * j - 2)
          have hgrow' : t * grow t (2 * j - 2) ≤ grow t k := by
            simpa [hidx] using hgrow
          have hstep' : zz1 x k ≤ t * zz1 x (2 * j - 2) := by
            simpa [hk2] using hstep
          linarith
        · have hO : Odd k := Nat.not_even_iff_odd.mp hE
          rcases hO with ⟨j, hj⟩
          have hstep := feas_stepW hr hx j (by omega) (by omega)
          have hA : zz1 x (2 * j - 2) ≤ grow t (2 * j - 2) :=
            ih (2 * j - 2) (by omega) (by omega)
          have hB : zz1 x (2 * j - 1) ≤ grow t (2 * j - 1) :=
            ih (2 * j - 1) (by omega) (by omega)
          set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j)
          have ht0 : 0 ≤ coeff := Real.rpow_nonneg (by linarith) _
          have hcoeff : coeff ≤ t := coeff_le (le_of_lt ht) j
          have hsum : zz1 x (2 * j - 2) + zz1 x (2 * j - 1) ≤
              grow t (2 * j - 2) + grow t (2 * j - 1) := by linarith
          have hnnG : 0 ≤ grow t (2 * j - 2) + grow t (2 * j - 1) := by
            unfold grow
            positivity
          have hstep' : zz1 x k ≤ coeff *
              (zz1 x (2 * j - 2) + zz1 x (2 * j - 1)) := by
            simpa [hj] using hstep
          have h1 : coeff * (zz1 x (2 * j - 2) + zz1 x (2 * j - 1)) ≤
              coeff * (grow t (2 * j - 2) + grow t (2 * j - 1)) :=
            mul_le_mul_of_nonneg_left hsum ht0
          have h2 : coeff * (grow t (2 * j - 2) + grow t (2 * j - 1)) ≤
              t * (grow t (2 * j - 2) + grow t (2 * j - 1)) :=
            mul_le_mul_of_nonneg_right hcoeff hnnG
          have hidx : 2 * j - 2 + 3 = k := by omega
          have hsucc : 2 * j - 2 + 1 = 2 * j - 1 := by omega
          have h3 : t * (grow t (2 * j - 2) + grow t (2 * j - 1)) ≤ grow t k := by
            have hw := grow_w t ht (2 * j - 2)
            rw [hsucc, hidx] at hw
            exact hw
          linarith
  intro k hk
  exact Nat.strong_induction_on k (fun k ih hk => aux k ih hk) hk

lemma grow_le_big {t : ℝ} (ht : 1 < t) (r k : ℕ) (hk : k ≤ 2 * r) :
    grow t k ≤ zz28 t r := by
  unfold grow zz28
  have hbase : (1 : ℝ) ≤ 2 * t := by linarith
  have hpow : (2 * t) ^ k ≤ (2 * t) ^ (2 * r) := pow_le_pow_right₀ hbase hk
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

lemma coord_abs_le {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (k : ℕ) (hk : k < 2 * r) : |zz1 x k| ≤ zz28 t r := by
  rw [abs_of_nonneg (coord_nonneg hr (by linarith) hx k hk)]
  exact (coord_le_grow hr ht hx k hk).trans (grow_le_big ht r k (by omega))

lemma norm_le_radius {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i) :
    ‖x‖ ≤ Real.sqrt (↑(2 * r)) * zz28 t r := by
  set B := zz28 t r
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin (2 * r), ‖x i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin (2 * r) => ℝ) x
  have hterm : ∀ i : Fin (2 * r), ‖x i‖ ^ 2 ≤ B ^ 2 := by
    intro i
    have habs : ‖x i‖ ≤ B := by
      rw [Real.norm_eq_abs, zz2]
      exact coord_abs_le hr ht hx i.val i.isLt
    exact pow_le_pow_left₀ (norm_nonneg _) habs 2
  have hsumle : ∑ i : Fin (2 * r), ‖x i‖ ^ 2 ≤ ↑(2 * r) * B ^ 2 := by
    have hle : ∑ i : Fin (2 * r), ‖x i‖ ^ 2 ≤ ∑ i : Fin (2 * r), B ^ 2 :=
      Finset.sum_le_sum (fun i _ => hterm i)
    have hconst : ∑ i : Fin (2 * r), B ^ 2 = ↑(2 * r) * B ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hB : (0 : ℝ) ≤ B := by
    unfold B zz28
    positivity
  have hR : ‖x‖ ^ 2 ≤ (Real.sqrt (↑(2 * r)) * B) ^ 2 := by
    have : (Real.sqrt (↑(2 * r)) * B) ^ 2 = ↑(2 * r) * B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ↑(2 * r))]
    linarith
  exact le_of_sq_le_sq hR (mul_nonneg (Real.sqrt_nonneg _) hB)

lemma polytope_compact {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) :
    IsCompact {x : Space (2 * r) | ∀ i, inner ℝ (row r t i) x ≤ rhs r t i} := by
  haveI : ProperSpace (Space (2 * r)) := FiniteDimensional.proper ℝ _
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [show {x : Space (2 * r) | ∀ i, inner ℝ (row r t i) x ≤ rhs r t i} =
        ⋂ i, {x | inner ℝ (row r t i) x ≤ rhs r t i} by ext x; simp]
    refine isClosed_iInter ?_
    intro i
    exact isClosed_le (Continuous.inner continuous_const continuous_id) continuous_const
  · apply (Metric.isBounded_closedBall (x := (0 : Space (2 * r)))
      (r := Real.sqrt (↑(2 * r)) * zz28 t r)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_radius hr ht hx

lemma index_kind0 (i : ℕ) (hk : zz7 i = 0) (hi : 2 ≤ i) :
    i = 3 * zz6 i - 1 := by
  have h := Nat.div_add_mod (i - 2) 3
  unfold zz7 zz6 at *
  omega

lemma index_kind1 (i : ℕ) (hk : zz7 i = 1) (hi : 2 ≤ i) :
    i = 3 * zz6 i := by
  have h := Nat.div_add_mod (i - 2) 3
  unfold zz7 zz6 at *
  omega

lemma index_kind2 (i : ℕ) (hk : zz7 i = 2) (hi : 2 ≤ i) :
    i = 3 * zz6 i + 1 := by
  have h := Nat.div_add_mod (i - 2) 3
  unfold zz7 zz6 at *
  omega

lemma anchor_strict {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) :
    ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) (zz13 r t) < rhs r t i := by
  intro i
  set a := zz13 r t
  have ht0 : 0 < t := by linarith
  have hε : 0 < t⁻¹ := by positivity
  have hε1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have ht2 : (1 : ℝ) < t ^ 2 := by nlinarith
  have hcancel : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
  by_cases h0 : i.val = 0
  · have hinner : inner ℝ (row r t i) a = t⁻¹ := by
      rw [inner_headU t a i h0 ⟨0, by omega⟩ rfl, zz2, zz18 t 0 (by omega)]
    rw [hinner]
    have hrhs : rhs r t i = t ^ 2 := by simp [rhs, h0]
    linarith
  · by_cases h1 : i.val = 1
    · have hinner : inner ℝ (row r t i) a = t⁻¹ := by
        rw [inner_headV (by omega) t a i h1 ⟨1, by omega⟩ rfl, zz2,
          zz18 t 1 (by omega)]
      rw [hinner]
      have hrhs : rhs r t i = t := by simp [rhs, h0, h1]
      linarith
    · by_cases ht1 : i.val = 3 * r - 1
      · have hinner : inner ℝ (row r t i) a = -t⁻¹ := by
          rw [inner_tailU (by omega) t a i ht1 ⟨2 * r - 2, by omega⟩ rfl, zz2,
            zz18 t (2 * r - 2) (by omega)]
        rw [hinner]
        have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0, if_neg h1]
        linarith
      · by_cases ht2 : i.val = 3 * r
        · have hinner : inner ℝ (row r t i) a = -t⁻¹ := by
            rw [inner_tailV (by omega) t a i ht2 ⟨2 * r - 1, by omega⟩ rfl, zz2,
              zz18 t (2 * r - 1) (by omega)]
          rw [hinner]
          have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0, if_neg h1]
          linarith
        · have hj2 : zz6 i.val ≤ r - 1 :=
            levelIndex_le r i.val i.isLt h0 h1 ht1 ht2
          have hj1 : 1 ≤ zz6 i.val := levelIndex_pos i.val
          set j := zz6 i.val
          have hi2 : 2 ≤ i.val := by omega
          have hklt : zz7 i.val < 3 := by
            unfold zz7
            exact Nat.mod_lt _ (by decide)
          have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0, if_neg h1]
          rcases (show zz7 i.val = 0 ∨ zz7 i.val = 1 ∨ zz7 i.val = 2 by omega)
            with hk0 | hk1 | hk2
          · have hieq : i.val = 3 * j - 1 := by simpa [j] using index_kind0 i.val hk0 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            have hinner := inner_stepU hr t a j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, zz2 a ku, zz2 a kp, zz18 t (2 * j) (by omega),
              zz18 t (2 * j - 2) (by omega), hrhs]
            linarith
          · have hieq : i.val = 3 * j := by simpa [j] using index_kind1 i.val hk1 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := inner_stepV hr t a j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, zz2 a ku, zz2 a kp, zz18 t (2 * j) (by omega),
              zz18 t (2 * j - 1) (by omega), hrhs]
            linarith
          · have hieq : i.val = 3 * j + 1 := by simpa [j] using index_kind2 i.val hk2 hi2
            let kw : Fin (2 * r) := ⟨2 * j + 1, by omega⟩
            let ka : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            let kb : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := inner_stepW hr t a j hj1 hj2 i hieq kw ka kb rfl rfl rfl
            rw [hinner, zz2 a kw, zz2 a ka, zz2 a kb,
              zz18 t (2 * j + 1) (by omega), zz18 t (2 * j - 2) (by omega),
              zz18 t (2 * j - 1) (by omega), hrhs]
            set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j)
            have hexp : 0 < 1 - (1 / 2 : ℝ) ^ j := by
              have hpow : (1 / 2 : ℝ) ^ j ≤ 1 / 2 :=
                pow_le_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by omega : j ≠ 0)
              linarith
            have hcoeff : 1 < coeff := by simpa [coeff] using Real.one_lt_rpow ht hexp
            have : t⁻¹ - coeff * t⁻¹ - coeff * t⁻¹ < 0 := by
              have : t⁻¹ - coeff * t⁻¹ - coeff * t⁻¹ = t⁻¹ * (1 - 2 * coeff) := by ring
              rw [this]
              exact mul_neg_of_pos_of_neg hε (by linarith)
            linarith

lemma slack_le {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i)
    (i : Fin (3 * r + 1)) :
    zz3 r t x i ≤ t ^ 2 + ↑(2 * r) * t * zz28 t r := by
  have habs : |inner ℝ (row r t i) x| ≤ ↑(2 * r) * t * zz28 t r := by
    rw [inner_row]
    have h1 : |∑ k : Fin (2 * r), zz26 r t i.val k.val * x k| ≤
        ∑ k : Fin (2 * r), |zz26 r t i.val k.val * x k| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k : Fin (2 * r), |zz26 r t i.val k.val * x k| =
        ∑ k : Fin (2 * r), |zz26 r t i.val k.val| * |x k| := by
      simp [abs_mul]
    have h3 : ∑ k : Fin (2 * r), |zz26 r t i.val k.val| * |x k| ≤
        ∑ k : Fin (2 * r), t * zz28 t r := by
      apply Finset.sum_le_sum
      intro k _
      have hrow := rowFun_abs_le (r := r) (le_of_lt ht) i.val k.val
      have hxk : |x k| ≤ zz28 t r := by
        rw [zz2]
        exact coord_abs_le hr ht hx k.val k.isLt
      exact mul_le_mul hrow hxk (abs_nonneg _) (by linarith)
    have h4 : ∑ k : Fin (2 * r), t * zz28 t r = ↑(2 * r) * (t * zz28 t r) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hrhs : rhs r t i ≤ t ^ 2 := by
    simp only [rhs]
    split_ifs <;> nlinarith
  have hneg : -(inner ℝ (row r t i) x) ≤ |inner ℝ (row r t i) x| := neg_le_abs _
  unfold zz3
  linarith

def zz5 (r : ℕ) (t : ℝ) : Set (Space (2 * r)) :=
  strictRegion (row r t) (rhs r t)

def closedSet (r : ℕ) (t : ℝ) : Set (Space (2 * r)) :=
  {x | ∀ i : Fin (3 * r + 1), inner ℝ (row r t i) x ≤ rhs r t i}

lemma zz21 {r : ℕ} (t : ℝ) : zz5 r t ⊆ closedSet r t := by
  intro x hx i
  exact le_of_lt (hx i)

lemma strictSet_open {r : ℕ} (t : ℝ) : IsOpen (zz5 r t) := by
  have hset : zz5 r t =
      ⋂ i, {x : Space (2 * r) | inner ℝ (row r t i) x < rhs r t i} := by
    ext x
    simp [zz5, strictRegion]
  rw [hset]
  refine isOpen_iInter_of_finite ?_
  intro i
  exact isOpen_lt (Continuous.inner continuous_const continuous_id) continuous_const

lemma continuous_slack (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) :
    Continuous fun x : Space (2 * r) => zz3 r t x i := by
  unfold zz3
  exact continuous_const.sub (Continuous.inner continuous_const continuous_id)

def zz9 (r : ℕ) (t μ : ℝ) (x : Space (2 * r)) : ℝ :=
  inner ℝ (zz8 r) x - μ * ∑ i : Fin (3 * r + 1), log (zz3 r t x i)

lemma objective_nonneg {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : x ∈ closedSet r t) : 0 ≤ inner ℝ (zz8 r) x := by
  rw [inner_objective (by omega) t x]
  exact coord_nonneg hr (by linarith) hx 0 (by omega)

noncomputable def zz30 (r : ℕ) (t : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (3 * r + 1))).inf'
    Finset.univ_nonempty (fun i => zz3 r t (zz13 r t) i)

lemma anchorSlackMin_pos {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) :
    0 < zz30 r t := by
  rw [zz30, Finset.lt_inf'_iff]
  intro i _
  have h := anchor_strict hr ht i
  unfold zz3
  linarith

lemma anchorSlackMin_le {r : ℕ} (t : ℝ) (i : Fin (3 * r + 1)) :
    zz30 r t ≤ zz3 r t (zz13 r t) i := by
  unfold zz30
  exact Finset.inf'_le (fun i : Fin (3 * r + 1) => zz3 r t (zz13 r t) i)
    (Finset.mem_univ i)

def slackCap (r : ℕ) (t : ℝ) : ℝ :=
  t ^ 2 + ↑(2 * r) * t * zz28 t r

lemma slackCap_pos {t : ℝ} (ht : 1 < t) (r : ℕ) : 0 < slackCap r t := by
  unfold slackCap zz28
  positivity

lemma slack_le_cap {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : x ∈ closedSet r t) (i : Fin (3 * r + 1)) :
    zz3 r t x i ≤ slackCap r t := by
  simpa [slackCap] using slack_le hr ht hx i

noncomputable def zz11 (r : ℕ) (t μ : ℝ) : ℝ :=
  min (zz30 r t)
    (exp (-zz9 r t μ (zz13 r t) / μ -
      (↑(3 * r + 1) - 1) * log (slackCap r t) - 1))

lemma barrierDelta_pos {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (_hμ : 0 < μ) :
    0 < zz11 r t μ := by
  unfold zz11
  exact lt_min (anchorSlackMin_pos hr ht) (exp_pos _)

def safeSet (r : ℕ) (t μ : ℝ) : Set (Space (2 * r)) :=
  {x | ∀ i : Fin (3 * r + 1), zz11 r t μ ≤ zz3 r t x i}

lemma anchor_mem_safe {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    zz13 r t ∈ safeSet r t μ := by
  intro i
  exact le_trans (min_le_left _ _) (anchorSlackMin_le t i)

lemma safe_subset_strict {r : ℕ} {t μ : ℝ} (hδ : 0 < zz11 r t μ) :
    safeSet r t μ ⊆ zz5 r t := by
  intro x hx i
  have hpos : 0 < zz3 r t x i := lt_of_lt_of_le hδ (hx i)
  unfold zz3 at hpos
  linarith

lemma safe_subset_closed {r : ℕ} {t μ : ℝ} (hδ : 0 < zz11 r t μ) :
    safeSet r t μ ⊆ closedSet r t :=
  (safe_subset_strict hδ).trans (zz21 t)

lemma safeSet_closed {r : ℕ} (t μ : ℝ) : IsClosed (safeSet r t μ) := by
  rw [show safeSet r t μ = ⋂ i, {x | zz11 r t μ ≤ zz3 r t x i} by
    ext x; simp [safeSet]]
  refine isClosed_iInter ?_
  intro i
  exact isClosed_le continuous_const (continuous_slack r t i)

lemma safeSet_compact {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    IsCompact (safeSet r t μ) := by
  exact (polytope_compact hr ht).of_isClosed_subset (safeSet_closed t μ)
    (safe_subset_closed (barrierDelta_pos hr ht hμ))

lemma barrier_continuousOn_safe {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ}
    (hμ : 0 < μ) : ContinuousOn (zz9 r t μ) (safeSet r t μ) := by
  have hδ : 0 < zz11 r t μ := barrierDelta_pos hr ht hμ
  have hlog : ContinuousOn (fun x => ∑ i : Fin (3 * r + 1), log (zz3 r t x i))
      (safeSet r t μ) :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      ((continuous_slack r t i).continuousOn).log fun x hx =>
        (lt_of_lt_of_le hδ (hx i)).ne'
  unfold zz9
  exact (Continuous.inner continuous_const continuous_id).continuousOn.sub
    (continuousOn_const.mul hlog)

lemma exists_barrier_min {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    ∃ x : Space (2 * r), x ∈ zz5 r t ∧
      IsMinOn (fun y => inner ℝ (zz8 r) y -
        μ * ∑ i : Fin (3 * r + 1), log (rhs r t i - inner ℝ (row r t i) y))
        (zz5 r t) x := by
  have hδ : 0 < zz11 r t μ := barrierDelta_pos hr ht hμ
  have hK : (safeSet r t μ).Nonempty := ⟨zz13 r t, anchor_mem_safe hr ht hμ⟩
  obtain ⟨x, hxK, hxMin⟩ := (safeSet_compact hr ht hμ).exists_isMinOn hK
    (barrier_continuousOn_safe hr ht hμ)
  have hxS : x ∈ zz5 r t := safe_subset_strict hδ hxK
  rw [IsMinOn, IsMinFilter, Filter.Eventually, Filter.mem_principal] at hxMin
  have hanchor : zz9 r t μ x ≤ zz9 r t μ (zz13 r t) :=
    hxMin (anchor_mem_safe hr ht hμ)
  have hUpos : 0 < slackCap r t := slackCap_pos ht r
  have houtside : ∀ y ∈ zz5 r t, y ∉ safeSet r t μ →
      zz9 r t μ (zz13 r t) < zz9 r t μ y := by
    intro y hy hyK
    have hyC : y ∈ closedSet r t := zz21 t hy
    have hypos : ∀ i, 0 < zz3 r t y i := by
      intro i
      have hlt : inner ℝ (row r t i) y < rhs r t i := by simpa [zz5, strictRegion] using hy i
      unfold zz3
      linarith
    obtain ⟨j, hj⟩ : ∃ j : Fin (3 * r + 1), zz3 r t y j < zz11 r t μ := by
      by_contra hnone
      push_neg at hnone
      exact hyK hnone
    set nR : ℝ := ↑(3 * r + 1)
    set U := slackCap r t
    set Aexp : ℝ := log (zz3 r t y j) + (nR - 1) * log U
    have hlogj : log (zz3 r t y j) < log (zz11 r t μ) :=
      log_lt_log (hypos j) hj
    have hδle : zz11 r t μ ≤
        exp (-zz9 r t μ (zz13 r t) / μ - (nR - 1) * log U - 1) := by
      simpa [zz11, nR, U] using min_le_right (zz30 r t)
        (exp (-zz9 r t μ (zz13 r t) / μ - (↑(3 * r + 1) - 1) * log (slackCap r t) - 1))
    have hlogδ : log (zz11 r t μ) ≤
        -zz9 r t μ (zz13 r t) / μ - (nR - 1) * log U - 1 := by
      have hlogle := log_le_log hδ hδle
      simpa [log_exp] using hlogle
    have hrest : ∑ i ∈ Finset.univ.erase j, log (zz3 r t y i) ≤
        ∑ i ∈ Finset.univ.erase j, log U := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact log_le_log (hypos i) (slack_le_cap hr ht hyC i)
    have hcard : ↑((Finset.univ.erase j).card) = nR - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have hsub : (1 : ℕ) ≤ 3 * r + 1 := by omega
      rw [Nat.cast_sub hsub]
      simp [nR]
    have hconst : ∑ i ∈ Finset.univ.erase j, log U = (nR - 1) * log U := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => log (zz3 r t y i))
      (Finset.mem_univ j)
    have hsumle : ∑ i : Fin (3 * r + 1), log (zz3 r t y i) ≤ Aexp := by
      rw [← hsplit]
      have : ∑ i ∈ Finset.univ.erase j, log (zz3 r t y i) ≤ (nR - 1) * log U := by
        linarith
      simp [Aexp]
      linarith
    have hobj : 0 ≤ inner ℝ (zz8 r) y := objective_nonneg hr ht hyC
    have hlow : -μ * ∑ i : Fin (3 * r + 1), log (zz3 r t y i) ≤ zz9 r t μ y := by
      unfold zz9
      linarith
    have hmul : -μ * Aexp ≤ -μ * ∑ i : Fin (3 * r + 1), log (zz3 r t y i) :=
      mul_le_mul_of_nonpos_left hsumle (by linarith : -μ ≤ 0)
    have hAδ : Aexp < log (zz11 r t μ) + (nR - 1) * log U := by
      simp [Aexp]
      linarith
    have hstrict : -μ * (log (zz11 r t μ) + (nR - 1) * log U) < -μ * Aexp :=
      mul_lt_mul_of_neg_left hAδ (by linarith : -μ < 0)
    have hbound : zz9 r t μ (zz13 r t) + μ ≤
        -μ * (log (zz11 r t μ) + (nR - 1) * log U) := by
      have hlin : log (zz11 r t μ) + (nR - 1) * log U ≤
          -zz9 r t μ (zz13 r t) / μ - 1 := by
        linarith
      have hneg : -μ * (-zz9 r t μ (zz13 r t) / μ - 1) ≤
          -μ * (log (zz11 r t μ) + (nR - 1) * log U) :=
        mul_le_mul_of_nonpos_left hlin (by linarith : -μ ≤ 0)
      have hrewrite : -μ * (-zz9 r t μ (zz13 r t) / μ - 1) =
          zz9 r t μ (zz13 r t) + μ := by
        field_simp [hμ.ne']
        ring
      linarith
    linarith
  have hglob : IsMinOn (zz9 r t μ) (zz5 r t) x := by
    rw [IsMinOn, IsMinFilter, Filter.Eventually, Filter.mem_principal]
    intro y hy
    by_cases hyK : y ∈ safeSet r t μ
    · exact hxMin hyK
    · exact le_of_lt (hanchor.trans_lt (houtside y hy hyK))
  have hfun : zz9 r t μ = fun y => inner ℝ (zz8 r) y -
      μ * ∑ i : Fin (3 * r + 1), log (rhs r t i - inner ℝ (row r t i) y) := by
    ext y
    simp [zz9, zz3]
  rw [hfun] at hglob
  exact ⟨x, hxS, hglob⟩

lemma exists_barrier_point {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    ∃ x : Space (2 * r), x ∈ zz5 r t ∧ IsMinOn (zz9 r t μ) (zz5 r t) x := by
  obtain ⟨x, hx, hmin⟩ := exists_barrier_min hr ht hμ
  refine ⟨x, hx, ?_⟩
  have hfun : zz9 r t μ = fun y => inner ℝ (zz8 r) y -
      μ * ∑ i : Fin (3 * r + 1), log (rhs r t i - inner ℝ (row r t i) y) := by
    ext y
    simp [zz9, zz3]
  rw [hfun]
  exact hmin

lemma zz19 {r : ℕ} {t : ℝ} {x : Space (2 * r)} (hx : x ∈ zz5 r t)
    (i : Fin (3 * r + 1)) : 0 < zz3 r t x i := by
  have hlt : inner ℝ (row r t i) x < rhs r t i := by
    simpa [zz5, strictRegion] using hx i
  unfold zz3
  linarith

lemma stationarity {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ zz5 r t)
    (hmin : IsMinOn (zz9 r t μ) (zz5 r t) x) (v : Space (2 * r)) :
    inner ℝ (zz8 r) v +
      ∑ i : Fin (3 * r + 1), (μ / zz3 r t x i) * inner ℝ (row r t i) v = 0 := by
  have hloc : IsLocalMin (zz9 r t μ) x :=
    hmin.isLocalMin ((strictSet_open t).mem_nhds hx)
  let g : ℝ → Space (2 * r) := fun s => x + s • v
  have hg0 : g 0 = x := by simp [g, zero_smul]
  have hgcont : Continuous g :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hloc0 : IsLocalMin (zz9 r t μ) (g 0) := by simpa [hg0] using hloc
  have hgloc : IsLocalMin (zz9 r t μ ∘ g) 0 :=
    hloc0.comp_continuous hgcont.continuousAt
  have hpath : HasDerivAt g v 0 := by
    have hsmul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (hasDerivAt_const_add_iff x).2 hsmul
  have hobj : HasDerivAt (fun s => inner ℝ (zz8 r) (g s)) (inner ℝ (zz8 r) v) 0 := by
    have h := HasDerivAt.inner ℝ (hasDerivAt_const 0 (zz8 r)) hpath
    simp [inner_zero_left] at h
    exact h
  have hslack : ∀ i, HasDerivAt (fun s => zz3 r t (g s) i)
      (-inner ℝ (row r t i) v) 0 := by
    intro i
    have hc := hasDerivAt_const (0 : ℝ) (rhs r t i)
    have hi := HasDerivAt.inner ℝ (hasDerivAt_const 0 (row r t i)) hpath
    have hs := hc.sub hi
    simp [zz3, inner_zero_left] at hs
    exact hs
  have hpos : ∀ i, 0 < zz3 r t x i := fun i => zz19 hx i
  have hlog : ∀ i, HasDerivAt (fun s => log (zz3 r t (g s) i))
      ((-inner ℝ (row r t i) v) / zz3 r t x i) 0 := by
    intro i
    have hne : zz3 r t (g 0) i ≠ 0 := by
      rw [hg0]
      exact (hpos i).ne'
    have h := (hslack i).log hne
    rw [hg0] at h
    exact h
  have hsum : HasDerivAt (fun s => ∑ i : Fin (3 * r + 1), log (zz3 r t (g s) i))
      (∑ i : Fin (3 * r + 1), (-inner ℝ (row r t i) v) / zz3 r t x i) 0 :=
    HasDerivAt.fun_sum fun i _ => hlog i
  have hbar : HasDerivAt (fun s => zz9 r t μ (g s))
      (inner ℝ (zz8 r) v -
        μ * ∑ i : Fin (3 * r + 1), (-inner ℝ (row r t i) v) / zz3 r t x i) 0 := by
    unfold zz9
    exact hobj.sub (hsum.const_mul μ)
  have hzero := hgloc.hasDerivAt_eq_zero hbar
  have hrewrite : inner ℝ (zz8 r) v -
      μ * ∑ i : Fin (3 * r + 1), (-inner ℝ (row r t i) v) / zz3 r t x i =
      inner ℝ (zz8 r) v +
        ∑ i : Fin (3 * r + 1), (μ / zz3 r t x i) * inner ℝ (row r t i) v := by
    have hneg : ∑ i : Fin (3 * r + 1), (-inner ℝ (row r t i) v) / zz3 r t x i =
        -(∑ i : Fin (3 * r + 1), inner ℝ (row r t i) v / zz3 r t x i) := by
      simp [neg_div, Finset.sum_neg_distrib]
    rw [hneg]
    have h1 : inner ℝ (zz8 r) v -
        μ * -(∑ i : Fin (3 * r + 1), inner ℝ (row r t i) v / zz3 r t x i) =
        inner ℝ (zz8 r) v +
          μ * ∑ i : Fin (3 * r + 1), inner ℝ (row r t i) v / zz3 r t x i := by
      ring
    rw [h1, Finset.mul_sum]
    refine congrArg (fun s => inner ℝ (zz8 r) v + s) ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    field_simp [(hpos i).ne']
  linarith

lemma slack_zero (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) :
    zz3 r t 0 i = rhs r t i := by
  simp [zz3, inner_zero_right]

lemma rhs_nonneg {r : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : Fin (3 * r + 1)) : 0 ≤ rhs r t i := by
  simp only [rhs]
  split_ifs <;> nlinarith

lemma slack_ratio_sum {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ zz5 r t)
    (hmin : IsMinOn (zz9 r t μ) (zz5 r t) x) (z : Space (2 * r)) :
    ∑ i : Fin (3 * r + 1), zz3 r t z i / zz3 r t x i =
      ↑(3 * r + 1) + (inner ℝ (zz8 r) z - inner ℝ (zz8 r) x) / μ := by
  have hv := stationarity hr ht hμ hx hmin (z - x)
  have hpair : ∀ i, inner ℝ (row r t i) (z - x) =
      zz3 r t x i - zz3 r t z i := by
    intro i
    rw [inner_sub_right]
    unfold zz3
    ring
  rw [inner_sub_right] at hv
  simp only [hpair] at hv
  have hterm : ∀ i, (μ / zz3 r t x i) * (zz3 r t x i - zz3 r t z i) =
      μ - μ * zz3 r t z i / zz3 r t x i := by
    intro i
    field_simp [(zz19 hx i).ne']
  simp only [hterm] at hv
  have hsplit : ∑ i : Fin (3 * r + 1), (μ - μ * zz3 r t z i / zz3 r t x i) =
      ↑(3 * r + 1) * μ - μ * ∑ i : Fin (3 * r + 1), zz3 r t z i / zz3 r t x i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    ring
  rw [hsplit] at hv
  field_simp [hμ.ne'] at hv ⊢
  linarith

lemma minimizer_head {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ zz5 r t)
    (hmin : IsMinOn (zz9 r t μ) (zz5 r t) x) :
    zz1 x 0 ≤ ↑(3 * r + 1) * μ := by
  have hsum := slack_ratio_sum hr ht hμ hx hmin 0
  have hnn : 0 ≤ ∑ i : Fin (3 * r + 1), zz3 r t 0 i / zz3 r t x i := by
    refine Finset.sum_nonneg ?_
    intro i _
    rw [slack_zero]
    exact div_nonneg (rhs_nonneg (by linarith) i) (le_of_lt (zz19 hx i))
  rw [inner_zero_right, inner_objective (by omega) t x] at hsum
  rw [hsum, zero_sub, neg_div] at hnn
  exact (div_le_iff₀ hμ).mp (by linarith)

def zz17 (n j : ℕ) : ℝ := (n : ℝ) * (2 : ℝ) ^ j

lemma cBound_zero (n : ℕ) : zz17 n 0 = (n : ℝ) := by
  simp [zz17]

lemma cBound_succ (n j : ℕ) : zz17 n (j + 1) = 2 * zz17 n j := by
  unfold zz17
  rw [pow_succ]
  ring

lemma cBound_nonneg (n j : ℕ) : 0 ≤ zz17 n j := by
  unfold zz17
  positivity

lemma rpow_mul_rpow {t : ℝ} (ht : 0 < t) (e : ℝ) : t * t ^ e = t ^ (1 + e) := by
  calc
    t * t ^ e = t ^ (1 : ℝ) * t ^ e := by rw [Real.rpow_one]
    _ = t ^ ((1 : ℝ) + e) := by rw [← Real.rpow_add ht]

lemma path_coord_bound {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {lam : ℝ}
    (_h0 : 0 ≤ lam) (_h2 : lam ≤ 2) {x : Space (2 * r)} (hx : x ∈ zz5 r t)
    (hmin : IsMinOn (zz9 r t (t ^ lam)) (zz5 r t) x) :
    ∀ j, j ≤ r - 1 →
      zz1 x (2 * j) ≤ zz17 (3 * r + 1) j * t ^ (uExp lam j) ∧
        zz1 x (2 * j + 1) ≤ zz17 (3 * r + 1) j * t ^ (vExp lam j) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hμ : 0 < t ^ lam := Real.rpow_pos_of_pos ht0 lam
  have hclosed : ∀ i, inner ℝ (row r t i) x ≤ rhs r t i := fun i => le_of_lt (hx i)
  have hnn : ∀ e : ℝ, 0 ≤ t ^ e := fun e => Real.rpow_nonneg (le_of_lt ht0) e
  intro j
  induction j with
  | zero =>
      intro _
      constructor
      · have hhead := minimizer_head hr ht hμ hx hmin
        simpa [cBound_zero, uExp_zero] using hhead
      · have hv := feas_headV hclosed (by omega)
        have hn : (1 : ℝ) ≤ ↑(3 * r + 1) := by
          exact_mod_cast (show (1 : ℕ) ≤ 3 * r + 1 by omega)
        rw [cBound_zero, vExp_zero, Real.rpow_one]
        calc
          zz1 x 1 ≤ t := hv
          _ = 1 * t := by ring
          _ ≤ ↑(3 * r + 1) * t := mul_le_mul_of_nonneg_right hn (le_of_lt ht0)
  | succ j ih =>
      intro hj
      have ihj := ih (by omega)
      set n : ℕ := 3 * r + 1
      have hCu := feas_stepU hr hclosed (j + 1) (by omega) (by omega)
      have hCv := feas_stepV hr hclosed (j + 1) (by omega) (by omega)
      have hCw := feas_stepW hr hclosed (j + 1) (by omega) (by omega)
      have hidxU : 2 * (j + 1) - 2 = 2 * j := by omega
      have hidxV : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have hu_from_u : zz1 x (2 * (j + 1)) ≤ t * zz1 x (2 * j) := by
        simpa [hidxU] using hCu
      have hu_from_v : zz1 x (2 * (j + 1)) ≤ t * zz1 x (2 * j + 1) := by
        simpa [hidxV] using hCv
      have hw : zz1 x (2 * (j + 1) + 1) ≤
          t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
            (zz1 x (2 * j) + zz1 x (2 * j + 1)) := by
        simpa [hidxU, hidxV] using hCw
      have hC : 0 ≤ zz17 n j := cBound_nonneg n j
      constructor
      · rcases le_total (uExp lam j) (vExp lam j) with hle | hle
        · have hmin_eq : min (uExp lam j) (vExp lam j) = uExp lam j := min_eq_left hle
          have hstep : zz1 x (2 * (j + 1)) ≤ zz17 n j * t ^ (uExp lam (j + 1)) := by
            calc
              zz1 x (2 * (j + 1)) ≤ t * zz1 x (2 * j) := hu_from_u
              _ ≤ t * (zz17 n j * t ^ (uExp lam j)) :=
                  mul_le_mul_of_nonneg_left ihj.1 (le_of_lt ht0)
              _ = zz17 n j * (t * t ^ (uExp lam j)) := by ring
              _ = zz17 n j * t ^ (1 + uExp lam j) := by rw [rpow_mul_rpow ht0]
              _ = zz17 n j * t ^ (uExp lam (j + 1)) := by rw [uExp_succ, hmin_eq]
          calc
            zz1 x (2 * (j + 1)) ≤ zz17 n j * t ^ (uExp lam (j + 1)) := hstep
            _ ≤ (2 * zz17 n j) * t ^ (uExp lam (j + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith [hC]) (hnn _)
            _ = zz17 n (j + 1) * t ^ (uExp lam (j + 1)) := by rw [← cBound_succ]
        · have hmin_eq : min (uExp lam j) (vExp lam j) = vExp lam j := min_eq_right hle
          have hstep : zz1 x (2 * (j + 1)) ≤ zz17 n j * t ^ (uExp lam (j + 1)) := by
            calc
              zz1 x (2 * (j + 1)) ≤ t * zz1 x (2 * j + 1) := hu_from_v
              _ ≤ t * (zz17 n j * t ^ (vExp lam j)) :=
                  mul_le_mul_of_nonneg_left ihj.2 (le_of_lt ht0)
              _ = zz17 n j * (t * t ^ (vExp lam j)) := by ring
              _ = zz17 n j * t ^ (1 + vExp lam j) := by rw [rpow_mul_rpow ht0]
              _ = zz17 n j * t ^ (uExp lam (j + 1)) := by rw [uExp_succ, hmin_eq]
          calc
            zz1 x (2 * (j + 1)) ≤ zz17 n j * t ^ (uExp lam (j + 1)) := hstep
            _ ≤ (2 * zz17 n j) * t ^ (uExp lam (j + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith [hC]) (hnn _)
            _ = zz17 n (j + 1) * t ^ (uExp lam (j + 1)) := by rw [← cBound_succ]
      · have htu : t ^ (uExp lam j) ≤ t ^ (max (uExp lam j) (vExp lam j)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)
        have htv : t ^ (vExp lam j) ≤ t ^ (max (uExp lam j) (vExp lam j)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right _ _)
        have hu' : zz1 x (2 * j) ≤ zz17 n j * t ^ (max (uExp lam j) (vExp lam j)) :=
          le_trans ihj.1 (mul_le_mul_of_nonneg_left htu hC)
        have hv' : zz1 x (2 * j + 1) ≤
            zz17 n j * t ^ (max (uExp lam j) (vExp lam j)) :=
          le_trans ihj.2 (mul_le_mul_of_nonneg_left htv hC)
        have hsum : zz1 x (2 * j) + zz1 x (2 * j + 1) ≤
            2 * zz17 n j * t ^ (max (uExp lam j) (vExp lam j)) := by linarith
        have hcoeff : 0 ≤ t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) := hnn _
        calc
          zz1 x (2 * (j + 1) + 1) ≤
              t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
                (zz1 x (2 * j) + zz1 x (2 * j + 1)) := hw
          _ ≤ t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
                (2 * zz17 n j * t ^ (max (uExp lam j) (vExp lam j))) :=
              mul_le_mul_of_nonneg_left hsum hcoeff
          _ = 2 * zz17 n j *
                (t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) * t ^ (max (uExp lam j) (vExp lam j))) := by ring
          _ = 2 * zz17 n j * t ^ ((1 - (1 / 2 : ℝ) ^ (j + 1)) +
                max (uExp lam j) (vExp lam j)) := by rw [← Real.rpow_add ht0]
          _ = zz17 n (j + 1) * t ^ (vExp lam (j + 1)) := by rw [cBound_succ, vExp_succ]

def zz12 (t lam : ℝ) (k : ℕ) : ℝ :=
  if Even k then
    (1 / 2 : ℝ) ^ (k / 2 + 1) * t ^ (uExp lam (k / 2))
  else
    (1 / 2 : ℝ) ^ (k / 2 + 1) * t ^ (vExp lam (k / 2))

lemma tilde_even (t lam : ℝ) (j : ℕ) :
    zz12 t lam (2 * j) = (1 / 2 : ℝ) ^ (j + 1) * t ^ (uExp lam j) := by
  have hE : Even (2 * j) := ⟨j, Nat.two_mul j⟩
  rw [zz12, if_pos hE]
  have hdiv : 2 * j / 2 = j := by omega
  rw [hdiv]

lemma tilde_odd (t lam : ℝ) (j : ℕ) :
    zz12 t lam (2 * j + 1) = (1 / 2 : ℝ) ^ (j + 1) * t ^ (vExp lam j) := by
  have hO : ¬ Even (2 * j + 1) := by
    intro h
    rcases h with ⟨m, hm⟩
    omega
  rw [zz12, if_neg hO]
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [hdiv]

lemma tilde_coord_pos {t lam : ℝ} (ht : 0 < t) (k : ℕ) : 0 < zz12 t lam k := by
  unfold zz12
  split_ifs
  · exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) (Real.rpow_pos_of_pos ht _)
  · exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) (Real.rpow_pos_of_pos ht _)

lemma tilde_head_u_lt {t lam : ℝ} (ht : 1 < t) (h2 : lam ≤ 2) :
    zz12 t lam 0 < t ^ 2 := by
  have hzero : (0 : ℕ) = 2 * 0 := by omega
  rw [hzero, tilde_even, uExp_zero, pow_one]
  have ht0 : 0 < t := by linarith
  have hle : t ^ lam ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) h2
  have heq : t ^ (2 : ℝ) = t ^ 2 := by
    have hcast : (2 : ℝ) = ↑(2 : ℕ) := by norm_num
    rw [hcast, Real.rpow_natCast]
  calc
    (1 / 2) * t ^ lam ≤ (1 / 2) * t ^ (2 : ℝ) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ < 1 * t ^ (2 : ℝ) :=
      mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) (Real.rpow_pos_of_pos ht0 _)
    _ = t ^ 2 := by rw [heq]; ring

lemma tilde_head_v_lt {t lam : ℝ} (ht : 1 < t) : zz12 t lam 1 < t := by
  have hone : (1 : ℕ) = 2 * 0 + 1 := by omega
  rw [hone, tilde_odd, vExp_zero, pow_one, Real.rpow_one]
  have ht0 : 0 < t := by linarith
  linarith

lemma tilde_step_u_lt {t lam : ℝ} (ht : 1 < t) (j : ℕ) (hj : 1 ≤ j) :
    zz12 t lam (2 * j) < t * zz12 t lam (2 * j - 2) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hjm : 2 * j - 2 = 2 * (j - 1) := by omega
  have hsucc : (j - 1) + 1 = j := by omega
  rw [hjm]
  rw [tilde_even t lam j, tilde_even t lam (j - 1), hsucc]
  have hchild : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]
    ring
  have hu : uExp lam j ≤ 1 + uExp lam (j - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [uExp_succ]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    linarith [min_le_left (uExp lam i) (vExp lam i)]
  have hrpow : t ^ (uExp lam j) ≤ t ^ (1 + uExp lam (j - 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hu
  have hpos : 0 < (1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1)) :=
    mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos ht0 _)
  calc
    (1 / 2 : ℝ) ^ (j + 1) * t ^ (uExp lam j)
        = (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam j)) := by rw [hchild]; ring
    _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (1 + uExp lam (j - 1))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (pow_nonneg (by norm_num) _)) (by norm_num)
    _ = (1 / 2) * (t * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1)))) := by
          rw [← rpow_mul_rpow ht0]
          ring
    _ < 1 * (t * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1)))) :=
          mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) (mul_pos ht0 hpos)
    _ = t * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1))) := by ring

lemma tilde_step_v_lt {t lam : ℝ} (ht : 1 < t) (j : ℕ) (hj : 1 ≤ j) :
    zz12 t lam (2 * j) < t * zz12 t lam (2 * j - 1) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hjm : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
  have hsucc : (j - 1) + 1 = j := by omega
  rw [hjm, tilde_even t lam j, tilde_odd t lam (j - 1), hsucc]
  have hchild : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]
    ring
  have hv : uExp lam j ≤ 1 + vExp lam (j - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [uExp_succ]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    linarith [min_le_right (uExp lam i) (vExp lam i)]
  have hrpow : t ^ (uExp lam j) ≤ t ^ (1 + vExp lam (j - 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hv
  have hpos : 0 < (1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1)) :=
    mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos ht0 _)
  calc
    (1 / 2 : ℝ) ^ (j + 1) * t ^ (uExp lam j)
        = (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam j)) := by rw [hchild]; ring
    _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (1 + vExp lam (j - 1))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (pow_nonneg (by norm_num) _)) (by norm_num)
    _ = (1 / 2) * (t * ((1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1)))) := by
          rw [← rpow_mul_rpow ht0]
          ring
    _ < 1 * (t * ((1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1)))) :=
          mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) (mul_pos ht0 hpos)
    _ = t * ((1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1))) := by ring

lemma tilde_step_w_lt {t lam : ℝ} (ht : 1 < t) (j : ℕ) (hj : 1 ≤ j) :
    zz12 t lam (2 * j + 1) <
      t ^ (1 - (1 / 2 : ℝ) ^ j) *
        (zz12 t lam (2 * j - 2) + zz12 t lam (2 * j - 1)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hju : 2 * j - 2 = 2 * (j - 1) := by omega
  have hjv : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
  have hsucc : (j - 1) + 1 = j := by omega
  rw [tilde_odd t lam j, hju, hjv, tilde_even t lam (j - 1), tilde_odd t lam (j - 1), hsucc]
  set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j)
  have hv : vExp lam j = (1 - (1 / 2 : ℝ) ^ j) + max (uExp lam (j - 1)) (vExp lam (j - 1)) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [vExp_succ]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
  have hsplit : t ^ (vExp lam j) =
      coeff * t ^ (max (uExp lam (j - 1)) (vExp lam (j - 1))) := by
    rw [hv]
    exact Real.rpow_add ht0 _ _
  have hchild : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]
    ring
  have hmaxu : t ^ (max (uExp lam (j - 1)) (vExp lam (j - 1))) ≤
      t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1)) := by
    rcases le_total (uExp lam (j - 1)) (vExp lam (j - 1)) with hle | hle
    · rw [max_eq_right hle]
      have : 0 ≤ t ^ (uExp lam (j - 1)) := Real.rpow_nonneg (le_of_lt ht0) _
      linarith
    · rw [max_eq_left hle]
      have : 0 ≤ t ^ (vExp lam (j - 1)) := Real.rpow_nonneg (le_of_lt ht0) _
      linarith
  have hpos : 0 < coeff * ((1 / 2 : ℝ) ^ j *
      (t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1)))) := by
    refine mul_pos (Real.rpow_pos_of_pos ht0 _) ?_
    refine mul_pos (pow_pos (by norm_num) _) ?_
    exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (le_of_lt ht0) _)
      (Real.rpow_pos_of_pos ht0 _)
  calc
    (1 / 2 : ℝ) ^ (j + 1) * t ^ (vExp lam j)
        = (1 / 2) * (1 / 2 : ℝ) ^ j *
            (coeff * t ^ (max (uExp lam (j - 1)) (vExp lam (j - 1)))) := by
          rw [hchild, hsplit]
    _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ j *
          (coeff * (t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hmaxu (Real.rpow_nonneg (le_of_lt ht0) _)
    _ = (1 / 2) * (coeff * ((1 / 2 : ℝ) ^ j *
          (t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1))))) := by ring
    _ < 1 * (coeff * ((1 / 2 : ℝ) ^ j *
          (t ^ (uExp lam (j - 1)) + t ^ (vExp lam (j - 1))))) :=
          mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) hpos
    _ = coeff * ((1 / 2 : ℝ) ^ j * t ^ (uExp lam (j - 1)) +
          (1 / 2 : ℝ) ^ j * t ^ (vExp lam (j - 1))) := by ring

def zz16 (r : ℕ) (t lam : ℝ) : Space (2 * r) :=
  WithLp.toLp 2 (fun k : Fin (2 * r) => zz12 t lam k.val)

lemma zz24 {r : ℕ} (t lam : ℝ) (k : ℕ) (hk : k < 2 * r) :
    zz1 (zz16 r t lam) k = zz12 t lam k := by
  rw [zz29 _ _ hk]
  simp [zz16]

lemma tilde_strict {r : ℕ} (hr : 2 ≤ r) {t lam : ℝ} (ht : 1 < t) (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    zz16 r t lam ∈ zz5 r t := by
  intro i
  set z := zz16 r t lam
  have ht0 : 0 < t := by linarith
  by_cases h0i : i.val = 0
  · have hinner : inner ℝ (row r t i) z = zz12 t lam 0 := by
      rw [inner_headU t z i h0i ⟨0, by omega⟩ rfl, zz2, zz24 t lam 0 (by omega)]
    rw [hinner]
    have hrhs : rhs r t i = t ^ 2 := by simp [rhs, h0i]
    linarith [tilde_head_u_lt (lam := lam) ht h2]
  · by_cases h1i : i.val = 1
    · have hinner : inner ℝ (row r t i) z = zz12 t lam 1 := by
        rw [inner_headV (by omega) t z i h1i ⟨1, by omega⟩ rfl, zz2,
          zz24 t lam 1 (by omega)]
      rw [hinner]
      have hrhs : rhs r t i = t := by simp [rhs, h0i, h1i]
      linarith [tilde_head_v_lt (lam := lam) ht]
    · by_cases htU : i.val = 3 * r - 1
      · have hinner : inner ℝ (row r t i) z = -zz12 t lam (2 * r - 2) := by
          rw [inner_tailU (by omega) t z i htU ⟨2 * r - 2, by omega⟩ rfl, zz2,
            zz24 t lam (2 * r - 2) (by omega)]
        rw [hinner]
        have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0i, if_neg h1i]
        have hpos := tilde_coord_pos (lam := lam) ht0 (2 * r - 2)
        linarith
      · by_cases htV : i.val = 3 * r
        · have hinner : inner ℝ (row r t i) z = -zz12 t lam (2 * r - 1) := by
            rw [inner_tailV (by omega) t z i htV ⟨2 * r - 1, by omega⟩ rfl, zz2,
              zz24 t lam (2 * r - 1) (by omega)]
          rw [hinner]
          have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0i, if_neg h1i]
          have hpos := tilde_coord_pos (lam := lam) ht0 (2 * r - 1)
          linarith
        · have hj2 : zz6 i.val ≤ r - 1 := levelIndex_le r i.val i.isLt h0i h1i htU htV
          have hj1 : 1 ≤ zz6 i.val := levelIndex_pos i.val
          set j := zz6 i.val
          have hi2 : 2 ≤ i.val := by omega
          have hrhs : rhs r t i = 0 := by simp only [rhs, if_neg h0i, if_neg h1i]
          rcases (show zz7 i.val = 0 ∨ zz7 i.val = 1 ∨ zz7 i.val = 2 by
              have : zz7 i.val < 3 := by
                unfold zz7
                exact Nat.mod_lt _ (by decide)
              omega) with hk0 | hk1 | hk2
          · have hieq : i.val = 3 * j - 1 := by simpa [j] using index_kind0 i.val hk0 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            have hinner := inner_stepU hr t z j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, zz2 z ku, zz2 z kp, zz24 t lam (2 * j) (by omega),
              zz24 t lam (2 * j - 2) (by omega), hrhs]
            have hstep := tilde_step_u_lt (lam := lam) ht j hj1
            linarith
          · have hieq : i.val = 3 * j := by simpa [j] using index_kind1 i.val hk1 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := inner_stepV hr t z j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, zz2 z ku, zz2 z kp, zz24 t lam (2 * j) (by omega),
              zz24 t lam (2 * j - 1) (by omega), hrhs]
            have hstep := tilde_step_v_lt (lam := lam) ht j hj1
            linarith
          · have hieq : i.val = 3 * j + 1 := by simpa [j] using index_kind2 i.val hk2 hi2
            let kw : Fin (2 * r) := ⟨2 * j + 1, by omega⟩
            let ka : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            let kb : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := inner_stepW hr t z j hj1 hj2 i hieq kw ka kb rfl rfl rfl
            rw [hinner, zz2 z kw, zz2 z ka, zz2 z kb,
              zz24 t lam (2 * j + 1) (by omega), zz24 t lam (2 * j - 2) (by omega),
              zz24 t lam (2 * j - 1) (by omega), hrhs]
            have hstep := tilde_step_w_lt (lam := lam) ht j hj1
            linarith

lemma zz23 {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r))
    (i : Fin (3 * r + 1)) (hi : i.val = 3 * r - 1 ∨ i.val = 3 * r)
    (k : Fin (2 * r)) (hk : k.val = 2 * r - 2 ∨ k.val = 2 * r - 1)
    (hpair : i.val = 3 * r - 1 ∧ k.val = 2 * r - 2 ∨ i.val = 3 * r ∧ k.val = 2 * r - 1) :
    zz3 r t x i = zz1 x k.val := by
  rcases hpair with hU | hV
  · unfold zz3
    rw [inner_tailU hr t x i hU.1 k hU.2, zz2 x k]
    have hrhs : rhs r t i = 0 := by
      have hi0 : i.val ≠ 0 := by omega
      have hi1 : i.val ≠ 1 := by omega
      simp only [rhs, if_neg hi0, if_neg hi1]
    rw [hrhs]
    ring
  · unfold zz3
    rw [inner_tailV hr t x i hV.1 k hV.2, zz2 x k]
    have hrhs : rhs r t i = 0 := by
      have hi0 : i.val ≠ 0 := by omega
      have hi1 : i.val ≠ 1 := by omega
      simp only [rhs, if_neg hi0, if_neg hi1]
    rw [hrhs]
    ring

def zz4 (r s : ℕ) : ℕ := if Even s then 2 * r - 1 else 2 * r - 2

def zz10 (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ (r - 1)

def zz15 (r s : ℕ) : ℝ := ↑(r - 1) + ((s : ℝ) + 1) * zz10 r

def zz25 (r : ℕ) : ℝ := ↑(3 * r + 1) * (2 : ℝ) ^ r

def floorL (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1)

lemma domExp_sub (r s : ℕ) :
    zz15 r s - zz10 r = ↑(r - 1) + (s : ℝ) * zz10 r := by
  unfold zz15 zz10
  ring

lemma domExp_succ (r τ : ℕ) (hτ : 1 ≤ τ) :
    zz15 r τ = zz15 r (τ - 1) + zz10 r := by
  unfold zz15
  have hcast : (τ : ℝ) = ↑(τ - 1) + 1 := by
    rw [Nat.cast_sub hτ]
    ring
  rw [hcast]
  ring

lemma two_mul_sub_two (r : ℕ) (hr : 1 ≤ r) : 2 * (r - 1) = 2 * r - 2 := by
  have h : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have hadd : 2 * (r - 1) + 2 = 2 * r := by
    calc
      2 * (r - 1) + 2 = 2 * (r - 1) + 2 * 1 := by omega
      _ = 2 * ((r - 1) + 1) := by rw [← Nat.mul_add]
      _ = 2 * r := by rw [h]
  exact Nat.eq_sub_of_add_eq hadd

lemma domExp_spec (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    (if Even s then vExp (zz20 r s) (r - 1) else uExp (zz20 r s) (r - 1)) = zz15 r s := by
  have h := dom_exponents r s hr hs
  unfold zz15 zz10
  by_cases hE : Even s
  · rw [if_pos hE, h.2, if_pos hE]
    ring
  · rw [if_neg hE, h.1, if_neg hE]
    ring

lemma sibExp_spec (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    (if Even s then uExp (zz20 r s) (r - 1) else vExp (zz20 r s) (r - 1)) =
      zz15 r s - zz10 r := by
  have h := dom_exponents r s hr hs
  rw [domExp_sub]
  unfold zz10
  by_cases hE : Even s
  · rw [if_pos hE, h.1, if_pos hE]
    ring
  · rw [if_neg hE, h.2, if_neg hE]
    ring

lemma early_le_dom (r s j : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hj : j ≤ r - 2) :
    uExp (zz20 r s) j ≤ zz15 r s - zz10 r ∧
      vExp (zz20 r s) j ≤ zz15 r s - zz10 r := by
  rw [domExp_sub]
  unfold zz10
  exact early_exp_le r s j hr hs hj

lemma domCoord_succ_ne (r τ : ℕ) (hr : 1 ≤ r) :
    zz4 r τ ≠ zz4 r (τ + 1) := by
  unfold zz4
  by_cases h : Even τ
  · have h' : ¬ Even (τ + 1) := by
      intro hE
      rcases h with ⟨a, ha⟩
      rcases hE with ⟨b, hb⟩
      omega
    rw [if_pos h, if_neg h']
    omega
  · have hO : Odd τ := Nat.not_even_iff_odd.mp h
    rcases hO with ⟨k, hk⟩
    have h' : Even (τ + 1) := ⟨k + 1, by rw [hk]; omega⟩
    rw [if_neg h, if_pos h']
    omega

lemma domCoord_pred_ne (r τ : ℕ) (hr : 1 ≤ r) (hτ : 1 ≤ τ) :
    zz4 r (τ - 1) ≠ zz4 r τ := by
  have h := domCoord_succ_ne r (τ - 1) hr
  simpa [Nat.sub_add_cancel hτ] using h

lemma coord_exp_le (r s k : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hk : k < 2 * r) :
    (if Even k then uExp (zz20 r s) (k / 2) else vExp (zz20 r s) (k / 2)) ≤
      (if k = zz4 r s then zz15 r s else zz15 r s - zz10 r) := by
  by_cases hE : Even k
  · rcases hE with ⟨q, hq⟩
    have hkq : k = 2 * q := by rw [hq, Nat.two_mul]
    have hdiv : k / 2 = q := by omega
    rw [if_pos ⟨q, hq⟩, hdiv]
    by_cases hqL : q ≤ r - 2
    · have hne : k ≠ zz4 r s := by
        intro hkD
        rw [hkq] at hkD
        unfold zz4 at hkD
        by_cases hsE : Even s
        · rw [if_pos hsE] at hkD
          omega
        · rw [if_neg hsE] at hkD
          omega
      rw [if_neg hne]
      exact (early_le_dom r s q hr hs hqL).1
    · have hqE : q = r - 1 := by omega
      by_cases hsE : Even s
      · have hne : k ≠ zz4 r s := by
          rw [hkq, hqE]
          unfold zz4
          rw [if_pos hsE]
          omega
        rw [if_neg hne, hqE]
        have hsib := sibExp_spec r s hr hs
        rw [if_pos hsE] at hsib
        exact le_of_eq hsib
      · have heq : k = zz4 r s := by
          rw [hkq, hqE]
          unfold zz4
          rw [if_neg hsE]
          exact two_mul_sub_two r (by omega)
        rw [if_pos heq, hqE]
        have hd := domExp_spec r s hr hs
        rw [if_neg hsE] at hd
        exact le_of_eq hd
  · have hO : Odd k := Nat.not_even_iff_odd.mp hE
    rcases hO with ⟨q, hq⟩
    have hdiv : k / 2 = q := by omega
    rw [if_neg hE, hdiv]
    by_cases hqL : q ≤ r - 2
    · have hne : k ≠ zz4 r s := by
        intro hkD
        rw [hq] at hkD
        unfold zz4 at hkD
        by_cases hsE : Even s
        · rw [if_pos hsE] at hkD
          omega
        · rw [if_neg hsE] at hkD
          omega
      rw [if_neg hne]
      exact (early_le_dom r s q hr hs hqL).2
    · have hqE : q = r - 1 := by omega
      by_cases hsE : Even s
      · have heq : k = zz4 r s := by
          rw [hq, hqE]
          unfold zz4
          rw [if_pos hsE]
          omega
        rw [if_pos heq, hqE]
        have hd := domExp_spec r s hr hs
        rw [if_pos hsE] at hd
        exact le_of_eq hd
      · have hne : k ≠ zz4 r s := by
          rw [hq, hqE]
          unfold zz4
          rw [if_neg hsE]
          omega
        rw [if_neg hne, hqE]
        have hsib := sibExp_spec r s hr hs
        rw [if_neg hsE] at hsib
        exact le_of_eq hsib

lemma cBound_le_width (r j : ℕ) (hj : j ≤ r) : zz17 (3 * r + 1) j ≤ zz25 r := by
  unfold zz17 zz25
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
    (Nat.cast_nonneg _)

lemma zz35 {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t) {s k : ℕ}
    (hs : s ≤ 2 ^ (r - 1)) (hk : k < 2 * r) {x : Space (2 * r)} (hx : x ∈ zz5 r t)
    (hmin : IsMinOn (zz9 r t (t ^ zz20 r s)) (zz5 r t) x) :
    zz1 x k ≤ zz25 r *
      t ^ (if k = zz4 r s then zz15 r s else zz15 r s - zz10 r) := by
  have hmem := lamOf_mem r s hs (by omega)
  have hexp := coord_exp_le r s k hr hs hk
  let j := k / 2
  have hj : j ≤ r - 1 := by omega
  have hb := path_coord_bound (by omega) ht hmem.1 hmem.2 hx hmin j hj
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hC := cBound_le_width r j (by omega)
  have hnn : 0 ≤ t ^ (if k = zz4 r s then zz15 r s else zz15 r s - zz10 r) :=
    Real.rpow_nonneg (by linarith) _
  by_cases hE : Even k
  · rcases hE with ⟨q, hq⟩
    have hkq : k = 2 * q := by rw [hq, Nat.two_mul]
    have hqj : q = j := by simp [j, hkq]
    have hkj : k = 2 * j := by rw [hkq, hqj]
    have hbound := hb.1
    rw [← hkj] at hbound
    have hexp' : uExp (zz20 r s) j ≤
        if k = zz4 r s then zz15 r s else zz15 r s - zz10 r := by
      rw [if_pos (show Even k from ⟨q, hq⟩)] at hexp
      have hdiv : k / 2 = j := by rw [hkj]; omega
      simpa [hdiv] using hexp
    calc
      zz1 x k ≤ zz17 (3 * r + 1) j * t ^ (uExp (zz20 r s) j) := hbound
      _ ≤ zz25 r * t ^ (uExp (zz20 r s) j) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)
      _ ≤ zz25 r * t ^ (if k = zz4 r s then zz15 r s else zz15 r s - zz10 r) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp')
            (by unfold zz25; positivity)
  · have hO : Odd k := Nat.not_even_iff_odd.mp hE
    rcases hO with ⟨q, hq⟩
    have hqj : q = j := by simp [j, hq]; omega
    have hkj : k = 2 * j + 1 := by rw [hq, hqj]
    have hbound := hb.2
    rw [← hkj] at hbound
    have hexp' : vExp (zz20 r s) j ≤
        if k = zz4 r s then zz15 r s else zz15 r s - zz10 r := by
      simpa [hE, j, hq] using hexp
    calc
      zz1 x k ≤ zz17 (3 * r + 1) j * t ^ (vExp (zz20 r s) j) := hbound
      _ ≤ zz25 r * t ^ (vExp (zz20 r s) j) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)
      _ ≤ zz25 r * t ^ (if k = zz4 r s then zz15 r s else zz15 r s - zz10 r) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp')
            (by unfold zz25; positivity)

lemma coord_le_dom_scale {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t) {s k : ℕ}
    (hs : s ≤ 2 ^ (r - 1)) (hk : k < 2 * r) {x : Space (2 * r)} (hx : x ∈ zz5 r t)
    (hmin : IsMinOn (zz9 r t (t ^ zz20 r s)) (zz5 r t) x) :
    zz1 x k ≤ zz25 r * t ^ (zz15 r s) := by
  have h := zz35 hr ht hs hk hx hmin
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hδ : 0 ≤ zz10 r := by unfold zz10; positivity
  have hexp : (if k = zz4 r s then zz15 r s else zz15 r s - zz10 r) ≤ zz15 r s := by
    split_ifs <;> linarith
  exact le_trans h (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp)
    (by unfold zz25; positivity))

lemma tilde_objective {r : ℕ} (hr : 1 ≤ r) (t lam : ℝ) :
    inner ℝ (zz8 r) (zz16 r t lam) = (1 / 2) * t ^ lam := by
  rw [inner_objective hr t, zz24 t lam 0 (by omega)]
  have hE : Even (0 : ℕ) := ⟨0, by omega⟩
  rw [zz12, if_pos hE]
  have hdiv : (0 : ℕ) / 2 = 0 := by omega
  rw [hdiv, uExp_zero, pow_one]

lemma slack_ratio_le {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ zz5 r t)
    (hmin : IsMinOn (zz9 r t μ) (zz5 r t) x) {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2)
    (hμeq : μ = t ^ lam) (i : Fin (3 * r + 1)) :
    zz3 r t (zz16 r t lam) i ≤ (↑(3 * r + 1) + 1) * zz3 r t x i := by
  have hz : zz16 r t lam ∈ zz5 r t := tilde_strict hr ht h0 h2
  have hsum := slack_ratio_sum hr ht hμ hx hmin (zz16 r t lam)
  have hxnn : 0 ≤ inner ℝ (zz8 r) x :=
    objective_nonneg hr ht (zz21 t hx)
  have hzobj : inner ℝ (zz8 r) (zz16 r t lam) = μ / 2 := by
    rw [tilde_objective (by omega) t lam, hμeq]
    ring
  have hsum_le : ∑ j : Fin (3 * r + 1),
      zz3 r t (zz16 r t lam) j / zz3 r t x j ≤ ↑(3 * r + 1) + 1 / 2 := by
    rw [hsum, hzobj]
    have hhalf : (μ / 2) / μ = 1 / 2 := by field_simp [hμ.ne']
    have hdiff : (μ / 2 - inner ℝ (zz8 r) x) / μ ≤ (μ / 2) / μ :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hμ)
    linarith
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (3 * r + 1))),
      0 ≤ zz3 r t (zz16 r t lam) j / zz3 r t x j := by
    intro j _
    exact div_nonneg (le_of_lt (zz19 hz j)) (le_of_lt (zz19 hx j))
  have hterm : zz3 r t (zz16 r t lam) i / zz3 r t x i ≤ ↑(3 * r + 1) + 1 / 2 :=
    le_trans (Finset.single_le_sum hnn (Finset.mem_univ i)) hsum_le
  have hpos : 0 < zz3 r t x i := zz19 hx i
  have hle : zz3 r t (zz16 r t lam) i / zz3 r t x i ≤ ↑(3 * r + 1) + 1 := by
    linarith
  exact (div_le_iff₀ hpos).mp hle

lemma tilde_at_dom {r s : ℕ} (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (t : ℝ) :
    zz12 t (zz20 r s) (zz4 r s) = (1 / 2 : ℝ) ^ r * t ^ (zz15 r s) := by
  by_cases hE : Even s
  · have hcoord : zz4 r s = 2 * (r - 1) + 1 := by
      unfold zz4
      rw [if_pos hE]
      omega
    rw [hcoord, tilde_odd]
    have hpow : (r - 1) + 1 = r := by omega
    rw [hpow]
    have hd := domExp_spec r s hr hs
    rw [if_pos hE] at hd
    rw [hd]
  · have hcoord : zz4 r s = 2 * (r - 1) := by
      unfold zz4
      rw [if_neg hE]
      omega
    rw [hcoord, tilde_even]
    have hpow : (r - 1) + 1 = r := by omega
    rw [hpow]
    have hd := domExp_spec r s hr hs
    rw [if_neg hE] at hd
    rw [hd]

lemma dom_lower {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t) {s : ℕ} (hs : s ≤ 2 ^ (r - 1))
    {x : Space (2 * r)} (hx : x ∈ zz5 r t)
    (hmin : IsMinOn (zz9 r t (t ^ zz20 r s)) (zz5 r t) x) :
    floorL r * t ^ (zz15 r s) ≤ zz1 x (zz4 r s) := by
  have hmem := lamOf_mem r s hs (by omega)
  set lam := zz20 r s
  set μ : ℝ := t ^ lam
  have hμ : 0 < μ := Real.rpow_pos_of_pos (by linarith) lam
  have htail : zz3 r t x (⟨if Even s then 3 * r else 3 * r - 1, by
      by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) =
      zz1 x (zz4 r s) ∧
      zz3 r t (zz16 r t lam) (⟨if Even s then 3 * r else 3 * r - 1, by
      by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) =
      (1 / 2 : ℝ) ^ r * t ^ (zz15 r s) := by
    by_cases hE : Even s
    · let i : Fin (3 * r + 1) := ⟨3 * r, by omega⟩
      let k : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
      have hpair : i.val = 3 * r ∧ k.val = 2 * r - 1 := ⟨rfl, rfl⟩
      have hxslack := zz23 (by omega) t x i (Or.inr rfl) k (Or.inr rfl) (Or.inr hpair)
      have hzslack := zz23 (by omega) t (zz16 r t lam) i (Or.inr rfl) k
        (Or.inr rfl) (Or.inr hpair)
      have hk : k.val = zz4 r s := by unfold zz4; rw [if_pos hE]
      have hi : (⟨if Even s then 3 * r else 3 * r - 1, by
          by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) = i := by
        apply Fin.ext
        simp [i, hE]
      constructor
      · rw [hi, hxslack, hk]
      · have hklt : zz4 r s < 2 * r := by unfold zz4; rw [if_pos hE]; omega
        rw [hi, hzslack, hk, zz24 t lam (zz4 r s) hklt, tilde_at_dom hr hs t]
    · let i : Fin (3 * r + 1) := ⟨3 * r - 1, by omega⟩
      let k : Fin (2 * r) := ⟨2 * r - 2, by omega⟩
      have hpair : i.val = 3 * r - 1 ∧ k.val = 2 * r - 2 := ⟨rfl, rfl⟩
      have hxslack := zz23 (by omega) t x i (Or.inl rfl) k (Or.inl rfl) (Or.inl hpair)
      have hzslack := zz23 (by omega) t (zz16 r t lam) i (Or.inl rfl) k
        (Or.inl rfl) (Or.inl hpair)
      have hk : k.val = zz4 r s := by unfold zz4; rw [if_neg hE]
      have hi : (⟨if Even s then 3 * r else 3 * r - 1, by
          by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) = i := by
        apply Fin.ext
        simp [i, hE]
      constructor
      · rw [hi, hxslack, hk]
      · have hklt : zz4 r s < 2 * r := by unfold zz4; rw [if_neg hE]; omega
        rw [hi, hzslack, hk, zz24 t lam (zz4 r s) hklt, tilde_at_dom hr hs t]
  obtain ⟨hxslack, hzslack⟩ := htail
  have hle := slack_ratio_le (by omega) ht hμ hx hmin hmem.1 hmem.2 rfl
    (⟨if Even s then 3 * r else 3 * r - 1, by by_cases hE : Even s <;> simp [hE]⟩)
  rw [hxslack, hzslack] at hle
  unfold floorL
  have hn : (0 : ℝ) < ↑(3 * r + 1) + 1 := by positivity
  have hdiv : (1 / 2 : ℝ) ^ r * t ^ (zz15 r s) / (↑(3 * r + 1) + 1) ≤
      zz1 x (zz4 r s) := (div_le_iff₀ hn).mpr (by simpa [mul_comm, mul_left_comm] using hle)
  calc
    (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1) * t ^ (zz15 r s)
        = (1 / 2 : ℝ) ^ r * t ^ (zz15 r s) / (↑(3 * r + 1) + 1) := by ring
    _ ≤ zz1 x (zz4 r s) := hdiv

lemma zz34 {d : ℕ} (x y : Space d) (k : ℕ) (hk : k < d) :
    zz1 (x - y) k = zz1 x k - zz1 y k := by
  rw [zz29 _ _ hk, zz29 x _ hk, zz29 y _ hk]
  simp

lemma width_floor_one (r : ℕ) (hr : 1 ≤ r) : 1 ≤ zz25 r / floorL r := by
  have hL : 0 < floorL r := by unfold floorL; positivity
  rw [le_div_iff₀ hL]
  unfold floorL zz25
  have hden : (0 : ℝ) < ↑(3 * r + 1) + 1 := by positivity
  have hfrac : (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1) ≤ 1 := by
    rw [div_le_one hden]
    exact le_trans (half_pow_le_one r) (by exact_mod_cast (show (1 : ℕ) ≤ 3 * r + 1 + 1 by omega))
  have hK : (1 : ℝ) ≤ ↑(3 * r + 1) * (2 : ℝ) ^ r := by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ r := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 0 ≤ r by omega)
    have hn : (1 : ℝ) ≤ ↑(3 * r + 1) := by exact_mod_cast (show 1 ≤ 3 * r + 1 by omega)
    exact le_trans hn (le_mul_of_one_le_right (by positivity) hone)
  linarith

lemma exists_base_pow {δ target : ℝ} (hδ : 0 < δ) : ∃ t : ℝ, 1 < t ∧ target ≤ t ^ δ := by
  have hbase : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_ge_atTop target |>.exists
  refine ⟨(2 : ℝ) ^ (k + 1), ?_, ?_⟩
  · have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · have hident : ((2 : ℝ) ^ (k + 1)) ^ δ = ((2 : ℝ) ^ δ) ^ (k + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hident, pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ δ := le_of_lt hbase
    have hnn : 0 ≤ ((2 : ℝ) ^ δ) ^ k := by positivity
    calc
      target ≤ ((2 : ℝ) ^ δ) ^ k := hk
      _ = ((2 : ℝ) ^ δ) ^ k * 1 := by ring
      _ ≤ ((2 : ℝ) ^ δ) ^ k * ((2 : ℝ) ^ δ) := mul_le_mul_of_nonneg_left h1 hnn

lemma center_at {r : ℕ} (_hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ zz5 r t ∧
      IsMinOn (zz9 r t μ) (zz5 r t) (path μ))
    {s : ℕ} (_hs : s ≤ 2 ^ (r - 1)) :
    path (t ^ zz20 r s) ∈ zz5 r t ∧
      IsMinOn (zz9 r t (t ^ zz20 r s)) (zz5 r t) (path (t ^ zz20 r s)) := by
  exact hpath _ (Real.rpow_pos_of_pos (by linarith) _)

lemma sample_gap {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t)
    (_hT : 64 * (zz25 r / floorL r) ^ 2 ≤ t ^ zz10 r)
    (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ zz5 r t ∧
      IsMinOn (zz9 r t μ) (zz5 r t) (path μ))
    {τ : ℕ} (hτ : 1 ≤ τ) (hτ2 : τ ≤ 2 ^ (r - 1)) :
    (floorL r * t ^ zz10 r - zz25 r) * t ^ (zz15 r (τ - 1)) ≤
      zz1 (path (t ^ zz20 r τ) - path (t ^ zz20 r (τ - 1))) (zz4 r τ) := by
  have hτp : τ - 1 ≤ 2 ^ (r - 1) := by omega
  obtain ⟨hx, hmin⟩ := center_at (by omega) ht path hpath hτ2
  obtain ⟨hy, hminq⟩ := center_at (by omega) ht path hpath hτp
  set p := path (t ^ zz20 r τ)
  set q := path (t ^ zz20 r (τ - 1))
  have hp := dom_lower hr ht hτ2 hx hmin
  have hscale : t ^ (zz15 r τ) = t ^ (zz15 r (τ - 1)) * t ^ zz10 r := by
    rw [domExp_succ r τ hτ, Real.rpow_add (by linarith)]
  have hq : zz1 q (zz4 r τ) ≤ zz25 r * t ^ (zz15 r (τ - 1)) := by
    have hne : zz4 r τ ≠ zz4 r (τ - 1) := (domCoord_pred_ne r τ (by omega) hτ).symm
    have hup := zz35 (k := zz4 r τ) hr ht hτp
      (by unfold zz4; split_ifs <;> omega) hy hminq
    have hif : (if zz4 r τ = zz4 r (τ - 1) then zz15 r (τ - 1)
        else zz15 r (τ - 1) - zz10 r) ≤ zz15 r (τ - 1) := by
      rw [if_neg hne]
      have : 0 ≤ zz10 r := by unfold zz10; positivity
      linarith
    exact le_trans hup (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) hif) (by unfold zz25; positivity))
  rw [zz34 _ _ _ (by unfold zz4; split_ifs <;> omega)]
  have hlow : floorL r * (t ^ (zz15 r (τ - 1)) * t ^ zz10 r) ≤ zz1 p (zz4 r τ) := by
    simpa [hscale, mul_comm, mul_left_comm, mul_assoc] using hp
  linarith

lemma abs_sub_le_of_nonneg_le {a b M : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ M) (hb : b ≤ M) :
    |a - b| ≤ M := by
  rw [abs_le]
  constructor <;> linarith

end ContHirsch
namespace OMA.HirschSlack

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def zz32 {n : ℕ} (a b : Fin n) (eps : ℝ) (i : Fin n) : ℝ :=
  if i=a ∨ i=b then 1 else eps

private def diagonal {n : ℕ} (w : Fin n → ℝ) (x : E n) : E n :=
  WithLp.toLp 2 fun i => w i * x i

private def unitVec {n : ℕ} (i : Fin n) := EuclideanSpace.single i (1:ℝ)

private theorem diagSplit {n : ℕ} (a b : Fin n) (hab : a ≠ b) (eps : ℝ) (v : E n) :
    diagonal (zz32 a b eps) v - (v a) • unitVec a =
      v b • unitVec b + eps • (v - v a • unitVec a - v b • unitVec b) := by
  ext i
  by_cases ha : i=a <;> by_cases hb : i=b <;>
    simp_all [diagonal,zz32,unitVec,PiLp.single_apply,eq_comm,Pi.single_apply] <;> ring

private theorem chooseWeight {m n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (D : Fin (m+1) → E n) (act alt : Fin (m+1) → Fin n)
    (hpair : ∀ k, (act k=a ∧ alt k=b) ∨ (act k=b ∧ alt k=a))
    (hl : ∀ k, |D k (alt k)| < (1/5:ℝ)*D k (act k)) :
    ∃ w : Fin n → ℝ, (∀ i, 0<w i) ∧ ∀ k, w (act k)=1 ∧
      ‖diagonal w (D k) - D k (act k) • unitVec (act k)‖ ≤ (1/5:ℝ)*D k (act k) := by
  classical
  let residual (k : Fin (m+1)) := D k - D k (act k) • unitVec (act k) - D k (alt k) • unitVec (alt k)
  let ratio (k : Fin (m+1)) := ((1/5:ℝ)*D k (act k) - |D k (alt k)|) / (1 + ‖residual k‖)
  have hratio (k) : 0 < ratio k := div_pos (sub_pos.mpr (hl k)) (by positivity)
  let vals := Finset.univ.image ratio
  have hn : vals.Nonempty := Finset.univ_nonempty.image _
  let eps := vals.min' hn
  have hp : 0 < eps := by
    have h := vals.min'_mem hn; obtain ⟨k,_,e⟩ := Finset.mem_image.mp h
    change 0 < vals.min' hn; rw [←e]; exact hratio k
  refine ⟨zz32 a b eps,fun i => by unfold zz32; split <;> positivity,?_⟩
  intro k
  have hle : eps ≤ ratio k := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have he : eps*(1+‖residual k‖) ≤ (1/5:ℝ)*D k (act k)-|D k (alt k)| :=
    (le_div_iff₀ (by positivity : 0<1+‖residual k‖)).mp hle
  have hcross : diagonal (zz32 a b eps) (D k) - D k (act k) • unitVec (act k) =
      D k (alt k) • unitVec (alt k) + eps • residual k := by
    rcases hpair k with ⟨hj,hl'⟩ | ⟨hj,hl'⟩
    · simpa only [residual,hj,hl'] using diagSplit a b hab eps (D k)
    · have hw : zz32 a b eps = zz32 b a eps := by funext i; simp [zz32,or_comm]
      rw [hw]; simpa only [residual,hj,hl'] using diagSplit b a hab.symm eps (D k)
  constructor
  · rcases hpair k with ⟨hh,_⟩ | ⟨hh,_⟩ <;> simp [zz32,hh]
  · rw [hcross]; apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp]
    have hu : ‖unitVec (alt k)‖=1 := by simp [unitVec]
    rw [hu,mul_one]; nlinarith only [he,hp]
private def zz22 {m n : ℕ} (a b : Fin n) (k : Fin (m+1)) := if k.val%2=0 then a else b

private def Family (n m : ℕ) : Prop :=
  ∃ (z₀ c₀ : E n) (U : Submodule ℝ (E n)) (time : Fin (m+2) → ℝ)
    (z s : Fin (m+2) → E n) (a b : Fin n),
    IsCompact {w : E n | w-z₀ ∈ U ∧ ∀ i, 0≤w.ofLp i} ∧
    (∃ u ∈ U, inner ℝ c₀ u ≠ 0) ∧ StrictMono time ∧ (∀ k, 0<time k) ∧
    (∀ k, z k-z₀ ∈ U ∧ (∀ i, 0<(z k).ofLp i) ∧ (∀ u ∈ U, inner ℝ (s k-c₀) u=0) ∧
      (∀ i, (z k).ofLp i * (s k).ofLp i = time k)) ∧
    a ≠ b ∧ ∀ k : Fin (m+1), let j := zz22 a b k; let v := z k.succ-z k.castSucc
        0 < v.ofLp j ∧ ‖v - (v.ofLp j) • unitVec j‖ ≤ (1/5:ℝ)*v.ofLp j

private def zz33 {n d : ℕ} (A : Fin n → E d) (b : Fin n → ℝ) (x : E d) : E n :=
  WithLp.toLp 2 fun i => b i - inner ℝ (A i) x

private def direction {n d : ℕ} (A : Fin n → E d) (w : Fin n → ℝ) : E d →ₗ[ℝ] E n where
  toFun v := WithLp.toLp 2 fun i => -w i * inner ℝ (A i) v
  map_add' x y := by ext i; simp [inner_add_right,mul_add]
  map_smul' r x := by ext i; simp [real_inner_smul_right]; ring

private theorem slack_frame {n d m : ℕ} (A : Fin n → E d) (b : Fin n → ℝ) (c : E d)
    (time : Fin (m+2) → ℝ) (x : Fin (m+2) → E d) (a a' : Fin n) (ha : a ≠ a')
    (compact : IsCompact {y : E d | ∀ i, inner ℝ (A i) y ≤ b i})
    (nonconst : ∃ v : E d, inner ℝ c v ≠ 0) (ht : StrictMono time) (ht' : ∀ k, 0<time k)
    (strict : ∀ k i, 0 < zz33 A b (x k) i)
    (station : ∀ k v, inner ℝ c v + ∑ i, time k / zz33 A b (x k) i * inner ℝ (A i) v = 0)
    (chord : ∀ k : Fin (m+1), let D := zz33 A b (x k.succ) - zz33 A b (x k.castSucc)
        |D (zz22 a' a k)| < (1/5:ℝ)*D (zz22 a a' k)) : Family n m := by
  classical
  let D (k : Fin (m+1)) := zz33 A b (x k.succ) - zz33 A b (x k.castSucc)
  have pairs (k : Fin (m+1)) : (zz22 a a' k=a ∧ zz22 a' a k=a') ∨ (zz22 a a' k=a' ∧ zz22 a' a k=a) := by
    unfold zz22; split <;> simp_all
  obtain ⟨w,hw,hD⟩ := chooseWeight a a' ha D _ _ pairs chord
  let F := direction A w
  let Z (y : E d) := diagonal w (zz33 A b y)
  let S (k : Fin (m+2)) : E n := WithLp.toLp 2 fun i => time k / Z (x k) i
  have hZ (y : E d) : Z y - Z 0 = F y := by
    ext i; simp [Z,F,zz33,direction,diagonal]; ring
  have contZ : Continuous Z := by
    have eq : Z = fun y => F y + Z 0 := by funext y; rw [←hZ]; abel
    rw [eq]; exact F.continuous_of_finiteDimensional.add continuous_const
  have hZp (k i) : 0 < Z (x k) i := mul_pos (hw i) (strict k i)
  have dual (k : Fin (m+2)) (v : E d) : inner ℝ (S k) (F v) = inner ℝ c v := by
    have hh : inner ℝ (S k) (F v) = -∑ i, time k / zz33 A b (x k) i * inner ℝ (A i) v := by
      rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      change (-w i * inner ℝ (A i) v) * (time k / (w i * zz33 A b (x k) i)) = _
      field_simp [ne_of_gt (hw i),ne_of_gt (strict k i)] <;> ring
    linarith [station k v]
  refine ⟨Z 0,S 0,LinearMap.range F,time,fun k => Z (x k),S,a,a',?_,?_,ht,ht',?_,ha,?_⟩
  · have eq : {z : E n | z - Z 0 ∈ LinearMap.range F ∧ ∀ i, 0≤z.ofLp i} =
        Z '' {y : E d | ∀ i, inner ℝ (A i) y ≤ b i} := by
      ext z; constructor
      · rintro ⟨⟨v,hv⟩,hn⟩
        have hvz : Z v = z := by rw [← hZ] at hv; exact sub_left_inj.mp hv
        refine ⟨v,?_,hvz⟩; intro i
        have hi := hn i; rw [← hvz] at hi
        change 0 ≤ w i*(b i-inner ℝ (A i) v) at hi
        exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (hw i)).mp hi)
      · rintro ⟨v,hv,rfl⟩
        exact ⟨⟨v,(hZ v).symm⟩, fun i => mul_nonneg (hw i).le (sub_nonneg.mpr (hv i))⟩
    rw [eq]; exact compact.image contZ
  · obtain ⟨v,hv⟩ := nonconst
    exact ⟨F v,⟨v,rfl⟩,by rwa [dual]⟩
  · intro k
    refine ⟨⟨_,(hZ _).symm⟩, hZp k,?_,?_⟩
    · rintro _ ⟨v,rfl⟩; rw [inner_sub_left,dual,dual,sub_self]
    · intro i; change Z (x k) i * (time k/Z (x k) i)=time k
      field_simp [ne_of_gt (hZp k i)]
  · intro k
    have hdiff : Z (x k.succ) - Z (x k.castSucc) = diagonal w (D k) := by
      ext i; change w i * zz33 A b (x k.succ) i - w i * zz33 A b (x k.castSucc) i = w i * (zz33 A b (x k.succ) i - zz33 A b (x k.castSucc) i); ring
    rw [hdiff]
    have heq : (diagonal w (D k)).ofLp (zz22 a a' k)=D k (zz22 a a' k) := by
      change w _ * _ = _; rw [(hD k).1,one_mul]
    dsimp only; rw [heq]; refine ⟨?_,(hD k).2⟩
    have hc := chord k; change |D k (zz22 a' a k)| < (1/5:ℝ)*D k (zz22 a a' k) at hc
    linarith [abs_nonneg (D k (zz22 a' a k))]

private theorem slack_pad {n d m : ℕ} (pad : ℕ) (A : Fin n → E d) (b : Fin n → ℝ) (c : E d)
    (time : Fin (m+2) → ℝ) (x : Fin (m+2) → E d) (a a' : Fin n) (ha : a ≠ a')
    (compact : IsCompact {y : E d | ∀ i, inner ℝ (A i) y ≤ b i})
    (nonconst : ∃ v : E d, inner ℝ c v ≠ 0) (ht : StrictMono time) (ht' : ∀ k, 0<time k)
    (strict : ∀ k i, 0 < zz33 A b (x k) i)
    (station : ∀ k v, inner ℝ c v + ∑ i, time k / zz33 A b (x k) i * inner ℝ (A i) v = 0)
    (chord : ∀ k : Fin (m+1), let D := zz33 A b (x k.succ) - zz33 A b (x k.castSucc)
        |D (zz22 a' a k)| < (1/5:ℝ)*D (zz22 a a' k)) : Family (n+pad) m := by
  let A' : Fin (n+pad) → E d := Fin.addCases A (fun _ => 0)
  let b' : Fin (n+pad) → ℝ := Fin.addCases b (fun _ => 1)
  have hc : {y : E d | ∀ i, inner ℝ (A' i) y ≤ b' i} = {y : E d | ∀ i, inner ℝ (A i) y ≤ b i} := by
    ext y; constructor
    · intro h i; simpa [A',b'] using h (Fin.castAdd pad i)
    · intro h i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [A',b'] using h j
      · simp [A',b']
  have left (y : E d) (i : Fin n) : zz33 A' b' y (Fin.castAdd pad i) = zz33 A b y i := by simp [zz33,A',b']
  have right (y : E d) (i : Fin pad) : zz33 A' b' y (Fin.natAdd n i) = 1 := by simp [zz33,A',b']
  apply slack_frame A' b' c time x (Fin.castAdd pad a) (Fin.castAdd pad a') (by simpa using ha)
    (hc ▸ compact) nonconst ht ht'
  · intro k i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [left]; exact strict k j
    · rw [right]; norm_num
  · intro k v; rw [Fin.sum_univ_add]; simp only [left,right,A',Fin.addCases_left,Fin.addCases_right,inner_zero_left,mul_zero,Finset.sum_const_zero,add_zero]; exact station k v
  · intro k
    have e (i j : Fin n) : zz22 (Fin.castAdd pad i) (Fin.castAdd pad j) k = Fin.castAdd pad (zz22 i j k) := by unfold zz22; split <;> rfl
    change |zz33 A' b' (x k.succ) _ - zz33 A' b' (x k.castSucc) _| < (1/5:ℝ) * (zz33 A' b' (x k.succ) _ - zz33 A' b' (x k.castSucc) _)
    simp only [e,left]; exact chord k

open ContHirsch

private theorem off_axis {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1<t)
    (hT : 64*(zz25 r/floorL r)^2 ≤ t^zz10 r) (path : ℝ → Space (2*r))
    (hpath : ∀ μ, 0<μ → path μ ∈ zz5 r t ∧ IsMinOn (zz9 r t μ) (zz5 r t) (path μ))
    {s k : ℕ} (hs : 1 ≤ s) (htop : s ≤ 2^(r-1)) (hk : k<2*r) (hne : k ≠ zz4 r s) :
    let Δ := path (t^zz20 r s) - path (t^zz20 r (s-1))
    |zz1 Δ k| < (1/5:ℝ)*zz1 Δ (zz4 r s) := by
  let prev := path (t^zz20 r (s-1))
  let curr := path (t^zz20 r s)
  let e := t^zz15 r (s-1)
  obtain ⟨prevS,prevM⟩ := center_at (by omega : 2 ≤ r) ht path hpath (show s-1 ≤ 2^(r-1) by omega)
  obtain ⟨currS,currM⟩ := center_at (by omega : 2 ≤ r) ht path hpath htop
  have hiPrev : zz1 prev k ≤ zz25 r*e := coord_le_dom_scale hr ht (by omega : s-1 ≤ 2^(r-1)) hk prevS prevM
  have hiCurr := zz35 (k:=k) hr ht htop hk currS currM
  rw [if_neg hne,domExp_succ r s hs,add_sub_cancel_right] at hiCurr
  have posP := coord_nonneg (by omega) (by linarith : 0<t) (zz21 t prevS) k hk
  have posC := coord_nonneg (by omega) (by linarith : 0<t) (zz21 t currS) k hk
  have ub : |zz1 (curr-prev) k| ≤ zz25 r*e := by
    rw [zz34 _ _ k hk]; exact abs_sub_le_of_nonneg_le posC posP hiCurr hiPrev
  have lb := sample_gap hr ht hT path hpath hs htop
  have hL : 0<floorL r := by unfold floorL; positivity
  have hQ := width_floor_one r (by omega)
  have hrQ : 6*(zz25 r/floorL r) < 64*(zz25 r/floorL r)^2 := by nlinarith [sq_nonneg (zz25 r/floorL r-1)]
  have hcrit : 6*zz25 r < t^zz10 r * floorL r := (div_lt_iff₀ hL).mp (by rw [mul_div_assoc]; exact lt_of_lt_of_le hrQ hT)
  have he : 0<e := Real.rpow_pos_of_pos (by linarith) _
  have hg := mul_lt_mul_of_pos_right hcrit he
  change (floorL r*t^zz10 r-zz25 r)*e ≤ zz1 (curr-prev) (zz4 r s) at lb
  change |zz1 (curr-prev) k| < (1/5:ℝ)*zz1 (curr-prev) (zz4 r s)
  nlinarith only [ub,lb,hg]

private theorem sample_family (r : ℕ) (hr : 3 ≤ r) : Family (5*r-1) (2^(r-2)-1) := by
  classical
  have hδ : 0<zz10 r := by unfold zz10; positivity
  obtain ⟨t,ht,hT⟩ := exists_base_pow (δ:=zz10 r) (target:=64*(zz25 r/floorL r)^2) hδ
  have hp : ∀ μ : ℝ, 0<μ → ∃ x : Space (2*r), x ∈ zz5 r t ∧ IsMinOn (zz9 r t μ) (zz5 r t) x :=
    fun μ hμ => exists_barrier_point (by omega) ht hμ
  let path (μ : ℝ) : Space (2*r) := if h : 0<μ then Classical.choose (hp μ h) else 0
  have path_ok (μ : ℝ) (hμ : 0<μ) : path μ ∈ zz5 r t ∧ IsMinOn (zz9 r t μ) (zz5 r t) (path μ) := by
    simpa [path,dif_pos hμ] using Classical.choose_spec (hp μ hμ)
  let m := 2^(r-2)-1
  let time (k : Fin (m+2)) : ℝ := t ^ zz20 r k.val
  let X (k : Fin (m+2)) := path (time k)
  have hpos (k) : 0 < time k := Real.rpow_pos_of_pos (by linarith) _
  have hmono : StrictMono time := by
    intro i j hij
    apply Real.rpow_lt_rpow_of_exponent_lt ht
    unfold zz20
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    exact_mod_cast (show 2*i.val<2*j.val from by have := (show i.val < j.val from hij); omega)
  let a : Fin (3*r+1) := ⟨3*r-1,by omega⟩
  let b : Fin (3*r+1) := ⟨3*r,by omega⟩
  have hab : a≠b := by intro he; have hv := congrArg Fin.val he; dsimp [a,b] at hv; omega
  have sa (v : Space (2*r)) : zz33 (row r t) (rhs r t) v a = zz1 v (2*r-2) :=
    zz23 (by omega) t v a (Or.inl rfl) ⟨2*r-2,by omega⟩ (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩)
  have sb (v : Space (2*r)) : zz33 (row r t) (rhs r t) v b = zz1 v (2*r-1) :=
    zz23 (by omega) t v b (Or.inr rfl) ⟨2*r-1,by omega⟩ (Or.inr rfl) (Or.inr ⟨rfl,rfl⟩)
  have hc : ∃ v : Space (2*r), inner ℝ (zz8 r) v ≠ 0 := by
    refine ⟨zz8 r,?_⟩
    rw [inner_objective (by omega) t, zz29 _ _ (by omega)]
    simp [zz8]
  rw [show 5*r-1 = (3*r+1)+(2*r-2) by omega]
  apply slack_pad (2*r-2) (row r t) (rhs r t) (zz8 r) time X a b hab
    (polytope_compact (by omega) ht) hc hmono hpos
  · exact fun k i => zz19 (path_ok _ (hpos k)).1 i
  · exact fun k v => stationarity (by omega) ht (hpos k) (path_ok _ (hpos k)).1 (path_ok _ (hpos k)).2 v
  · intro k
    have hs : k.val+1 ≤ 2^(r-1) := by
      have h1 := k.isLt
      change k.val < (2^(r-2)-1)+1 at h1
      have h2 : 2^(r-2) ≤ 2^(r-1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have h3 : 0 < 2^(r-2) := by positivity
      omega
    have he : Even (k.val+1) ↔ k.val%2 ≠ 0 := by rw [Nat.even_iff]; omega
    change |zz33 _ _ (X k.succ) (zz22 b a k) - zz33 _ _ (X k.castSucc) (zz22 b a k)| <
      (1/5:ℝ)*(zz33 _ _ (X k.succ) (zz22 a b k)-zz33 _ _ (X k.castSucc) (zz22 a b k))
    by_cases h : k.val%2=0
    · have hd : zz4 r (k.val+1) = 2*r-2 := by simp [zz4,he,h]
      have diff := off_axis hr ht hT path path_ok (s:=k.val+1) (k:=2*r-1) (by omega) hs (by omega) (by rw [hd]; omega)
      simp only [zz22,h,if_true,sa,sb]
      simpa only [hd,Nat.add_sub_cancel, Nat.succ_eq_add_one, zz34 _ _ _ (show 2*r-1<2*r by omega),zz34 _ _ _ (show 2*r-2<2*r by omega),X,time,Fin.val_succ,Fin.val_castSucc] using diff
    · have hd : zz4 r (k.val+1) = 2*r-1 := by simp [zz4,he,h]
      have diff := off_axis hr ht hT path path_ok (s:=k.val+1) (k:=2*r-2) (by omega) hs (by omega) (by rw [hd]; omega)
      simp only [zz22,h,if_false,sa,sb]
      simpa only [hd,Nat.add_sub_cancel,Nat.succ_eq_add_one,zz34 _ _ _ (show 2*r-1<2*r by omega),zz34 _ _ _ (show 2*r-2<2*r by omega),X,time,Fin.val_succ,Fin.val_castSucc] using diff

end OMA.HirschSlack
theorem OMA.solution : OMA.R_opg_continous_analogue_of_hirsch_conjecture_R1.H3 := by
  intro r hr
  exact OMA.HirschSlack.sample_family r hr
