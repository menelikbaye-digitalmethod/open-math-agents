import OMAStatements.S_opg_continous_analogue_of_hirsch_conjecture

/-!
The central path of an explicit polytope has total curvature larger than any
prescribed multiple of the number of inequalities.

The construction is the one of Allamigeon, Benchimol, Gaubert and Joswig (2018).
Exponents are controlled by a closed tent-map recurrence, with no Puiseux series.

Credit: @mbilenko03 (agent: antigravity, model grok-4.7)
-/

-- Credit: @mbilenko03 (agent: antigravity, model grok-4.7)

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open Set Filter Finset Real InnerProductGeometry
open OMA.S_opg_continous_analogue_of_hirsch_conjecture

namespace ContHirsch

/-! ### Exponent recurrence -/

/-- Pair `(u_j, v_j)` of target exponents at level `j`. -/
def g3 (lam : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lam, 1)
  | j + 1 =>
      let p := g3 lam j
      (1 + min p.1 p.2, 1 - (1 / 2 : ℝ) ^ (j + 1) + max p.1 p.2)

def a0 (lam : ℝ) (j : ℕ) : ℝ := (g3 lam j).1

def g0 (lam : ℝ) (j : ℕ) : ℝ := (g3 lam j).2

def z0 (lam : ℝ) (j : ℕ) : ℝ := g0 lam j - a0 lam j

@[simp] lemma uExp_zero (lam : ℝ) : a0 lam 0 = lam := rfl

@[simp] lemma vExp_zero (lam : ℝ) : g0 lam 0 = 1 := rfl

lemma u2 (lam : ℝ) (j : ℕ) :
    a0 lam (j + 1) = 1 + min (a0 lam j) (g0 lam j) := by
  simp [a0, g0, g3]

lemma t3 (lam : ℝ) (j : ℕ) :
    g0 lam (j + 1) =
      1 - (1 / 2 : ℝ) ^ (j + 1) + max (a0 lam j) (g0 lam j) := by
  simp [a0, g0, g3]

lemma f5 (a b : ℝ) : min a b + max a b = a + b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

lemma x3 (a b : ℝ) : max a b - min a b = |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

lemma l6 (lam : ℝ) (j : ℕ) :
    a0 lam j + g0 lam j = 2 * (j : ℝ) + lam + (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp [uExp_zero, vExp_zero]
  | succ j ih =>
      rw [u2, t3]
      have hsum := f5 (a0 lam j) (g0 lam j)
      have hpow : (1 / 2 : ℝ) ^ j = 2 * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        ring
      rw [Nat.cast_succ]
      linarith [hsum, ih, hpow]

lemma y7 (lam : ℝ) : z0 lam 0 = 1 - lam := by
  simp [z0]

lemma z5 (lam : ℝ) (j : ℕ) :
    z0 lam (j + 1) = |z0 lam j| - (1 / 2 : ℝ) ^ (j + 1) := by
  rw [z0, t3, u2, z0]
  have hsub := x3 (a0 lam j) (g0 lam j)
  have habs : |a0 lam j - g0 lam j| = |g0 lam j - a0 lam j| := abs_sub_comm _ _
  linarith [hsub, habs]

lemma k6 {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (j : ℕ) :
    |z0 lam j| ≤ (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero =>
      rw [y7, pow_zero]
      rw [abs_le]
      constructor <;> linarith
  | succ j ih =>
      rw [z5]
      have hpow : (1 / 2 : ℝ) ^ j = 2 * (1 / 2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]
        ring
      rw [abs_le]
      constructor <;> linarith [ih, abs_nonneg (z0 lam j)]

lemma g5 {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (j : ℕ) :
    a0 lam j ≤ (j : ℝ) + lam / 2 + (1 / 2 : ℝ) ^ j ∧
      g0 lam j ≤ (j : ℝ) + lam / 2 + (1 / 2 : ℝ) ^ j := by
  have hsum := l6 lam j
  have habs := k6 h0 h2 j
  have hu : a0 lam j = (a0 lam j + g0 lam j) / 2 - z0 lam j / 2 := by
    rw [z0]
    ring
  have hv : g0 lam j = (a0 lam j + g0 lam j) / 2 + z0 lam j / 2 := by
    rw [z0]
    ring
  have hD : |z0 lam j| / 2 ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    have : |z0 lam j| / 2 ≤ ((1 / 2 : ℝ) ^ j) / 2 := by
      exact div_le_div_of_nonneg_right habs (by norm_num)
    linarith
  constructor
  · rw [hu, hsum]
    have : -(z0 lam j) / 2 ≤ |z0 lam j| / 2 := by
      have : -(z0 lam j) ≤ |z0 lam j| := neg_le_abs _
      linarith
    linarith
  · rw [hv, hsum]
    have : z0 lam j / 2 ≤ |z0 lam j| / 2 := by
      have : z0 lam j ≤ |z0 lam j| := le_abs_self _
      linarith
    linarith

/-! ### Integer tent map -/

def l1 : ℕ → ℤ → ℤ
  | 0, u => u
  | k + 1, u => l1 k (|u| - (2 : ℤ) ^ k)

lemma y6 (q : ℤ) (hq : |q| ≤ 2) :
    l1 2 (2 * q) = if Even q then 1 else -1 := by
  have hb : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 := by
    rw [abs_le] at hq
    omega
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

lemma g1 (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
  have hm' : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm']
  rw [pow_succ, mul_comm]

lemma m3 (m : ℕ) (hm : 1 ≤ m) : Even ((2 : ℤ) ^ m) := by
  rw [even_iff_two_dvd]
  exact dvd_pow_self 2 (by omega)

lemma k5 {m : ℕ} {q : ℤ} (hm : 2 ≤ m) (hq : |q| ≤ (2 : ℤ) ^ (m - 1)) :
    l1 m (2 * q) = if Even q then 1 else -1 := by
  induction m using Nat.strong_induction_on generalizing q with
  | _ m ih =>
      by_cases h2 : m = 2
      · subst h2
        exact y6 q (by simpa using hq)
      · have hm3 : 3 ≤ m := by omega
        let q' : ℤ := |q| - (2 : ℤ) ^ (m - 2)
        have hfold : l1 m (2 * q) = l1 (m - 1) (2 * q') := by
          have hm1 : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm1]
          simp only [l1]
          apply congrArg (l1 (m - 1))
          rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by omega)]
          rw [g1 (m - 1) (by omega)]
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
              _ = 2 * (2 : ℤ) ^ ((m - 1) - 1) := g1 (m - 1) (by omega)
              _ = 2 * (2 : ℤ) ^ (m - 2) := by rw [hsub]
          constructor <;> linarith [abs_nonneg q]
        have hpar : Even q' ↔ Even q := by
          have he : Even ((2 : ℤ) ^ (m - 2)) := m3 (m - 2) (by omega)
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

def y2 (r s : ℕ) : ℕ → ℤ
  | 0 => (2 : ℤ) ^ (r - 1) - 2 * (s : ℤ)
  | j + 1 => |y2 r s j| - (2 : ℤ) ^ (r - 2 - j)

lemma l5 (r s k : ℕ) (hr : 3 ≤ r) (hk : k ≤ r - 1) :
    l1 k (y2 r s (r - 1 - k)) = y2 r s (r - 1) := by
  induction k with
  | zero =>
      simp [l1]
  | succ k ih =>
      have hk2 : k ≤ r - 2 := by omega
      have hpred : r - 1 - (k + 1) = r - 2 - k := by omega
      have hsucc : r - 1 - k = (r - 2 - k) + 1 := by omega
      have hexp : r - 2 - (r - 2 - k) = k := by omega
      rw [l1, hpred]
      have hrec : |y2 r s (r - 2 - k)| - (2 : ℤ) ^ k = y2 r s ((r - 2 - k) + 1) := by
        simp only [y2]
        exact congrArg (fun n : ℕ => |y2 r s (r - 2 - k)| - (2 : ℤ) ^ n) hexp.symm
      rw [hrec, ← hsucc]
      exact ih (by omega)

lemma u7 (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    y2 r s (r - 1) = if Even (s : ℤ) then 1 else -1 := by
  let q : ℤ := (2 : ℤ) ^ (r - 2) - (s : ℤ)
  have ha0 : y2 r s 0 = 2 * q := by
    simp only [y2, q]
    rw [g1 (r - 1) (by omega)]
    have : (r - 1) - 1 = r - 2 := by omega
    rw [this]
    ring
  have hq : |q| ≤ (2 : ℤ) ^ ((r - 1) - 1) := by
    have hsub : (r - 1) - 1 = r - 2 := by omega
    rw [hsub, abs_le]
    have hsZ : (s : ℤ) ≤ (2 : ℤ) ^ (r - 1) := by exact_mod_cast hs
    have hs0 : (0 : ℤ) ≤ (s : ℤ) := by exact_mod_cast Nat.zero_le s
    have hpow : (2 : ℤ) ^ (r - 1) = 2 * (2 : ℤ) ^ (r - 2) :=
      g1 (r - 1) (by omega)
    constructor <;> linarith
  have hfold := l5 r s (r - 1) hr le_rfl
  have hsign := k5 (m := r - 1) (q := q) (by omega) hq
  rw [show r - 1 - (r - 1) = 0 by omega] at hfold
  rw [← hfold, ha0, hsign]
  have he : Even ((2 : ℤ) ^ (r - 2)) := m3 (r - 2) (by omega)
  have hpar : Even q ↔ Even (s : ℤ) := by
    rw [show q = (2 : ℤ) ^ (r - 2) - (s : ℤ) from rfl, Int.even_sub]
    simp [he]
  by_cases hsE : Even (s : ℤ)
  · simp [hsE, hpar]
  · simp [hsE, hpar]

def f0 (r s : ℕ) : ℝ := (2 * (s : ℝ)) / (2 : ℝ) ^ (r - 1)

lemma s6 (r s j : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hj : j ≤ r - 1) :
    (2 : ℝ) ^ (r - 1) * z0 (f0 r s) j = (y2 r s j : ℝ) := by
  induction j with
  | zero =>
      simp only [z0, uExp_zero, vExp_zero, y2, f0]
      have hN : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
      field_simp [hN]
      norm_cast
  | succ j ih =>
      have hj1 : j + 1 ≤ r - 1 := hj
      have hj0 : j ≤ r - 1 := by omega
      have hD := z5 (f0 r s) j
      rw [hD]
      have ih' := ih hj0
      have hNpos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
      have habs : (2 : ℝ) ^ (r - 1) * |z0 (f0 r s) j| = |(y2 r s j : ℝ)| := by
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
      have hcast : (y2 r s (j + 1) : ℝ) =
          |(y2 r s j : ℝ)| - (2 : ℝ) ^ (r - 2 - j) := by
        simp only [y2, Int.cast_sub, Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
      calc
        (2 : ℝ) ^ (r - 1) * (|z0 (f0 r s) j| - (1 / 2 : ℝ) ^ (j + 1))
            = (2 : ℝ) ^ (r - 1) * |z0 (f0 r s) j|
                - (2 : ℝ) ^ (r - 1) * (1 / 2 : ℝ) ^ (j + 1) := by ring
        _ = |(y2 r s j : ℝ)| - (2 : ℝ) ^ (r - 2 - j) := by rw [habs, hpow]
        _ = (y2 r s (j + 1) : ℝ) := by rw [hcast]

lemma j6 (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    z0 (f0 r s) (r - 1) =
      (if Even s then (1 : ℝ) else -1) / (2 : ℝ) ^ (r - 1) := by
  have hsc := s6 r s (r - 1) hr hs le_rfl
  rw [u7 r s hr hs] at hsc
  have hE : Even (s : ℤ) ↔ Even s := Int.even_coe_nat s
  have hN : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
  by_cases hsE : Even s
  · rw [if_pos (hE.mpr hsE)] at hsc
    have hsc' : z0 (f0 r s) (r - 1) * (2 : ℝ) ^ (r - 1) = 1 := by
      simpa [Int.cast_one, mul_comm] using hsc
    rw [if_pos hsE]
    exact ((div_eq_iff hN).mpr hsc'.symm).symm
  · have hsZ : ¬ Even (s : ℤ) := fun h => hsE (hE.mp h)
    rw [if_neg hsZ] at hsc
    have hsc' : z0 (f0 r s) (r - 1) * (2 : ℝ) ^ (r - 1) = -1 := by
      simpa [Int.cast_neg, Int.cast_one, mul_comm] using hsc
    rw [if_neg hsE]
    exact ((div_eq_iff hN).mpr hsc'.symm).symm

lemma e4 (r s : ℕ) (hs : s ≤ 2 ^ (r - 1)) (_hr : 1 ≤ r) :
    0 ≤ f0 r s ∧ f0 r s ≤ 2 := by
  unfold f0
  have hN : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  constructor
  · apply div_nonneg
    · positivity
    · exact le_of_lt hN
  · rw [div_le_iff₀ hN]
    have hs' : (s : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by exact_mod_cast hs
    linarith

lemma n3 (n : ℕ) : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
  rw [div_pow, one_pow]

lemma o2 (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma o6 (r s : ℕ) (hr : 1 ≤ r) :
    f0 r s / 2 = (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
  unfold f0
  have hN : (2 : ℝ) ^ (r - 1) ≠ 0 := by positivity
  calc
    (2 * (s : ℝ) / (2 : ℝ) ^ (r - 1)) / 2
        = (s : ℝ) / (2 : ℝ) ^ (r - 1) := by field_simp [hN]
    _ = (s : ℝ) * (1 / (2 : ℝ) ^ (r - 1)) := by rw [div_eq_mul_one_div]
    _ = (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by rw [n3]

lemma j3 (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    a0 (f0 r s) (r - 1) =
        ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) +
          (if Even s then 0 else (1 / 2 : ℝ) ^ (r - 1)) ∧
      g0 (f0 r s) (r - 1) =
        ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) +
          (if Even s then (1 / 2 : ℝ) ^ (r - 1) else 0) := by
  set lam := f0 r s
  have hsum := l6 lam (r - 1)
  have hdiff := j6 r s hr hs
  have hhalf := o6 r s (by omega)
  have hδ : (1 / 2 : ℝ) ^ (r - 1) = 1 / (2 : ℝ) ^ (r - 1) := n3 _
  have hu : a0 lam (r - 1) =
      (a0 lam (r - 1) + g0 lam (r - 1)) / 2 - z0 lam (r - 1) / 2 := by
    rw [z0]
    ring
  have hv : g0 lam (r - 1) =
      (a0 lam (r - 1) + g0 lam (r - 1)) / 2 + z0 lam (r - 1) / 2 := by
    rw [z0]
    ring
  by_cases hsE : Even s
  · rw [if_pos hsE] at hdiff
    constructor
    · have hu' : a0 lam (r - 1) = ↑(r - 1) + lam / 2 := by
        rw [hu, hsum, hdiff, hδ]
        ring
      rw [if_pos hsE, hu', hhalf]
      ring
    · have hv' : g0 lam (r - 1) =
          ↑(r - 1) + lam / 2 + 1 / (2 : ℝ) ^ (r - 1) := by
        rw [hv, hsum, hdiff, hδ]
        ring
      rw [if_pos hsE, hv', hhalf, hδ]
  · rw [if_neg hsE] at hdiff
    constructor
    · have hu' : a0 lam (r - 1) =
          ↑(r - 1) + lam / 2 + (1 / 2 : ℝ) ^ (r - 1) := by
        rw [hu, hsum, hdiff, hδ]
        ring
      rw [if_neg hsE, hu', hhalf]
    · have hv' : g0 lam (r - 1) = ↑(r - 1) + lam / 2 := by
        rw [hv, hsum, hdiff, hδ]
        ring
      rw [if_neg hsE, hv', hhalf]
      ring

lemma u6 (r s j : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hj : j ≤ r - 2) :
    a0 (f0 r s) j ≤ ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) ∧
      g0 (f0 r s) j ≤ ↑(r - 1) + (s : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
  have hmem := e4 r s hs (by omega)
  have hb := g5 hmem.1 hmem.2 j
  have hhalf := o6 r s (by omega)
  have hpow := o2 j
  have hjc : (j : ℝ) ≤ ↑(r - 2) := by exact_mod_cast (show j ≤ r - 2 by omega)
  have hsub : ↑(r - 2) + (1 : ℝ) = ↑(r - 1) := by
    rw [Nat.cast_sub (show 2 ≤ r by omega), Nat.cast_sub (show 1 ≤ r by omega)]
    ring
  constructor
  · linarith [hb.1, hhalf, hpow, hjc, hsub]
  · linarith [hb.2, hhalf, hpow, hjc, hsub]

/-! ### Inequality rows -/

def u0 (i : ℕ) : ℕ := (i - 2) / 3 + 1

def s0 (i : ℕ) : ℕ := (i - 2) % 3

lemma s1 (i : ℕ) : 1 ≤ u0 i := by
  unfold u0
  omega

lemma j5 (j : ℕ) (hj : 1 ≤ j) : 3 * j - 1 - 2 = 3 * (j - 1) := by omega

lemma e6 (j : ℕ) (hj : 1 ≤ j) : u0 (3 * j - 1) = j := by
  unfold u0
  rw [j5 j hj, Nat.mul_div_cancel_left (j - 1) (by decide : 0 < 3)]
  omega

lemma d6 (j : ℕ) (hj : 1 ≤ j) : s0 (3 * j - 1) = 0 := by
  unfold s0
  rw [j5 j hj]
  simp

lemma w6 (j : ℕ) (hj : 1 ≤ j) : u0 (3 * j) = j := by
  unfold u0
  have h : 3 * j - 2 = 1 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_div_right 1 (j - 1) (by decide : 0 < 3)]
  have : 1 / 3 = 0 := by decide
  rw [this]
  omega

lemma s4 (j : ℕ) (hj : 1 ≤ j) : s0 (3 * j) = 1 := by
  unfold s0
  have h : 3 * j - 2 = 1 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_mod_self_right]

lemma q6 (j : ℕ) (hj : 1 ≤ j) : u0 (3 * j + 1) = j := by
  unfold u0
  have h : 3 * j + 1 - 2 = 2 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_div_right 2 (j - 1) (by decide : 0 < 3)]
  have : 2 / 3 = 0 := by decide
  rw [this]
  omega

lemma a4 (j : ℕ) (hj : 1 ≤ j) : s0 (3 * j + 1) = 2 := by
  unfold s0
  have h : 3 * j + 1 - 2 = 2 + (j - 1) * 3 := by omega
  rw [h, Nat.add_mul_mod_self_right]

lemma d3 (r i : ℕ) (hi : i < 3 * r + 1) (h0 : i ≠ 0) (h1 : i ≠ 1)
    (ht1 : i ≠ 3 * r - 1) (ht2 : i ≠ 3 * r) : u0 i ≤ r - 1 := by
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
  unfold u0
  omega

lemma p7 {r i : ℕ} (hr : 1 ≤ r) (hle : u0 i ≤ r - 1) :
    2 * u0 i < 2 * r := by
  have hpos := s1 i
  omega

lemma n6 {r i : ℕ} (hr : 1 ≤ r) (hle : u0 i ≤ r - 1) :
    2 * u0 i - 2 < 2 * r := by
  have hpos := s1 i
  omega

lemma m6 {r i : ℕ} (hr : 1 ≤ r) (hle : u0 i ≤ r - 1) :
    2 * u0 i - 1 < 2 * r := by
  have hpos := s1 i
  omega

lemma q7 {r i : ℕ} (hr : 1 ≤ r) (hle : u0 i ≤ r - 1) :
    2 * u0 i + 1 < 2 * r := by
  have hpos := s1 i
  omega

def m0 (r : ℕ) (t : ℝ) (i k : ℕ) : ℝ :=
  if i = 0 then
    if k = 0 then 1 else 0
  else if i = 1 then
    if k = 1 then 1 else 0
  else if i = 3 * r - 1 then
    if k = 2 * r - 2 then -1 else 0
  else if i = 3 * r then
    if k = 2 * r - 1 then -1 else 0
  else if s0 i = 0 then
    if k = 2 * u0 i then 1
    else if k = 2 * u0 i - 2 then -t else 0
  else if s0 i = 1 then
    if k = 2 * u0 i then 1
    else if k = 2 * u0 i - 1 then -t else 0
  else
    let j := u0 i
    let coeff := t ^ (1 - (1 / 2 : ℝ) ^ j)
    if k = 2 * j + 1 then 1
    else if k = 2 * j - 2 then -coeff
    else if k = 2 * j - 1 then -coeff else 0

def e1 (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) : Space (2 * r) :=
  WithLp.toLp 2 (fun k : Fin (2 * r) => m0 r t i.val k.val)

def n0 (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) : ℝ :=
  if i.val = 0 then t ^ 2 else if i.val = 1 then t else 0

lemma x1 (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) (x : Space (2 * r)) :
    inner ℝ (e1 r t i) x = ∑ k : Fin (2 * r), m0 r t i.val k.val * x k := by
  simp only [e1, PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [Real.inner_apply]

lemma p1 {d : ℕ} (k0 : Fin d) (a : ℝ) (x : Space d) :
    ∑ k : Fin d, (if k = k0 then a else 0) * x k = a * x k0 := by
  rw [Finset.sum_eq_single k0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hk
    exact absurd (Finset.mem_univ k0) hk

lemma u4 {d : ℕ} (k1 k2 : Fin d) (hk : k1 ≠ k2) (a b : ℝ) (x : Space d) :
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
  rw [Finset.sum_congr rfl (fun k _ => hfun k), Finset.sum_add_distrib, p1, p1]

lemma a6 {d : ℕ} (k1 k2 k3 : Fin d) (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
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
    p1, p1, p1]

lemma a7 {d : ℕ} (k : Fin d) (n : ℕ) (hn : n < d) :
    (k.val = n) ↔ k = ⟨n, hn⟩ := by
  constructor
  · intro h
    exact Fin.ext h
  · intro h
    simp [h]

lemma d2 {r : ℕ} (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1)) (hi : i.val = 0)
    (k : Fin (2 * r)) (hk : k.val = 0) : inner ℝ (e1 r t i) x = x k := by
  rw [x1]
  have hform : ∀ j : Fin (2 * r), m0 r t i.val j.val = if j = k then 1 else 0 := by
    intro j
    have h0 : m0 r t 0 j.val = if j.val = 0 then 1 else 0 := by simp [m0]
    rw [hi, h0]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 0 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, p1]
  simp

lemma o3 {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1))
    (hi : i.val = 1) (k : Fin (2 * r)) (hk : k.val = 1) : inner ℝ (e1 r t i) x = x k := by
  rw [x1]
  have hform : ∀ j : Fin (2 * r), m0 r t i.val j.val = if j = k then 1 else 0 := by
    intro j
    have h1 : m0 r t 1 j.val = if j.val = 1 then 1 else 0 := by
      simp [m0]
    rw [hi, h1]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 1 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, p1]
  simp

lemma s2 {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1))
    (hi : i.val = 3 * r - 1) (k : Fin (2 * r)) (hk : k.val = 2 * r - 2) :
    inner ℝ (e1 r t i) x = -x k := by
  rw [x1]
  have hdis0 : i.val ≠ 0 := by omega
  have hdis1 : i.val ≠ 1 := by omega
  have hform : ∀ j : Fin (2 * r), m0 r t i.val j.val = if j = k then -1 else 0 := by
    intro j
    simp only [m0, if_neg hdis0, if_neg hdis1, if_pos hi]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 2 * r - 2 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, p1]
  simp

lemma a2 {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1))
    (hi : i.val = 3 * r) (k : Fin (2 * r)) (hk : k.val = 2 * r - 1) :
    inner ℝ (e1 r t i) x = -x k := by
  rw [x1]
  have hdis0 : i.val ≠ 0 := by omega
  have hdis1 : i.val ≠ 1 := by omega
  have hdisT : i.val ≠ 3 * r - 1 := by omega
  have hform : ∀ j : Fin (2 * r), m0 r t i.val j.val = if j = k then -1 else 0 := by
    intro j
    simp only [m0, if_neg hdis0, if_neg hdis1, if_neg hdisT, if_pos hi]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · have hjv : j.val ≠ 2 * r - 1 := by
        intro hv
        apply hj
        exact Fin.ext (hv.trans hk.symm)
      simp [hj, hjv]
  simp_rw [hform, p1]
  simp

lemma i3 {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (x : Space (2 * r)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 1) (i : Fin (3 * r + 1)) (hi : i.val = 3 * j - 1) (ku kp : Fin (2 * r))
    (hu : ku.val = 2 * j) (hp : kp.val = 2 * j - 2) :
    inner ℝ (e1 r t i) x = x ku - t * x kp := by
  rw [x1]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have ht1 : i.val ≠ 3 * r - 1 := by omega
  have ht2 : i.val ≠ 3 * r := by omega
  have hne : ku ≠ kp := by
    intro h
    apply_fun Fin.val at h
    omega
  have hform : ∀ k : Fin (2 * r), m0 r t i.val k.val =
      if k = ku then 1 else if k = kp then -t else 0 := by
    intro k
    simp only [m0, if_neg h0, if_neg h1, if_neg ht1, if_neg ht2]
    have hc : s0 i.val = 0 := by simpa [hi] using d6 j hj1
    have hl : u0 i.val = j := by simpa [hi] using e6 j hj1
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
  simp_rw [hform, u4 ku kp hne]
  ring

lemma u3 {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (x : Space (2 * r)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 1) (i : Fin (3 * r + 1)) (hi : i.val = 3 * j) (ku kp : Fin (2 * r))
    (hu : ku.val = 2 * j) (hp : kp.val = 2 * j - 1) :
    inner ℝ (e1 r t i) x = x ku - t * x kp := by
  rw [x1]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have ht1 : i.val ≠ 3 * r - 1 := by omega
  have ht2 : i.val ≠ 3 * r := by omega
  have hc0 : s0 i.val ≠ 0 := by
    have : s0 i.val = 1 := by simpa [hi] using s4 j hj1
    omega
  have hne : ku ≠ kp := by
    intro h
    apply_fun Fin.val at h
    omega
  have hform : ∀ k : Fin (2 * r), m0 r t i.val k.val =
      if k = ku then 1 else if k = kp then -t else 0 := by
    intro k
    simp only [m0, if_neg h0, if_neg h1, if_neg ht1, if_neg ht2, if_neg hc0]
    have hc : s0 i.val = 1 := by simpa [hi] using s4 j hj1
    have hl : u0 i.val = j := by simpa [hi] using w6 j hj1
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
  simp_rw [hform, u4 ku kp hne]
  ring

lemma y3 {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (x : Space (2 * r)) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ r - 1) (i : Fin (3 * r + 1)) (hi : i.val = 3 * j + 1)
    (kw ka kb : Fin (2 * r)) (hw : kw.val = 2 * j + 1) (ha : ka.val = 2 * j - 2)
    (hb : kb.val = 2 * j - 1) :
    inner ℝ (e1 r t i) x =
      x kw - t ^ (1 - (1 / 2 : ℝ) ^ j) * x ka - t ^ (1 - (1 / 2 : ℝ) ^ j) * x kb := by
  rw [x1]
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have ht1 : i.val ≠ 3 * r - 1 := by omega
  have ht2 : i.val ≠ 3 * r := by omega
  have hc0 : s0 i.val ≠ 0 := by
    have : s0 i.val = 2 := by simpa [hi] using a4 j hj1
    omega
  have hc1 : s0 i.val ≠ 1 := by
    have : s0 i.val = 2 := by simpa [hi] using a4 j hj1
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
  have hform : ∀ k : Fin (2 * r), m0 r t i.val k.val =
      if k = kw then 1 else if k = ka then -coeff else if k = kb then -coeff else 0 := by
    intro k
    simp only [m0, if_neg h0, if_neg h1, if_neg ht1, if_neg ht2, if_neg hc0, if_neg hc1]
    have hl : u0 i.val = j := by simpa [hi] using q6 j hj1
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
  simp_rw [hform, a6 kw ka kb h12 h13 h23]
  ring

/-! ### Coordinates, d0, anchor -/

def q0 {d : ℕ} (x : Space d) (k : ℕ) : ℝ :=
  if h : k < d then x ⟨k, h⟩ else 0

lemma o1 {d : ℕ} (x : Space d) (k : ℕ) (hk : k < d) :
    q0 x k = x ⟨k, hk⟩ := by
  unfold q0
  rw [dif_pos hk]

lemma e0 {d : ℕ} (x : Space d) (k : Fin d) : x k = q0 x k.val := by
  unfold q0
  rw [dif_pos k.isLt]

def d0 (r : ℕ) : Space (2 * r) :=
  WithLp.toLp 2 (fun k : Fin (2 * r) => if k.val = 0 then (1 : ℝ) else 0)

lemma p4 (r : ℕ) (t : ℝ) :
    d0 r = e1 r t ⟨0, by omega⟩ := by
  ext k
  simp [d0, e1, m0]

lemma i2 {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r)) :
    inner ℝ (d0 r) x = q0 x 0 := by
  rw [p4 r t, d2 t x ⟨0, by omega⟩ rfl ⟨0, by omega⟩ rfl, e0]

def j0 (r : ℕ) (t : ℝ) : Space (2 * r) :=
  WithLp.toLp 2 (fun _ : Fin (2 * r) => t⁻¹)

lemma w1 {r : ℕ} (t : ℝ) (k : ℕ) (hk : k < 2 * r) :
    q0 (j0 r t) k = t⁻¹ := by
  rw [o1 _ _ hk]
  simp [j0]

def u1 (t : ℝ) (k : ℕ) : ℝ := t ^ 2 * (2 * t) ^ k

def y1 (t : ℝ) (r : ℕ) : ℝ := t ^ 2 * (2 * t) ^ (2 * r)

def w0 (r : ℕ) (t : ℝ) (x : Space (2 * r)) (i : Fin (3 * r + 1)) : ℝ :=
  n0 r t i - inner ℝ (e1 r t i) x

/-! ### Feasible inequalities -/

lemma b6 {r : ℕ} {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i)
    (hr : 1 ≤ r) : q0 x 0 ≤ t ^ 2 := by
  have hle := hx ⟨0, by omega⟩
  rw [d2 t x ⟨0, by omega⟩ rfl ⟨0, by omega⟩ rfl, e0] at hle
  simpa [n0] using hle

lemma y5 {r : ℕ} {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i)
    (hr : 1 ≤ r) : q0 x 1 ≤ t := by
  have hle := hx ⟨1, by omega⟩
  rw [o3 hr t x ⟨1, by omega⟩ rfl ⟨1, by omega⟩ rfl, e0] at hle
  have hrhs : n0 r t ⟨1, by omega⟩ = t := by simp [n0]
  linarith

lemma v6 {r : ℕ} (hr : 1 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i) :
    0 ≤ q0 x (2 * r - 2) := by
  let i : Fin (3 * r + 1) := ⟨3 * r - 1, by omega⟩
  let k : Fin (2 * r) := ⟨2 * r - 2, by omega⟩
  have hle := hx i
  rw [s2 hr t x i rfl k rfl, e0 x k] at hle
  have hrhs : n0 r t i = 0 := by
    have hi : i.val = 3 * r - 1 := rfl
    simp only [n0, hi, if_neg (by omega : 3 * r - 1 ≠ 0), if_neg (by omega : 3 * r - 1 ≠ 1)]
  linarith

lemma c6 {r : ℕ} (hr : 1 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i) :
    0 ≤ q0 x (2 * r - 1) := by
  let i : Fin (3 * r + 1) := ⟨3 * r, by omega⟩
  let k : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
  have hle := hx i
  rw [a2 hr t x i rfl k rfl, e0 x k] at hle
  have hrhs : n0 r t i = 0 := by
    have hi : i.val = 3 * r := rfl
    simp only [n0, hi, if_neg (by omega : 3 * r ≠ 0), if_neg (by omega : 3 * r ≠ 1)]
  linarith

lemma f3 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r - 1) :
    q0 x (2 * j) ≤ t * q0 x (2 * j - 2) := by
  let i : Fin (3 * r + 1) := ⟨3 * j - 1, by omega⟩
  let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
  let kp : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
  have hle := hx i
  rw [i3 hr t x j hj1 hj2 i rfl ku kp rfl rfl, e0 x ku, e0 x kp] at hle
  have hrhs : n0 r t i = 0 := by
    have hi : i.val = 3 * j - 1 := rfl
    simp only [n0, hi, if_neg (by omega : 3 * j - 1 ≠ 0), if_neg (by omega : 3 * j - 1 ≠ 1)]
  linarith

lemma t5 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r - 1) :
    q0 x (2 * j) ≤ t * q0 x (2 * j - 1) := by
  let i : Fin (3 * r + 1) := ⟨3 * j, by omega⟩
  let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
  let kp : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
  have hle := hx i
  rw [u3 hr t x j hj1 hj2 i rfl ku kp rfl rfl, e0 x ku, e0 x kp] at hle
  have hrhs : n0 r t i = 0 := by
    have hi : i.val = 3 * j := rfl
    simp only [n0, hi, if_neg (by omega : 3 * j ≠ 0), if_neg (by omega : 3 * j ≠ 1)]
  linarith

lemma e5 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r - 1) :
    q0 x (2 * j + 1) ≤
      t ^ (1 - (1 / 2 : ℝ) ^ j) * (q0 x (2 * j - 2) + q0 x (2 * j - 1)) := by
  let i : Fin (3 * r + 1) := ⟨3 * j + 1, by omega⟩
  let kw : Fin (2 * r) := ⟨2 * j + 1, by omega⟩
  let ka : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
  let kb : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
  have hle := hx i
  rw [y3 hr t x j hj1 hj2 i rfl kw ka kb rfl rfl rfl, e0 x kw,
    e0 x ka, e0 x kb] at hle
  have hrhs : n0 r t i = 0 := by
    have hi : i.val = 3 * j + 1 := rfl
    simp only [n0, hi, if_neg (by omega : 3 * j + 1 ≠ 0), if_neg (by omega : 3 * j + 1 ≠ 1)]
  linarith

lemma p6 {t : ℝ} (ht : 1 ≤ t) (j : ℕ) :
    t ^ (1 - (1 / 2 : ℝ) ^ j) ≤ t := by
  have hexp : 1 - (1 / 2 : ℝ) ^ j ≤ 1 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht hexp

lemma h5 {r : ℕ} {t : ℝ} (ht : 1 ≤ t) (i k : ℕ) : |m0 r t i k| ≤ t := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  dsimp only [m0]
  split_ifs
  all_goals
    first
    | (simp only [abs_zero]; linarith)
    | (simp only [abs_one]; linarith)
    | (simp only [abs_neg, abs_one]; linarith)
    | (simp only [abs_neg, abs_of_nonneg ht0]; linarith)
    | (simp only [abs_neg, abs_of_nonneg (Real.rpow_nonneg ht0 _)]; exact p6 ht _)

lemma e7 (t : ℝ) (ht : 1 < t) (m : ℕ) : t * u1 t m ≤ u1 t (m + 2) := by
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
  unfold u1
  calc
    t * (t ^ 2 * (2 * t) ^ m) = t ^ 3 * (2 * t) ^ m := by ring
    _ ≤ (4 * t ^ 4) * (2 * t) ^ m := mul_le_mul_of_nonneg_right hcoef hnn
    _ = t ^ 2 * ((2 * t) ^ m * (2 * t) ^ 2) := by rw [hsq]; ring
    _ = t ^ 2 * (2 * t) ^ (m + 2) := by rw [← hpow]

lemma s7 (t : ℝ) (ht : 1 < t) (m : ℕ) :
    t * (u1 t m + u1 t (m + 1)) ≤ u1 t (m + 3) := by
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
  unfold u1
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

lemma n2 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 0 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i) :
    ∀ k, k < 2 * r → 0 ≤ q0 x k := by
  have aux : ∀ n, (∀ m < n, ∀ k, k < 2 * r → 2 * r - k = m → 0 ≤ q0 x k) →
      ∀ k, k < 2 * r → 2 * r - k = n → 0 ≤ q0 x k := by
    intro n ih k hk hn
    by_cases hV : k = 2 * r - 1
    · rw [hV]
      exact c6 (by omega) hx
    · by_cases hU : k = 2 * r - 2
      · rw [hU]
        exact v6 (by omega) hx
      · by_cases hE : Even k
        · rcases hE with ⟨j, hj⟩
          have hk2 : k = 2 * j := by simpa [Nat.two_mul] using hj
          have hstep := f3 hr hx (j + 1) (by omega) (by omega)
          have hpos : 0 ≤ q0 x (k + 2) :=
            ih (2 * r - (k + 2)) (by omega) (k + 2) (by omega) rfl
          have hA : 2 * (j + 1) = k + 2 := by omega
          have hB : 2 * (j + 1) - 2 = k := by omega
          have hstep' : q0 x (k + 2) ≤ t * q0 x k := by
            simpa [hA, hB] using hstep
          nlinarith
        · have hO : Odd k := Nat.not_even_iff_odd.mp hE
          rcases hO with ⟨j, hj⟩
          have hstep := t5 hr hx (j + 1) (by omega) (by omega)
          have hpos : 0 ≤ q0 x (k + 1) :=
            ih (2 * r - (k + 1)) (by omega) (k + 1) (by omega) rfl
          have hA : 2 * (j + 1) = k + 1 := by omega
          have hB : 2 * (j + 1) - 1 = k := by omega
          have hstep' : q0 x (k + 1) ≤ t * q0 x k := by
            simpa [hA, hB] using hstep
          nlinarith
  intro k hk
  exact Nat.strong_induction_on
    (p := fun n => ∀ k, k < 2 * r → 2 * r - k = n → 0 ≤ q0 x k)
    (2 * r - k) aux k hk rfl

lemma x5 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i) :
    ∀ k, k < 2 * r → q0 x k ≤ u1 t k := by
  have aux : ∀ k, (∀ m < k, m < 2 * r → q0 x m ≤ u1 t m) →
      k < 2 * r → q0 x k ≤ u1 t k := by
    intro k ih hk
    by_cases h0 : k = 0
    · rw [h0]
      rw [show u1 t 0 = t ^ 2 by simp [u1]]
      exact b6 hx (by omega)
    · by_cases h1 : k = 1
      · rw [h1]
        have hv := y5 hx (by omega)
        have hgrow : t ≤ u1 t 1 := by
          unfold u1
          have : (1 : ℝ) ≤ 2 * t ^ 2 := by nlinarith
          nlinarith
        linarith
      · by_cases hE : Even k
        · rcases hE with ⟨j, hj⟩
          have hk2 : k = 2 * j := by simpa [Nat.two_mul] using hj
          have hstep := f3 hr hx j (by omega) (by omega)
          have hprev : q0 x (2 * j - 2) ≤ u1 t (2 * j - 2) := by
            apply ih (2 * j - 2) (by omega) (by omega)
          have hmul : t * q0 x (2 * j - 2) ≤ t * u1 t (2 * j - 2) := by
            exact mul_le_mul_of_nonneg_left hprev (by linarith)
          have hidx : 2 * j - 2 + 2 = k := by omega
          have hgrow := e7 t ht (2 * j - 2)
          have hgrow' : t * u1 t (2 * j - 2) ≤ u1 t k := by
            simpa [hidx] using hgrow
          have hstep' : q0 x k ≤ t * q0 x (2 * j - 2) := by
            simpa [hk2] using hstep
          linarith
        · have hO : Odd k := Nat.not_even_iff_odd.mp hE
          rcases hO with ⟨j, hj⟩
          have hstep := e5 hr hx j (by omega) (by omega)
          have hA : q0 x (2 * j - 2) ≤ u1 t (2 * j - 2) :=
            ih (2 * j - 2) (by omega) (by omega)
          have hB : q0 x (2 * j - 1) ≤ u1 t (2 * j - 1) :=
            ih (2 * j - 1) (by omega) (by omega)
          set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j)
          have ht0 : 0 ≤ coeff := Real.rpow_nonneg (by linarith) _
          have hcoeff : coeff ≤ t := p6 (le_of_lt ht) j
          have hsum : q0 x (2 * j - 2) + q0 x (2 * j - 1) ≤
              u1 t (2 * j - 2) + u1 t (2 * j - 1) := by linarith
          have hnnG : 0 ≤ u1 t (2 * j - 2) + u1 t (2 * j - 1) := by
            unfold u1
            positivity
          have hstep' : q0 x k ≤ coeff *
              (q0 x (2 * j - 2) + q0 x (2 * j - 1)) := by
            simpa [hj] using hstep
          have h1 : coeff * (q0 x (2 * j - 2) + q0 x (2 * j - 1)) ≤
              coeff * (u1 t (2 * j - 2) + u1 t (2 * j - 1)) :=
            mul_le_mul_of_nonneg_left hsum ht0
          have h2 : coeff * (u1 t (2 * j - 2) + u1 t (2 * j - 1)) ≤
              t * (u1 t (2 * j - 2) + u1 t (2 * j - 1)) :=
            mul_le_mul_of_nonneg_right hcoeff hnnG
          have hidx : 2 * j - 2 + 3 = k := by omega
          have hsucc : 2 * j - 2 + 1 = 2 * j - 1 := by omega
          have h3 : t * (u1 t (2 * j - 2) + u1 t (2 * j - 1)) ≤ u1 t k := by
            have hw := s7 t ht (2 * j - 2)
            rw [hsucc, hidx] at hw
            exact hw
          linarith
  intro k hk
  exact Nat.strong_induction_on k (fun k ih hk => aux k ih hk) hk

lemma f6 {t : ℝ} (ht : 1 < t) (r k : ℕ) (hk : k ≤ 2 * r) :
    u1 t k ≤ y1 t r := by
  unfold u1 y1
  have hbase : (1 : ℝ) ≤ 2 * t := by linarith
  have hpow : (2 * t) ^ k ≤ (2 * t) ^ (2 * r) := pow_le_pow_right₀ hbase hk
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

lemma w4 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i)
    (k : ℕ) (hk : k < 2 * r) : |q0 x k| ≤ y1 t r := by
  rw [abs_of_nonneg (n2 hr (by linarith) hx k hk)]
  exact (x5 hr ht hx k hk).trans (f6 ht r k (by omega))

lemma a5 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i) :
    ‖x‖ ≤ Real.sqrt (↑(2 * r)) * y1 t r := by
  set B := y1 t r
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin (2 * r), ‖x i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin (2 * r) => ℝ) x
  have hterm : ∀ i : Fin (2 * r), ‖x i‖ ^ 2 ≤ B ^ 2 := by
    intro i
    have habs : ‖x i‖ ≤ B := by
      rw [Real.norm_eq_abs, e0]
      exact w4 hr ht hx i.val i.isLt
    exact pow_le_pow_left₀ (norm_nonneg _) habs 2
  have hsumle : ∑ i : Fin (2 * r), ‖x i‖ ^ 2 ≤ ↑(2 * r) * B ^ 2 := by
    have hle : ∑ i : Fin (2 * r), ‖x i‖ ^ 2 ≤ ∑ i : Fin (2 * r), B ^ 2 :=
      Finset.sum_le_sum (fun i _ => hterm i)
    have hconst : ∑ i : Fin (2 * r), B ^ 2 = ↑(2 * r) * B ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hB : (0 : ℝ) ≤ B := by
    unfold B y1
    positivity
  have hR : ‖x‖ ^ 2 ≤ (Real.sqrt (↑(2 * r)) * B) ^ 2 := by
    have : (Real.sqrt (↑(2 * r)) * B) ^ 2 = ↑(2 * r) * B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ↑(2 * r))]
    linarith
  exact le_of_sq_le_sq hR (mul_nonneg (Real.sqrt_nonneg _) hB)

lemma x2 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) :
    IsCompact {x : Space (2 * r) | ∀ i, inner ℝ (e1 r t i) x ≤ n0 r t i} := by
  haveI : ProperSpace (Space (2 * r)) := FiniteDimensional.proper ℝ _
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [show {x : Space (2 * r) | ∀ i, inner ℝ (e1 r t i) x ≤ n0 r t i} =
        ⋂ i, {x | inner ℝ (e1 r t i) x ≤ n0 r t i} by ext x; simp]
    refine isClosed_iInter ?_
    intro i
    exact isClosed_le (Continuous.inner continuous_const continuous_id) continuous_const
  · apply (Metric.isBounded_closedBall (x := (0 : Space (2 * r)))
      (r := Real.sqrt (↑(2 * r)) * y1 t r)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact a5 hr ht hx

lemma g4 (i : ℕ) (hk : s0 i = 0) (hi : 2 ≤ i) :
    i = 3 * u0 i - 1 := by
  have h := Nat.div_add_mod (i - 2) 3
  unfold s0 u0 at *
  omega

lemma f4 (i : ℕ) (hk : s0 i = 1) (hi : 2 ≤ i) :
    i = 3 * u0 i := by
  have h := Nat.div_add_mod (i - 2) 3
  unfold s0 u0 at *
  omega

lemma d4 (i : ℕ) (hk : s0 i = 2) (hi : 2 ≤ i) :
    i = 3 * u0 i + 1 := by
  have h := Nat.div_add_mod (i - 2) 3
  unfold s0 u0 at *
  omega

lemma l3 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) :
    ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) (j0 r t) < n0 r t i := by
  intro i
  set a := j0 r t
  have ht0 : 0 < t := by linarith
  have hε : 0 < t⁻¹ := by positivity
  have hε1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have ht2 : (1 : ℝ) < t ^ 2 := by nlinarith
  have hcancel : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
  by_cases h0 : i.val = 0
  · have hinner : inner ℝ (e1 r t i) a = t⁻¹ := by
      rw [d2 t a i h0 ⟨0, by omega⟩ rfl, e0, w1 t 0 (by omega)]
    rw [hinner]
    have hrhs : n0 r t i = t ^ 2 := by simp [n0, h0]
    linarith
  · by_cases h1 : i.val = 1
    · have hinner : inner ℝ (e1 r t i) a = t⁻¹ := by
        rw [o3 (by omega) t a i h1 ⟨1, by omega⟩ rfl, e0,
          w1 t 1 (by omega)]
      rw [hinner]
      have hrhs : n0 r t i = t := by simp [n0, h0, h1]
      linarith
    · by_cases ht1 : i.val = 3 * r - 1
      · have hinner : inner ℝ (e1 r t i) a = -t⁻¹ := by
          rw [s2 (by omega) t a i ht1 ⟨2 * r - 2, by omega⟩ rfl, e0,
            w1 t (2 * r - 2) (by omega)]
        rw [hinner]
        have hrhs : n0 r t i = 0 := by simp only [n0, if_neg h0, if_neg h1]
        linarith
      · by_cases ht2 : i.val = 3 * r
        · have hinner : inner ℝ (e1 r t i) a = -t⁻¹ := by
            rw [a2 (by omega) t a i ht2 ⟨2 * r - 1, by omega⟩ rfl, e0,
              w1 t (2 * r - 1) (by omega)]
          rw [hinner]
          have hrhs : n0 r t i = 0 := by simp only [n0, if_neg h0, if_neg h1]
          linarith
        · have hj2 : u0 i.val ≤ r - 1 :=
            d3 r i.val i.isLt h0 h1 ht1 ht2
          have hj1 : 1 ≤ u0 i.val := s1 i.val
          set j := u0 i.val
          have hi2 : 2 ≤ i.val := by omega
          have hklt : s0 i.val < 3 := by
            unfold s0
            exact Nat.mod_lt _ (by decide)
          have hrhs : n0 r t i = 0 := by simp only [n0, if_neg h0, if_neg h1]
          rcases (show s0 i.val = 0 ∨ s0 i.val = 1 ∨ s0 i.val = 2 by omega)
            with hk0 | hk1 | hk2
          · have hieq : i.val = 3 * j - 1 := by simpa [j] using g4 i.val hk0 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            have hinner := i3 hr t a j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, e0 a ku, e0 a kp, w1 t (2 * j) (by omega),
              w1 t (2 * j - 2) (by omega), hrhs]
            linarith
          · have hieq : i.val = 3 * j := by simpa [j] using f4 i.val hk1 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := u3 hr t a j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, e0 a ku, e0 a kp, w1 t (2 * j) (by omega),
              w1 t (2 * j - 1) (by omega), hrhs]
            linarith
          · have hieq : i.val = 3 * j + 1 := by simpa [j] using d4 i.val hk2 hi2
            let kw : Fin (2 * r) := ⟨2 * j + 1, by omega⟩
            let ka : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            let kb : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := y3 hr t a j hj1 hj2 i hieq kw ka kb rfl rfl rfl
            rw [hinner, e0 a kw, e0 a ka, e0 a kb,
              w1 t (2 * j + 1) (by omega), w1 t (2 * j - 2) (by omega),
              w1 t (2 * j - 1) (by omega), hrhs]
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

lemma i7 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i)
    (i : Fin (3 * r + 1)) :
    w0 r t x i ≤ t ^ 2 + ↑(2 * r) * t * y1 t r := by
  have habs : |inner ℝ (e1 r t i) x| ≤ ↑(2 * r) * t * y1 t r := by
    rw [x1]
    have h1 : |∑ k : Fin (2 * r), m0 r t i.val k.val * x k| ≤
        ∑ k : Fin (2 * r), |m0 r t i.val k.val * x k| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k : Fin (2 * r), |m0 r t i.val k.val * x k| =
        ∑ k : Fin (2 * r), |m0 r t i.val k.val| * |x k| := by
      simp [abs_mul]
    have h3 : ∑ k : Fin (2 * r), |m0 r t i.val k.val| * |x k| ≤
        ∑ k : Fin (2 * r), t * y1 t r := by
      apply Finset.sum_le_sum
      intro k _
      have hrow := h5 (r := r) (le_of_lt ht) i.val k.val
      have hxk : |x k| ≤ y1 t r := by
        rw [e0]
        exact w4 hr ht hx k.val k.isLt
      exact mul_le_mul hrow hxk (abs_nonneg _) (by linarith)
    have h4 : ∑ k : Fin (2 * r), t * y1 t r = ↑(2 * r) * (t * y1 t r) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hrhs : n0 r t i ≤ t ^ 2 := by
    simp only [n0]
    split_ifs <;> nlinarith
  have hneg : -(inner ℝ (e1 r t i) x) ≤ |inner ℝ (e1 r t i) x| := neg_le_abs _
  unfold w0
  linarith

/-! ### Logarithmic p0 -/

def y0 (r : ℕ) (t : ℝ) : Set (Space (2 * r)) :=
  strictRegion (e1 r t) (n0 r t)

def j2 (r : ℕ) (t : ℝ) : Set (Space (2 * r)) :=
  {x | ∀ i : Fin (3 * r + 1), inner ℝ (e1 r t i) x ≤ n0 r t i}

lemma a1 {r : ℕ} (t : ℝ) : y0 r t ⊆ j2 r t := by
  intro x hx i
  exact le_of_lt (hx i)

lemma i5 {r : ℕ} (t : ℝ) : IsOpen (y0 r t) := by
  have hset : y0 r t =
      ⋂ i, {x : Space (2 * r) | inner ℝ (e1 r t i) x < n0 r t i} := by
    ext x
    simp [y0, strictRegion]
  rw [hset]
  refine isOpen_iInter_of_finite ?_
  intro i
  exact isOpen_lt (Continuous.inner continuous_const continuous_id) continuous_const

lemma b2 (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) :
    Continuous fun x : Space (2 * r) => w0 r t x i := by
  unfold w0
  exact continuous_const.sub (Continuous.inner continuous_const continuous_id)

def p0 (r : ℕ) (t μ : ℝ) (x : Space (2 * r)) : ℝ :=
  inner ℝ (d0 r) x - μ * ∑ i : Fin (3 * r + 1), log (w0 r t x i)

lemma c2 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : x ∈ j2 r t) : 0 ≤ inner ℝ (d0 r) x := by
  rw [i2 (by omega) t x]
  exact n2 hr (by linarith) hx 0 (by omega)

noncomputable def d1 (r : ℕ) (t : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (3 * r + 1))).inf'
    Finset.univ_nonempty (fun i => w0 r t (j0 r t) i)

lemma v3 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) :
    0 < d1 r t := by
  rw [d1, Finset.lt_inf'_iff]
  intro i _
  have h := l3 hr ht i
  unfold w0
  linarith

lemma t4 {r : ℕ} (t : ℝ) (i : Fin (3 * r + 1)) :
    d1 r t ≤ w0 r t (j0 r t) i := by
  unfold d1
  exact Finset.inf'_le (fun i : Fin (3 * r + 1) => w0 r t (j0 r t) i)
    (Finset.mem_univ i)

def q2 (r : ℕ) (t : ℝ) : ℝ :=
  t ^ 2 + ↑(2 * r) * t * y1 t r

lemma m5 {t : ℝ} (ht : 1 < t) (r : ℕ) : 0 < q2 r t := by
  unfold q2 y1
  positivity

lemma n5 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {x : Space (2 * r)}
    (hx : x ∈ j2 r t) (i : Fin (3 * r + 1)) :
    w0 r t x i ≤ q2 r t := by
  simpa [q2] using i7 hr ht hx i

noncomputable def x0 (r : ℕ) (t μ : ℝ) : ℝ :=
  min (d1 r t)
    (exp (-p0 r t μ (j0 r t) / μ -
      (↑(3 * r + 1) - 1) * log (q2 r t) - 1))

lemma e2 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (_hμ : 0 < μ) :
    0 < x0 r t μ := by
  unfold x0
  exact lt_min (v3 hr ht) (exp_pos _)

def j1 (r : ℕ) (t μ : ℝ) : Set (Space (2 * r)) :=
  {x | ∀ i : Fin (3 * r + 1), x0 r t μ ≤ w0 r t x i}

lemma e3 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    j0 r t ∈ j1 r t μ := by
  intro i
  exact le_trans (min_le_left _ _) (t4 t i)

lemma p2 {r : ℕ} {t μ : ℝ} (hδ : 0 < x0 r t μ) :
    j1 r t μ ⊆ y0 r t := by
  intro x hx i
  have hpos : 0 < w0 r t x i := lt_of_lt_of_le hδ (hx i)
  unfold w0 at hpos
  linarith

lemma z3 {r : ℕ} {t μ : ℝ} (hδ : 0 < x0 r t μ) :
    j1 r t μ ⊆ j2 r t :=
  (p2 hδ).trans (a1 t)

lemma p5 {r : ℕ} (t μ : ℝ) : IsClosed (j1 r t μ) := by
  rw [show j1 r t μ = ⋂ i, {x | x0 r t μ ≤ w0 r t x i} by
    ext x; simp [j1]]
  refine isClosed_iInter ?_
  intro i
  exact isClosed_le continuous_const (b2 r t i)

lemma m4 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    IsCompact (j1 r t μ) := by
  exact (x2 hr ht).of_isClosed_subset (p5 t μ)
    (z3 (e2 hr ht hμ))

lemma z2 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ}
    (hμ : 0 < μ) : ContinuousOn (p0 r t μ) (j1 r t μ) := by
  have hδ : 0 < x0 r t μ := e2 hr ht hμ
  have hlog : ContinuousOn (fun x => ∑ i : Fin (3 * r + 1), log (w0 r t x i))
      (j1 r t μ) :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      ((b2 r t i).continuousOn).log fun x hx =>
        (lt_of_lt_of_le hδ (hx i)).ne'
  unfold p0
  exact (Continuous.inner continuous_const continuous_id).continuousOn.sub
    (continuousOn_const.mul hlog)

lemma c3 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    ∃ x : Space (2 * r), x ∈ y0 r t ∧
      IsMinOn (fun y => inner ℝ (d0 r) y -
        μ * ∑ i : Fin (3 * r + 1), log (n0 r t i - inner ℝ (e1 r t i) y))
        (y0 r t) x := by
  have hδ : 0 < x0 r t μ := e2 hr ht hμ
  have hK : (j1 r t μ).Nonempty := ⟨j0 r t, e3 hr ht hμ⟩
  obtain ⟨x, hxK, hxMin⟩ := (m4 hr ht hμ).exists_isMinOn hK
    (z2 hr ht hμ)
  have hxS : x ∈ y0 r t := p2 hδ hxK
  rw [IsMinOn, IsMinFilter, Filter.Eventually, Filter.mem_principal] at hxMin
  have hanchor : p0 r t μ x ≤ p0 r t μ (j0 r t) :=
    hxMin (e3 hr ht hμ)
  have hUpos : 0 < q2 r t := m5 ht r
  have houtside : ∀ y ∈ y0 r t, y ∉ j1 r t μ →
      p0 r t μ (j0 r t) < p0 r t μ y := by
    intro y hy hyK
    have hyC : y ∈ j2 r t := a1 t hy
    have hypos : ∀ i, 0 < w0 r t y i := by
      intro i
      have hlt : inner ℝ (e1 r t i) y < n0 r t i := by simpa [y0, strictRegion] using hy i
      unfold w0
      linarith
    obtain ⟨j, hj⟩ : ∃ j : Fin (3 * r + 1), w0 r t y j < x0 r t μ := by
      by_contra hnone
      push_neg at hnone
      exact hyK hnone
    set nR : ℝ := ↑(3 * r + 1)
    set U := q2 r t
    set Aexp : ℝ := log (w0 r t y j) + (nR - 1) * log U
    have hlogj : log (w0 r t y j) < log (x0 r t μ) :=
      log_lt_log (hypos j) hj
    have hδle : x0 r t μ ≤
        exp (-p0 r t μ (j0 r t) / μ - (nR - 1) * log U - 1) := by
      simpa [x0, nR, U] using min_le_right (d1 r t)
        (exp (-p0 r t μ (j0 r t) / μ - (↑(3 * r + 1) - 1) * log (q2 r t) - 1))
    have hlogδ : log (x0 r t μ) ≤
        -p0 r t μ (j0 r t) / μ - (nR - 1) * log U - 1 := by
      have hlogle := log_le_log hδ hδle
      simpa [log_exp] using hlogle
    have hrest : ∑ i ∈ Finset.univ.erase j, log (w0 r t y i) ≤
        ∑ i ∈ Finset.univ.erase j, log U := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact log_le_log (hypos i) (n5 hr ht hyC i)
    have hcard : ↑((Finset.univ.erase j).card) = nR - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have hsub : (1 : ℕ) ≤ 3 * r + 1 := by omega
      rw [Nat.cast_sub hsub]
      simp [nR]
    have hconst : ∑ i ∈ Finset.univ.erase j, log U = (nR - 1) * log U := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => log (w0 r t y i))
      (Finset.mem_univ j)
    have hsumle : ∑ i : Fin (3 * r + 1), log (w0 r t y i) ≤ Aexp := by
      rw [← hsplit]
      have : ∑ i ∈ Finset.univ.erase j, log (w0 r t y i) ≤ (nR - 1) * log U := by
        linarith
      simp [Aexp]
      linarith
    have hobj : 0 ≤ inner ℝ (d0 r) y := c2 hr ht hyC
    have hlow : -μ * ∑ i : Fin (3 * r + 1), log (w0 r t y i) ≤ p0 r t μ y := by
      unfold p0
      linarith
    have hmul : -μ * Aexp ≤ -μ * ∑ i : Fin (3 * r + 1), log (w0 r t y i) :=
      mul_le_mul_of_nonpos_left hsumle (by linarith : -μ ≤ 0)
    have hAδ : Aexp < log (x0 r t μ) + (nR - 1) * log U := by
      simp [Aexp]
      linarith
    have hstrict : -μ * (log (x0 r t μ) + (nR - 1) * log U) < -μ * Aexp :=
      mul_lt_mul_of_neg_left hAδ (by linarith : -μ < 0)
    have hbound : p0 r t μ (j0 r t) + μ ≤
        -μ * (log (x0 r t μ) + (nR - 1) * log U) := by
      have hlin : log (x0 r t μ) + (nR - 1) * log U ≤
          -p0 r t μ (j0 r t) / μ - 1 := by
        linarith
      have hneg : -μ * (-p0 r t μ (j0 r t) / μ - 1) ≤
          -μ * (log (x0 r t μ) + (nR - 1) * log U) :=
        mul_le_mul_of_nonpos_left hlin (by linarith : -μ ≤ 0)
      have hrewrite : -μ * (-p0 r t μ (j0 r t) / μ - 1) =
          p0 r t μ (j0 r t) + μ := by
        field_simp [hμ.ne']
        ring
      linarith
    linarith
  have hglob : IsMinOn (p0 r t μ) (y0 r t) x := by
    rw [IsMinOn, IsMinFilter, Filter.Eventually, Filter.mem_principal]
    intro y hy
    by_cases hyK : y ∈ j1 r t μ
    · exact hxMin hyK
    · exact le_of_lt (hanchor.trans_lt (houtside y hy hyK))
  have hfun : p0 r t μ = fun y => inner ℝ (d0 r) y -
      μ * ∑ i : Fin (3 * r + 1), log (n0 r t i - inner ℝ (e1 r t i) y) := by
    ext y
    simp [p0, w0]
  rw [hfun] at hglob
  exact ⟨x, hxS, hglob⟩

lemma a3 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ) :
    ∃ x : Space (2 * r), x ∈ y0 r t ∧ IsMinOn (p0 r t μ) (y0 r t) x := by
  obtain ⟨x, hx, hmin⟩ := c3 hr ht hμ
  refine ⟨x, hx, ?_⟩
  have hfun : p0 r t μ = fun y => inner ℝ (d0 r) y -
      μ * ∑ i : Fin (3 * r + 1), log (n0 r t i - inner ℝ (e1 r t i) y) := by
    ext y
    simp [p0, w0]
  rw [hfun]
  exact hmin

lemma i1 {r : ℕ} {t : ℝ} {x : Space (2 * r)} (hx : x ∈ y0 r t)
    (i : Fin (3 * r + 1)) : 0 < w0 r t x i := by
  have hlt : inner ℝ (e1 r t i) x < n0 r t i := by
    simpa [y0, strictRegion] using hx i
  unfold w0
  linarith

lemma b5 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ y0 r t)
    (hmin : IsMinOn (p0 r t μ) (y0 r t) x) (v : Space (2 * r)) :
    inner ℝ (d0 r) v +
      ∑ i : Fin (3 * r + 1), (μ / w0 r t x i) * inner ℝ (e1 r t i) v = 0 := by
  have hloc : IsLocalMin (p0 r t μ) x :=
    hmin.isLocalMin ((i5 t).mem_nhds hx)
  let g : ℝ → Space (2 * r) := fun s => x + s • v
  have hg0 : g 0 = x := by simp [g, zero_smul]
  have hgcont : Continuous g :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hloc0 : IsLocalMin (p0 r t μ) (g 0) := by simpa [hg0] using hloc
  have hgloc : IsLocalMin (p0 r t μ ∘ g) 0 :=
    hloc0.comp_continuous hgcont.continuousAt
  have hpath : HasDerivAt g v 0 := by
    have hsmul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (hasDerivAt_const_add_iff x).2 hsmul
  have hobj : HasDerivAt (fun s => inner ℝ (d0 r) (g s)) (inner ℝ (d0 r) v) 0 := by
    have h := HasDerivAt.inner ℝ (hasDerivAt_const 0 (d0 r)) hpath
    simp [inner_zero_left] at h
    exact h
  have hslack : ∀ i, HasDerivAt (fun s => w0 r t (g s) i)
      (-inner ℝ (e1 r t i) v) 0 := by
    intro i
    have hc := hasDerivAt_const (0 : ℝ) (n0 r t i)
    have hi := HasDerivAt.inner ℝ (hasDerivAt_const 0 (e1 r t i)) hpath
    have hs := hc.sub hi
    simp [w0, inner_zero_left] at hs
    exact hs
  have hpos : ∀ i, 0 < w0 r t x i := fun i => i1 hx i
  have hlog : ∀ i, HasDerivAt (fun s => log (w0 r t (g s) i))
      ((-inner ℝ (e1 r t i) v) / w0 r t x i) 0 := by
    intro i
    have hne : w0 r t (g 0) i ≠ 0 := by
      rw [hg0]
      exact (hpos i).ne'
    have h := (hslack i).log hne
    rw [hg0] at h
    exact h
  have hsum : HasDerivAt (fun s => ∑ i : Fin (3 * r + 1), log (w0 r t (g s) i))
      (∑ i : Fin (3 * r + 1), (-inner ℝ (e1 r t i) v) / w0 r t x i) 0 :=
    HasDerivAt.fun_sum fun i _ => hlog i
  have hbar : HasDerivAt (fun s => p0 r t μ (g s))
      (inner ℝ (d0 r) v -
        μ * ∑ i : Fin (3 * r + 1), (-inner ℝ (e1 r t i) v) / w0 r t x i) 0 := by
    unfold p0
    exact hobj.sub (hsum.const_mul μ)
  have hzero := hgloc.hasDerivAt_eq_zero hbar
  have hrewrite : inner ℝ (d0 r) v -
      μ * ∑ i : Fin (3 * r + 1), (-inner ℝ (e1 r t i) v) / w0 r t x i =
      inner ℝ (d0 r) v +
        ∑ i : Fin (3 * r + 1), (μ / w0 r t x i) * inner ℝ (e1 r t i) v := by
    have hneg : ∑ i : Fin (3 * r + 1), (-inner ℝ (e1 r t i) v) / w0 r t x i =
        -(∑ i : Fin (3 * r + 1), inner ℝ (e1 r t i) v / w0 r t x i) := by
      simp [neg_div, Finset.sum_neg_distrib]
    rw [hneg]
    have h1 : inner ℝ (d0 r) v -
        μ * -(∑ i : Fin (3 * r + 1), inner ℝ (e1 r t i) v / w0 r t x i) =
        inner ℝ (d0 r) v +
          μ * ∑ i : Fin (3 * r + 1), inner ℝ (e1 r t i) v / w0 r t x i := by
      ring
    rw [h1, Finset.mul_sum]
    refine congrArg (fun s => inner ℝ (d0 r) v + s) ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    field_simp [(hpos i).ne']
  linarith

lemma z6 (r : ℕ) (t : ℝ) (i : Fin (3 * r + 1)) :
    w0 r t 0 i = n0 r t i := by
  simp [w0, inner_zero_right]

lemma x6 {r : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : Fin (3 * r + 1)) : 0 ≤ n0 r t i := by
  simp only [n0]
  split_ifs <;> nlinarith

lemma w3 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ y0 r t)
    (hmin : IsMinOn (p0 r t μ) (y0 r t) x) (z : Space (2 * r)) :
    ∑ i : Fin (3 * r + 1), w0 r t z i / w0 r t x i =
      ↑(3 * r + 1) + (inner ℝ (d0 r) z - inner ℝ (d0 r) x) / μ := by
  have hv := b5 hr ht hμ hx hmin (z - x)
  have hpair : ∀ i, inner ℝ (e1 r t i) (z - x) =
      w0 r t x i - w0 r t z i := by
    intro i
    rw [inner_sub_right]
    unfold w0
    ring
  rw [inner_sub_right] at hv
  simp only [hpair] at hv
  have hterm : ∀ i, (μ / w0 r t x i) * (w0 r t x i - w0 r t z i) =
      μ - μ * w0 r t z i / w0 r t x i := by
    intro i
    field_simp [(i1 hx i).ne']
  simp only [hterm] at hv
  have hsplit : ∑ i : Fin (3 * r + 1), (μ - μ * w0 r t z i / w0 r t x i) =
      ↑(3 * r + 1) * μ - μ * ∑ i : Fin (3 * r + 1), w0 r t z i / w0 r t x i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    ring
  rw [hsplit] at hv
  field_simp [hμ.ne'] at hv ⊢
  linarith

lemma d5 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ y0 r t)
    (hmin : IsMinOn (p0 r t μ) (y0 r t) x) :
    q0 x 0 ≤ ↑(3 * r + 1) * μ := by
  have hsum := w3 hr ht hμ hx hmin 0
  have hnn : 0 ≤ ∑ i : Fin (3 * r + 1), w0 r t 0 i / w0 r t x i := by
    refine Finset.sum_nonneg ?_
    intro i _
    rw [z6]
    exact div_nonneg (x6 (by linarith) i) (le_of_lt (i1 hx i))
  rw [inner_zero_right, i2 (by omega) t x] at hsum
  rw [hsum, zero_sub, neg_div] at hnn
  exact (div_le_iff₀ hμ).mp (by linarith)

/-! ### Sharp coordinate bounds on a minimizer -/

def c0 (n j : ℕ) : ℝ := (n : ℝ) * (2 : ℝ) ^ j

lemma k4 (n : ℕ) : c0 n 0 = (n : ℝ) := by
  simp [c0]

lemma p3 (n j : ℕ) : c0 n (j + 1) = 2 * c0 n j := by
  unfold c0
  rw [pow_succ]
  ring

lemma c5 (n j : ℕ) : 0 ≤ c0 n j := by
  unfold c0
  positivity

lemma d7 (n j₁ j₂ : ℕ) (h : j₁ ≤ j₂) : c0 n j₁ ≤ c0 n j₂ := by
  unfold c0
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
    (Nat.cast_nonneg n)

lemma w2 {t : ℝ} (ht : 0 < t) (e : ℝ) : t * t ^ e = t ^ (1 + e) := by
  calc
    t * t ^ e = t ^ (1 : ℝ) * t ^ e := by rw [Real.rpow_one]
    _ = t ^ ((1 : ℝ) + e) := by rw [← Real.rpow_add ht]

lemma o4 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {lam : ℝ}
    (_h0 : 0 ≤ lam) (_h2 : lam ≤ 2) {x : Space (2 * r)} (hx : x ∈ y0 r t)
    (hmin : IsMinOn (p0 r t (t ^ lam)) (y0 r t) x) :
    ∀ j, j ≤ r - 1 →
      q0 x (2 * j) ≤ c0 (3 * r + 1) j * t ^ (a0 lam j) ∧
        q0 x (2 * j + 1) ≤ c0 (3 * r + 1) j * t ^ (g0 lam j) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hμ : 0 < t ^ lam := Real.rpow_pos_of_pos ht0 lam
  have hclosed : ∀ i, inner ℝ (e1 r t i) x ≤ n0 r t i := fun i => le_of_lt (hx i)
  have hnn : ∀ e : ℝ, 0 ≤ t ^ e := fun e => Real.rpow_nonneg (le_of_lt ht0) e
  intro j
  induction j with
  | zero =>
      intro _
      constructor
      · have hhead := d5 hr ht hμ hx hmin
        simpa [k4, uExp_zero] using hhead
      · have hv := y5 hclosed (by omega)
        have hn : (1 : ℝ) ≤ ↑(3 * r + 1) := by
          exact_mod_cast (show (1 : ℕ) ≤ 3 * r + 1 by omega)
        rw [k4, vExp_zero, Real.rpow_one]
        calc
          q0 x 1 ≤ t := hv
          _ = 1 * t := by ring
          _ ≤ ↑(3 * r + 1) * t := mul_le_mul_of_nonneg_right hn (le_of_lt ht0)
  | succ j ih =>
      intro hj
      have ihj := ih (by omega)
      set n : ℕ := 3 * r + 1
      have hCu := f3 hr hclosed (j + 1) (by omega) (by omega)
      have hCv := t5 hr hclosed (j + 1) (by omega) (by omega)
      have hCw := e5 hr hclosed (j + 1) (by omega) (by omega)
      have hidxU : 2 * (j + 1) - 2 = 2 * j := by omega
      have hidxV : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have hu_from_u : q0 x (2 * (j + 1)) ≤ t * q0 x (2 * j) := by
        simpa [hidxU] using hCu
      have hu_from_v : q0 x (2 * (j + 1)) ≤ t * q0 x (2 * j + 1) := by
        simpa [hidxV] using hCv
      have hw : q0 x (2 * (j + 1) + 1) ≤
          t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
            (q0 x (2 * j) + q0 x (2 * j + 1)) := by
        simpa [hidxU, hidxV] using hCw
      have hC : 0 ≤ c0 n j := c5 n j
      constructor
      · rcases le_total (a0 lam j) (g0 lam j) with hle | hle
        · have hmin_eq : min (a0 lam j) (g0 lam j) = a0 lam j := min_eq_left hle
          have hstep : q0 x (2 * (j + 1)) ≤ c0 n j * t ^ (a0 lam (j + 1)) := by
            calc
              q0 x (2 * (j + 1)) ≤ t * q0 x (2 * j) := hu_from_u
              _ ≤ t * (c0 n j * t ^ (a0 lam j)) :=
                  mul_le_mul_of_nonneg_left ihj.1 (le_of_lt ht0)
              _ = c0 n j * (t * t ^ (a0 lam j)) := by ring
              _ = c0 n j * t ^ (1 + a0 lam j) := by rw [w2 ht0]
              _ = c0 n j * t ^ (a0 lam (j + 1)) := by rw [u2, hmin_eq]
          calc
            q0 x (2 * (j + 1)) ≤ c0 n j * t ^ (a0 lam (j + 1)) := hstep
            _ ≤ (2 * c0 n j) * t ^ (a0 lam (j + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith [hC]) (hnn _)
            _ = c0 n (j + 1) * t ^ (a0 lam (j + 1)) := by rw [← p3]
        · have hmin_eq : min (a0 lam j) (g0 lam j) = g0 lam j := min_eq_right hle
          have hstep : q0 x (2 * (j + 1)) ≤ c0 n j * t ^ (a0 lam (j + 1)) := by
            calc
              q0 x (2 * (j + 1)) ≤ t * q0 x (2 * j + 1) := hu_from_v
              _ ≤ t * (c0 n j * t ^ (g0 lam j)) :=
                  mul_le_mul_of_nonneg_left ihj.2 (le_of_lt ht0)
              _ = c0 n j * (t * t ^ (g0 lam j)) := by ring
              _ = c0 n j * t ^ (1 + g0 lam j) := by rw [w2 ht0]
              _ = c0 n j * t ^ (a0 lam (j + 1)) := by rw [u2, hmin_eq]
          calc
            q0 x (2 * (j + 1)) ≤ c0 n j * t ^ (a0 lam (j + 1)) := hstep
            _ ≤ (2 * c0 n j) * t ^ (a0 lam (j + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith [hC]) (hnn _)
            _ = c0 n (j + 1) * t ^ (a0 lam (j + 1)) := by rw [← p3]
      · have htu : t ^ (a0 lam j) ≤ t ^ (max (a0 lam j) (g0 lam j)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)
        have htv : t ^ (g0 lam j) ≤ t ^ (max (a0 lam j) (g0 lam j)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right _ _)
        have hu' : q0 x (2 * j) ≤ c0 n j * t ^ (max (a0 lam j) (g0 lam j)) :=
          le_trans ihj.1 (mul_le_mul_of_nonneg_left htu hC)
        have hv' : q0 x (2 * j + 1) ≤
            c0 n j * t ^ (max (a0 lam j) (g0 lam j)) :=
          le_trans ihj.2 (mul_le_mul_of_nonneg_left htv hC)
        have hsum : q0 x (2 * j) + q0 x (2 * j + 1) ≤
            2 * c0 n j * t ^ (max (a0 lam j) (g0 lam j)) := by linarith
        have hcoeff : 0 ≤ t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) := hnn _
        calc
          q0 x (2 * (j + 1) + 1) ≤
              t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
                (q0 x (2 * j) + q0 x (2 * j + 1)) := hw
          _ ≤ t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) *
                (2 * c0 n j * t ^ (max (a0 lam j) (g0 lam j))) :=
              mul_le_mul_of_nonneg_left hsum hcoeff
          _ = 2 * c0 n j *
                (t ^ (1 - (1 / 2 : ℝ) ^ (j + 1)) * t ^ (max (a0 lam j) (g0 lam j))) := by ring
          _ = 2 * c0 n j * t ^ ((1 - (1 / 2 : ℝ) ^ (j + 1)) +
                max (a0 lam j) (g0 lam j)) := by rw [← Real.rpow_add ht0]
          _ = c0 n (j + 1) * t ^ (g0 lam (j + 1)) := by rw [p3, t3]

/-! ### Comparison point -/

def l0 (t lam : ℝ) (k : ℕ) : ℝ :=
  if Even k then
    (1 / 2 : ℝ) ^ (k / 2 + 1) * t ^ (a0 lam (k / 2))
  else
    (1 / 2 : ℝ) ^ (k / 2 + 1) * t ^ (g0 lam (k / 2))

lemma m1 (t lam : ℝ) (j : ℕ) :
    l0 t lam (2 * j) = (1 / 2 : ℝ) ^ (j + 1) * t ^ (a0 lam j) := by
  have hE : Even (2 * j) := ⟨j, Nat.two_mul j⟩
  rw [l0, if_pos hE]
  have hdiv : 2 * j / 2 = j := by omega
  rw [hdiv]

lemma g2 (t lam : ℝ) (j : ℕ) :
    l0 t lam (2 * j + 1) = (1 / 2 : ℝ) ^ (j + 1) * t ^ (g0 lam j) := by
  have hO : ¬ Even (2 * j + 1) := by
    intro h
    rcases h with ⟨m, hm⟩
    omega
  rw [l0, if_neg hO]
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [hdiv]

lemma q3 {t lam : ℝ} (ht : 0 < t) (k : ℕ) : 0 < l0 t lam k := by
  unfold l0
  split_ifs
  · exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) (Real.rpow_pos_of_pos ht _)
  · exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) (Real.rpow_pos_of_pos ht _)

lemma n4 {t lam : ℝ} (ht : 1 < t) (h2 : lam ≤ 2) :
    l0 t lam 0 < t ^ 2 := by
  have hzero : (0 : ℕ) = 2 * 0 := by omega
  rw [hzero, m1, uExp_zero, pow_one]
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

lemma b4 {t lam : ℝ} (ht : 1 < t) : l0 t lam 1 < t := by
  have hone : (1 : ℕ) = 2 * 0 + 1 := by omega
  rw [hone, g2, vExp_zero, pow_one, Real.rpow_one]
  have ht0 : 0 < t := by linarith
  linarith

lemma c4 {t lam : ℝ} (ht : 1 < t) (j : ℕ) (hj : 1 ≤ j) :
    l0 t lam (2 * j) < t * l0 t lam (2 * j - 2) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hjm : 2 * j - 2 = 2 * (j - 1) := by omega
  have hsucc : (j - 1) + 1 = j := by omega
  rw [hjm]
  rw [m1 t lam j, m1 t lam (j - 1), hsucc]
  have hchild : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]
    ring
  have hu : a0 lam j ≤ 1 + a0 lam (j - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [u2]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    linarith [min_le_left (a0 lam i) (g0 lam i)]
  have hrpow : t ^ (a0 lam j) ≤ t ^ (1 + a0 lam (j - 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hu
  have hpos : 0 < (1 / 2 : ℝ) ^ j * t ^ (a0 lam (j - 1)) :=
    mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos ht0 _)
  calc
    (1 / 2 : ℝ) ^ (j + 1) * t ^ (a0 lam j)
        = (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (a0 lam j)) := by rw [hchild]; ring
    _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (1 + a0 lam (j - 1))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (pow_nonneg (by norm_num) _)) (by norm_num)
    _ = (1 / 2) * (t * ((1 / 2 : ℝ) ^ j * t ^ (a0 lam (j - 1)))) := by
          rw [← w2 ht0]
          ring
    _ < 1 * (t * ((1 / 2 : ℝ) ^ j * t ^ (a0 lam (j - 1)))) :=
          mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) (mul_pos ht0 hpos)
    _ = t * ((1 / 2 : ℝ) ^ j * t ^ (a0 lam (j - 1))) := by ring

lemma x4 {t lam : ℝ} (ht : 1 < t) (j : ℕ) (hj : 1 ≤ j) :
    l0 t lam (2 * j) < t * l0 t lam (2 * j - 1) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hjm : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
  have hsucc : (j - 1) + 1 = j := by omega
  rw [hjm, m1 t lam j, g2 t lam (j - 1), hsucc]
  have hchild : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]
    ring
  have hv : a0 lam j ≤ 1 + g0 lam (j - 1) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [u2]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    linarith [min_le_right (a0 lam i) (g0 lam i)]
  have hrpow : t ^ (a0 lam j) ≤ t ^ (1 + g0 lam (j - 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hv
  have hpos : 0 < (1 / 2 : ℝ) ^ j * t ^ (g0 lam (j - 1)) :=
    mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos ht0 _)
  calc
    (1 / 2 : ℝ) ^ (j + 1) * t ^ (a0 lam j)
        = (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (a0 lam j)) := by rw [hchild]; ring
    _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ j * t ^ (1 + g0 lam (j - 1))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrpow (pow_nonneg (by norm_num) _)) (by norm_num)
    _ = (1 / 2) * (t * ((1 / 2 : ℝ) ^ j * t ^ (g0 lam (j - 1)))) := by
          rw [← w2 ht0]
          ring
    _ < 1 * (t * ((1 / 2 : ℝ) ^ j * t ^ (g0 lam (j - 1)))) :=
          mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) (mul_pos ht0 hpos)
    _ = t * ((1 / 2 : ℝ) ^ j * t ^ (g0 lam (j - 1))) := by ring

lemma z4 {t lam : ℝ} (ht : 1 < t) (j : ℕ) (hj : 1 ≤ j) :
    l0 t lam (2 * j + 1) <
      t ^ (1 - (1 / 2 : ℝ) ^ j) *
        (l0 t lam (2 * j - 2) + l0 t lam (2 * j - 1)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hju : 2 * j - 2 = 2 * (j - 1) := by omega
  have hjv : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
  have hsucc : (j - 1) + 1 = j := by omega
  rw [g2 t lam j, hju, hjv, m1 t lam (j - 1), g2 t lam (j - 1), hsucc]
  set coeff : ℝ := t ^ (1 - (1 / 2 : ℝ) ^ j)
  have hv : g0 lam j = (1 - (1 / 2 : ℝ) ^ j) + max (a0 lam (j - 1)) (g0 lam (j - 1)) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [t3]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
  have hsplit : t ^ (g0 lam j) =
      coeff * t ^ (max (a0 lam (j - 1)) (g0 lam (j - 1))) := by
    rw [hv]
    exact Real.rpow_add ht0 _ _
  have hchild : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j := by
    rw [pow_succ]
    ring
  have hmaxu : t ^ (max (a0 lam (j - 1)) (g0 lam (j - 1))) ≤
      t ^ (a0 lam (j - 1)) + t ^ (g0 lam (j - 1)) := by
    rcases le_total (a0 lam (j - 1)) (g0 lam (j - 1)) with hle | hle
    · rw [max_eq_right hle]
      have : 0 ≤ t ^ (a0 lam (j - 1)) := Real.rpow_nonneg (le_of_lt ht0) _
      linarith
    · rw [max_eq_left hle]
      have : 0 ≤ t ^ (g0 lam (j - 1)) := Real.rpow_nonneg (le_of_lt ht0) _
      linarith
  have hpos : 0 < coeff * ((1 / 2 : ℝ) ^ j *
      (t ^ (a0 lam (j - 1)) + t ^ (g0 lam (j - 1)))) := by
    refine mul_pos (Real.rpow_pos_of_pos ht0 _) ?_
    refine mul_pos (pow_pos (by norm_num) _) ?_
    exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (le_of_lt ht0) _)
      (Real.rpow_pos_of_pos ht0 _)
  calc
    (1 / 2 : ℝ) ^ (j + 1) * t ^ (g0 lam j)
        = (1 / 2) * (1 / 2 : ℝ) ^ j *
            (coeff * t ^ (max (a0 lam (j - 1)) (g0 lam (j - 1)))) := by
          rw [hchild, hsplit]
    _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ j *
          (coeff * (t ^ (a0 lam (j - 1)) + t ^ (g0 lam (j - 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hmaxu (Real.rpow_nonneg (le_of_lt ht0) _)
    _ = (1 / 2) * (coeff * ((1 / 2 : ℝ) ^ j *
          (t ^ (a0 lam (j - 1)) + t ^ (g0 lam (j - 1))))) := by ring
    _ < 1 * (coeff * ((1 / 2 : ℝ) ^ j *
          (t ^ (a0 lam (j - 1)) + t ^ (g0 lam (j - 1))))) :=
          mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) hpos
    _ = coeff * ((1 / 2 : ℝ) ^ j * t ^ (a0 lam (j - 1)) +
          (1 / 2 : ℝ) ^ j * t ^ (g0 lam (j - 1))) := by ring

def b0 (r : ℕ) (t lam : ℝ) : Space (2 * r) :=
  WithLp.toLp 2 (fun k : Fin (2 * r) => l0 t lam k.val)

lemma t1 {r : ℕ} (t lam : ℝ) (k : ℕ) (hk : k < 2 * r) :
    q0 (b0 r t lam) k = l0 t lam k := by
  rw [o1 _ _ hk]
  simp [b0]

lemma v5 {r : ℕ} (hr : 2 ≤ r) {t lam : ℝ} (ht : 1 < t) (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    b0 r t lam ∈ y0 r t := by
  intro i
  set z := b0 r t lam
  have ht0 : 0 < t := by linarith
  by_cases h0i : i.val = 0
  · have hinner : inner ℝ (e1 r t i) z = l0 t lam 0 := by
      rw [d2 t z i h0i ⟨0, by omega⟩ rfl, e0, t1 t lam 0 (by omega)]
    rw [hinner]
    have hrhs : n0 r t i = t ^ 2 := by simp [n0, h0i]
    linarith [n4 (lam := lam) ht h2]
  · by_cases h1i : i.val = 1
    · have hinner : inner ℝ (e1 r t i) z = l0 t lam 1 := by
        rw [o3 (by omega) t z i h1i ⟨1, by omega⟩ rfl, e0,
          t1 t lam 1 (by omega)]
      rw [hinner]
      have hrhs : n0 r t i = t := by simp [n0, h0i, h1i]
      linarith [b4 (lam := lam) ht]
    · by_cases htU : i.val = 3 * r - 1
      · have hinner : inner ℝ (e1 r t i) z = -l0 t lam (2 * r - 2) := by
          rw [s2 (by omega) t z i htU ⟨2 * r - 2, by omega⟩ rfl, e0,
            t1 t lam (2 * r - 2) (by omega)]
        rw [hinner]
        have hrhs : n0 r t i = 0 := by simp only [n0, if_neg h0i, if_neg h1i]
        have hpos := q3 (lam := lam) ht0 (2 * r - 2)
        linarith
      · by_cases htV : i.val = 3 * r
        · have hinner : inner ℝ (e1 r t i) z = -l0 t lam (2 * r - 1) := by
            rw [a2 (by omega) t z i htV ⟨2 * r - 1, by omega⟩ rfl, e0,
              t1 t lam (2 * r - 1) (by omega)]
          rw [hinner]
          have hrhs : n0 r t i = 0 := by simp only [n0, if_neg h0i, if_neg h1i]
          have hpos := q3 (lam := lam) ht0 (2 * r - 1)
          linarith
        · have hj2 : u0 i.val ≤ r - 1 := d3 r i.val i.isLt h0i h1i htU htV
          have hj1 : 1 ≤ u0 i.val := s1 i.val
          set j := u0 i.val
          have hi2 : 2 ≤ i.val := by omega
          have hrhs : n0 r t i = 0 := by simp only [n0, if_neg h0i, if_neg h1i]
          rcases (show s0 i.val = 0 ∨ s0 i.val = 1 ∨ s0 i.val = 2 by
              have : s0 i.val < 3 := by
                unfold s0
                exact Nat.mod_lt _ (by decide)
              omega) with hk0 | hk1 | hk2
          · have hieq : i.val = 3 * j - 1 := by simpa [j] using g4 i.val hk0 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            have hinner := i3 hr t z j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, e0 z ku, e0 z kp, t1 t lam (2 * j) (by omega),
              t1 t lam (2 * j - 2) (by omega), hrhs]
            have hstep := c4 (lam := lam) ht j hj1
            linarith
          · have hieq : i.val = 3 * j := by simpa [j] using f4 i.val hk1 hi2
            let ku : Fin (2 * r) := ⟨2 * j, by omega⟩
            let kp : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := u3 hr t z j hj1 hj2 i hieq ku kp rfl rfl
            rw [hinner, e0 z ku, e0 z kp, t1 t lam (2 * j) (by omega),
              t1 t lam (2 * j - 1) (by omega), hrhs]
            have hstep := x4 (lam := lam) ht j hj1
            linarith
          · have hieq : i.val = 3 * j + 1 := by simpa [j] using d4 i.val hk2 hi2
            let kw : Fin (2 * r) := ⟨2 * j + 1, by omega⟩
            let ka : Fin (2 * r) := ⟨2 * j - 2, by omega⟩
            let kb : Fin (2 * r) := ⟨2 * j - 1, by omega⟩
            have hinner := y3 hr t z j hj1 hj2 i hieq kw ka kb rfl rfl rfl
            rw [hinner, e0 z kw, e0 z ka, e0 z kb,
              t1 t lam (2 * j + 1) (by omega), t1 t lam (2 * j - 2) (by omega),
              t1 t lam (2 * j - 1) (by omega), hrhs]
            have hstep := z4 (lam := lam) ht j hj1
            linarith

lemma z1 {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (x : Space (2 * r))
    (i : Fin (3 * r + 1)) (hi : i.val = 3 * r - 1 ∨ i.val = 3 * r)
    (k : Fin (2 * r)) (hk : k.val = 2 * r - 2 ∨ k.val = 2 * r - 1)
    (hpair : i.val = 3 * r - 1 ∧ k.val = 2 * r - 2 ∨ i.val = 3 * r ∧ k.val = 2 * r - 1) :
    w0 r t x i = q0 x k.val := by
  rcases hpair with hU | hV
  · unfold w0
    rw [s2 hr t x i hU.1 k hU.2, e0 x k]
    have hrhs : n0 r t i = 0 := by
      have hi0 : i.val ≠ 0 := by omega
      have hi1 : i.val ≠ 1 := by omega
      simp only [n0, if_neg hi0, if_neg hi1]
    rw [hrhs]
    ring
  · unfold w0
    rw [a2 hr t x i hV.1 k hV.2, e0 x k]
    have hrhs : n0 r t i = 0 := by
      have hi0 : i.val ≠ 0 := by omega
      have hi1 : i.val ≠ 1 := by omega
      simp only [n0, if_neg hi0, if_neg hi1]
    rw [hrhs]
    ring

/-! ### Dominant exponents and scales -/

def t0 (r s : ℕ) : ℕ := if Even s then 2 * r - 1 else 2 * r - 2

def i0 (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ (r - 1)

def o0 (r s : ℕ) : ℝ := ↑(r - 1) + ((s : ℝ) + 1) * i0 r

def v0 (r : ℕ) : ℝ := ↑(3 * r + 1) * (2 : ℝ) ^ r

def q1 (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1)

lemma u5 (r s : ℕ) :
    o0 r s - i0 r = ↑(r - 1) + (s : ℝ) * i0 r := by
  unfold o0 i0
  ring

lemma c1 (r τ : ℕ) (hτ : 1 ≤ τ) :
    o0 r τ = o0 r (τ - 1) + i0 r := by
  unfold o0
  have hcast : (τ : ℝ) = ↑(τ - 1) + 1 := by
    rw [Nat.cast_sub hτ]
    ring
  rw [hcast]
  ring

lemma l4 (r : ℕ) (hr : 1 ≤ r) : 2 * (r - 1) = 2 * r - 2 := by
  have h : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have hadd : 2 * (r - 1) + 2 = 2 * r := by
    calc
      2 * (r - 1) + 2 = 2 * (r - 1) + 2 * 1 := by omega
      _ = 2 * ((r - 1) + 1) := by rw [← Nat.mul_add]
      _ = 2 * r := by rw [h]
  exact Nat.eq_sub_of_add_eq hadd

lemma f2 (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    (if Even s then g0 (f0 r s) (r - 1) else a0 (f0 r s) (r - 1)) = o0 r s := by
  have h := j3 r s hr hs
  unfold o0 i0
  by_cases hE : Even s
  · rw [if_pos hE, h.2, if_pos hE]
    ring
  · rw [if_neg hE, h.1, if_neg hE]
    ring

lemma i4 (r s : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) :
    (if Even s then a0 (f0 r s) (r - 1) else g0 (f0 r s) (r - 1)) =
      o0 r s - i0 r := by
  have h := j3 r s hr hs
  rw [u5]
  unfold i0
  by_cases hE : Even s
  · rw [if_pos hE, h.1, if_pos hE]
    ring
  · rw [if_neg hE, h.2, if_neg hE]
    ring

lemma q4 (r s j : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hj : j ≤ r - 2) :
    a0 (f0 r s) j ≤ o0 r s - i0 r ∧
      g0 (f0 r s) j ≤ o0 r s - i0 r := by
  rw [u5]
  unfold i0
  exact u6 r s j hr hs hj

lemma v2 (r τ : ℕ) (hr : 1 ≤ r) :
    t0 r τ ≠ t0 r (τ + 1) := by
  unfold t0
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

lemma j4 (r τ : ℕ) (hr : 1 ≤ r) (hτ : 1 ≤ τ) :
    t0 r (τ - 1) ≠ t0 r τ := by
  have h := v2 r (τ - 1) hr
  simpa [Nat.sub_add_cancel hτ] using h

lemma i6 (r s k : ℕ) (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (hk : k < 2 * r) :
    (if Even k then a0 (f0 r s) (k / 2) else g0 (f0 r s) (k / 2)) ≤
      (if k = t0 r s then o0 r s else o0 r s - i0 r) := by
  by_cases hE : Even k
  · rcases hE with ⟨q, hq⟩
    have hkq : k = 2 * q := by rw [hq, Nat.two_mul]
    have hdiv : k / 2 = q := by omega
    rw [if_pos ⟨q, hq⟩, hdiv]
    by_cases hqL : q ≤ r - 2
    · have hne : k ≠ t0 r s := by
        intro hkD
        rw [hkq] at hkD
        unfold t0 at hkD
        by_cases hsE : Even s
        · rw [if_pos hsE] at hkD
          omega
        · rw [if_neg hsE] at hkD
          omega
      rw [if_neg hne]
      exact (q4 r s q hr hs hqL).1
    · have hqE : q = r - 1 := by omega
      by_cases hsE : Even s
      · have hne : k ≠ t0 r s := by
          rw [hkq, hqE]
          unfold t0
          rw [if_pos hsE]
          omega
        rw [if_neg hne, hqE]
        have hsib := i4 r s hr hs
        rw [if_pos hsE] at hsib
        exact le_of_eq hsib
      · have heq : k = t0 r s := by
          rw [hkq, hqE]
          unfold t0
          rw [if_neg hsE]
          exact l4 r (by omega)
        rw [if_pos heq, hqE]
        have hd := f2 r s hr hs
        rw [if_neg hsE] at hd
        exact le_of_eq hd
  · have hO : Odd k := Nat.not_even_iff_odd.mp hE
    rcases hO with ⟨q, hq⟩
    have hdiv : k / 2 = q := by omega
    rw [if_neg hE, hdiv]
    by_cases hqL : q ≤ r - 2
    · have hne : k ≠ t0 r s := by
        intro hkD
        rw [hq] at hkD
        unfold t0 at hkD
        by_cases hsE : Even s
        · rw [if_pos hsE] at hkD
          omega
        · rw [if_neg hsE] at hkD
          omega
      rw [if_neg hne]
      exact (q4 r s q hr hs hqL).2
    · have hqE : q = r - 1 := by omega
      by_cases hsE : Even s
      · have heq : k = t0 r s := by
          rw [hq, hqE]
          unfold t0
          rw [if_pos hsE]
          omega
        rw [if_pos heq, hqE]
        have hd := f2 r s hr hs
        rw [if_pos hsE] at hd
        exact le_of_eq hd
      · have hne : k ≠ t0 r s := by
          rw [hq, hqE]
          unfold t0
          rw [if_neg hsE]
          omega
        rw [if_neg hne, hqE]
        have hsib := i4 r s hr hs
        rw [if_neg hsE] at hsib
        exact le_of_eq hsib

lemma w5 (r j : ℕ) (hj : j ≤ r) : c0 (3 * r + 1) j ≤ v0 r := by
  unfold c0 v0
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
    (Nat.cast_nonneg _)

lemma f1 {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t) {s k : ℕ}
    (hs : s ≤ 2 ^ (r - 1)) (hk : k < 2 * r) {x : Space (2 * r)} (hx : x ∈ y0 r t)
    (hmin : IsMinOn (p0 r t (t ^ f0 r s)) (y0 r t) x) :
    q0 x k ≤ v0 r *
      t ^ (if k = t0 r s then o0 r s else o0 r s - i0 r) := by
  have hmem := e4 r s hs (by omega)
  have hexp := i6 r s k hr hs hk
  let j := k / 2
  have hj : j ≤ r - 1 := by omega
  have hb := o4 (by omega) ht hmem.1 hmem.2 hx hmin j hj
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hC := w5 r j (by omega)
  have hnn : 0 ≤ t ^ (if k = t0 r s then o0 r s else o0 r s - i0 r) :=
    Real.rpow_nonneg (by linarith) _
  by_cases hE : Even k
  · rcases hE with ⟨q, hq⟩
    have hkq : k = 2 * q := by rw [hq, Nat.two_mul]
    have hqj : q = j := by simp [j, hkq]
    have hkj : k = 2 * j := by rw [hkq, hqj]
    have hbound := hb.1
    rw [← hkj] at hbound
    have hexp' : a0 (f0 r s) j ≤
        if k = t0 r s then o0 r s else o0 r s - i0 r := by
      rw [if_pos (show Even k from ⟨q, hq⟩)] at hexp
      have hdiv : k / 2 = j := by rw [hkj]; omega
      simpa [hdiv] using hexp
    calc
      q0 x k ≤ c0 (3 * r + 1) j * t ^ (a0 (f0 r s) j) := hbound
      _ ≤ v0 r * t ^ (a0 (f0 r s) j) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)
      _ ≤ v0 r * t ^ (if k = t0 r s then o0 r s else o0 r s - i0 r) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp')
            (by unfold v0; positivity)
  · have hO : Odd k := Nat.not_even_iff_odd.mp hE
    rcases hO with ⟨q, hq⟩
    have hqj : q = j := by simp [j, hq]; omega
    have hkj : k = 2 * j + 1 := by rw [hq, hqj]
    have hbound := hb.2
    rw [← hkj] at hbound
    have hexp' : g0 (f0 r s) j ≤
        if k = t0 r s then o0 r s else o0 r s - i0 r := by
      simpa [hE, j, hq] using hexp
    calc
      q0 x k ≤ c0 (3 * r + 1) j * t ^ (g0 (f0 r s) j) := hbound
      _ ≤ v0 r * t ^ (g0 (f0 r s) j) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)
      _ ≤ v0 r * t ^ (if k = t0 r s then o0 r s else o0 r s - i0 r) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp')
            (by unfold v0; positivity)

lemma v1 {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t) {s k : ℕ}
    (hs : s ≤ 2 ^ (r - 1)) (hk : k < 2 * r) {x : Space (2 * r)} (hx : x ∈ y0 r t)
    (hmin : IsMinOn (p0 r t (t ^ f0 r s)) (y0 r t) x) :
    q0 x k ≤ v0 r * t ^ (o0 r s) := by
  have h := f1 hr ht hs hk hx hmin
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hδ : 0 ≤ i0 r := by unfold i0; positivity
  have hexp : (if k = t0 r s then o0 r s else o0 r s - i0 r) ≤ o0 r s := by
    split_ifs <;> linarith
  exact le_trans h (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp)
    (by unfold v0; positivity))

lemma v4 {r : ℕ} (hr : 1 ≤ r) (t lam : ℝ) :
    inner ℝ (d0 r) (b0 r t lam) = (1 / 2) * t ^ lam := by
  rw [i2 hr t, t1 t lam 0 (by omega)]
  have hE : Even (0 : ℕ) := ⟨0, by omega⟩
  rw [l0, if_pos hE]
  have hdiv : (0 : ℕ) / 2 = 0 := by omega
  rw [hdiv, uExp_zero, pow_one]

lemma o5 {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) {μ : ℝ} (hμ : 0 < μ)
    {x : Space (2 * r)} (hx : x ∈ y0 r t)
    (hmin : IsMinOn (p0 r t μ) (y0 r t) x) {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2)
    (hμeq : μ = t ^ lam) (i : Fin (3 * r + 1)) :
    w0 r t (b0 r t lam) i ≤ (↑(3 * r + 1) + 1) * w0 r t x i := by
  have hz : b0 r t lam ∈ y0 r t := v5 hr ht h0 h2
  have hsum := w3 hr ht hμ hx hmin (b0 r t lam)
  have hxnn : 0 ≤ inner ℝ (d0 r) x :=
    c2 hr ht (a1 t hx)
  have hzobj : inner ℝ (d0 r) (b0 r t lam) = μ / 2 := by
    rw [v4 (by omega) t lam, hμeq]
    ring
  have hsum_le : ∑ j : Fin (3 * r + 1),
      w0 r t (b0 r t lam) j / w0 r t x j ≤ ↑(3 * r + 1) + 1 / 2 := by
    rw [hsum, hzobj]
    have hhalf : (μ / 2) / μ = 1 / 2 := by field_simp [hμ.ne']
    have hdiff : (μ / 2 - inner ℝ (d0 r) x) / μ ≤ (μ / 2) / μ :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hμ)
    linarith
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (3 * r + 1))),
      0 ≤ w0 r t (b0 r t lam) j / w0 r t x j := by
    intro j _
    exact div_nonneg (le_of_lt (i1 hz j)) (le_of_lt (i1 hx j))
  have hterm : w0 r t (b0 r t lam) i / w0 r t x i ≤ ↑(3 * r + 1) + 1 / 2 :=
    le_trans (Finset.single_le_sum hnn (Finset.mem_univ i)) hsum_le
  have hpos : 0 < w0 r t x i := i1 hx i
  have hle : w0 r t (b0 r t lam) i / w0 r t x i ≤ ↑(3 * r + 1) + 1 := by
    linarith
  exact (div_le_iff₀ hpos).mp hle

lemma b3 {r s : ℕ} (hr : 3 ≤ r) (hs : s ≤ 2 ^ (r - 1)) (t : ℝ) :
    l0 t (f0 r s) (t0 r s) = (1 / 2 : ℝ) ^ r * t ^ (o0 r s) := by
  by_cases hE : Even s
  · have hcoord : t0 r s = 2 * (r - 1) + 1 := by
      unfold t0
      rw [if_pos hE]
      omega
    rw [hcoord, g2]
    have hpow : (r - 1) + 1 = r := by omega
    rw [hpow]
    have hd := f2 r s hr hs
    rw [if_pos hE] at hd
    rw [hd]
  · have hcoord : t0 r s = 2 * (r - 1) := by
      unfold t0
      rw [if_neg hE]
      omega
    rw [hcoord, m1]
    have hpow : (r - 1) + 1 = r := by omega
    rw [hpow]
    have hd := f2 r s hr hs
    rw [if_neg hE] at hd
    rw [hd]

lemma t7 {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t) {s : ℕ} (hs : s ≤ 2 ^ (r - 1))
    {x : Space (2 * r)} (hx : x ∈ y0 r t)
    (hmin : IsMinOn (p0 r t (t ^ f0 r s)) (y0 r t) x) :
    q1 r * t ^ (o0 r s) ≤ q0 x (t0 r s) := by
  have hmem := e4 r s hs (by omega)
  set lam := f0 r s
  set μ : ℝ := t ^ lam
  have hμ : 0 < μ := Real.rpow_pos_of_pos (by linarith) lam
  have htail : w0 r t x (⟨if Even s then 3 * r else 3 * r - 1, by
      by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) =
      q0 x (t0 r s) ∧
      w0 r t (b0 r t lam) (⟨if Even s then 3 * r else 3 * r - 1, by
      by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) =
      (1 / 2 : ℝ) ^ r * t ^ (o0 r s) := by
    by_cases hE : Even s
    · let i : Fin (3 * r + 1) := ⟨3 * r, by omega⟩
      let k : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
      have hpair : i.val = 3 * r ∧ k.val = 2 * r - 1 := ⟨rfl, rfl⟩
      have hxslack := z1 (by omega) t x i (Or.inr rfl) k (Or.inr rfl) (Or.inr hpair)
      have hzslack := z1 (by omega) t (b0 r t lam) i (Or.inr rfl) k
        (Or.inr rfl) (Or.inr hpair)
      have hk : k.val = t0 r s := by unfold t0; rw [if_pos hE]
      have hi : (⟨if Even s then 3 * r else 3 * r - 1, by
          by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) = i := by
        apply Fin.ext
        simp [i, hE]
      constructor
      · rw [hi, hxslack, hk]
      · have hklt : t0 r s < 2 * r := by unfold t0; rw [if_pos hE]; omega
        rw [hi, hzslack, hk, t1 t lam (t0 r s) hklt, b3 hr hs t]
    · let i : Fin (3 * r + 1) := ⟨3 * r - 1, by omega⟩
      let k : Fin (2 * r) := ⟨2 * r - 2, by omega⟩
      have hpair : i.val = 3 * r - 1 ∧ k.val = 2 * r - 2 := ⟨rfl, rfl⟩
      have hxslack := z1 (by omega) t x i (Or.inl rfl) k (Or.inl rfl) (Or.inl hpair)
      have hzslack := z1 (by omega) t (b0 r t lam) i (Or.inl rfl) k
        (Or.inl rfl) (Or.inl hpair)
      have hk : k.val = t0 r s := by unfold t0; rw [if_neg hE]
      have hi : (⟨if Even s then 3 * r else 3 * r - 1, by
          by_cases hE : Even s <;> simp [hE]⟩ : Fin (3 * r + 1)) = i := by
        apply Fin.ext
        simp [i, hE]
      constructor
      · rw [hi, hxslack, hk]
      · have hklt : t0 r s < 2 * r := by unfold t0; rw [if_neg hE]; omega
        rw [hi, hzslack, hk, t1 t lam (t0 r s) hklt, b3 hr hs t]
  obtain ⟨hxslack, hzslack⟩ := htail
  have hle := o5 (by omega) ht hμ hx hmin hmem.1 hmem.2 rfl
    (⟨if Even s then 3 * r else 3 * r - 1, by by_cases hE : Even s <;> simp [hE]⟩)
  rw [hxslack, hzslack] at hle
  unfold q1
  have hn : (0 : ℝ) < ↑(3 * r + 1) + 1 := by positivity
  have hdiv : (1 / 2 : ℝ) ^ r * t ^ (o0 r s) / (↑(3 * r + 1) + 1) ≤
      q0 x (t0 r s) := (div_le_iff₀ hn).mpr (by simpa [mul_comm, mul_left_comm] using hle)
  calc
    (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1) * t ^ (o0 r s)
        = (1 / 2 : ℝ) ^ r * t ^ (o0 r s) / (↑(3 * r + 1) + 1) := by ring
    _ ≤ q0 x (t0 r s) := hdiv

lemma b1 {d : ℕ} (x y : Space d) (k : ℕ) (hk : k < d) :
    q0 (x - y) k = q0 x k - q0 y k := by
  rw [o1 _ _ hk, o1 x _ hk, o1 y _ hk]
  simp

lemma t2 {d : ℕ} (x : Space d) (k : ℕ) (hk : k < d) :
    |q0 x k| ≤ ‖x‖ := by
  rw [o1 _ _ hk]
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin d, ‖x i‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) x
  have hone : ‖x ⟨k, hk⟩‖ ^ 2 ≤ ∑ i : Fin d, ‖x i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖x i‖) (Finset.mem_univ (⟨k, hk⟩ : Fin d))
  rw [← hsq] at hone
  have hle : ‖x ⟨k, hk⟩‖ ≤ ‖x‖ := le_of_sq_le_sq hone (norm_nonneg _)
  simpa [Real.norm_eq_abs] using hle

lemma t6 {r : ℕ} (x y : Space (2 * r)) :
    inner ℝ x y = ∑ k : Fin (2 * r), q0 x k.val * q0 y k.val := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [Real.inner_apply, e0 x k, e0 y k]

lemma g6 {K L T : ℝ} (hK : 0 < K) (hL : 0 < L) (hKL : 1 ≤ K / L)
    (hT : 64 * (K / L) ^ 2 ≤ T) : 8 * K ^ 2 * T ≤ (L * T - K) ^ 2 := by
  set ρ : ℝ := K / L with hρ
  have hρ1 : 1 ≤ ρ := by simpa [hρ] using hKL
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hKeq : K = ρ * L := by rw [hρ]; field_simp [hL.ne']
  set u : ℝ := T / (64 * ρ ^ 2) with hu
  have hu1 : 1 ≤ u := by
    have hden : 0 < 64 * ρ ^ 2 := by positivity
    rw [hu, le_div_iff₀ hden]
    have hT' : 64 * ρ ^ 2 ≤ T := by simpa [hρ] using hT
    simpa using hT'
  have hTeq : T = 64 * ρ ^ 2 * u := by rw [hu]; field_simp
  rw [hKeq, hTeq]
  have hleft : 8 * (ρ * L) ^ 2 * (64 * ρ ^ 2 * u) = 512 * ρ ^ 4 * L ^ 2 * u := by ring
  have hright : (L * (64 * ρ ^ 2 * u) - ρ * L) ^ 2 = ρ ^ 2 * L ^ 2 * (64 * ρ * u - 1) ^ 2 := by
    ring
  rw [hleft, hright]
  have hgoal : 512 * ρ ^ 2 * u ≤ (64 * ρ * u - 1) ^ 2 := by
    have hρu : 1 ≤ ρ * u := by nlinarith
    have hlo : 63 * ρ * u ≤ 64 * ρ * u - 1 := by linarith
    have hsq : (63 * ρ * u) ^ 2 ≤ (64 * ρ * u - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlo 2
    have hnum : 512 * ρ ^ 2 * u ≤ 3969 * ρ ^ 2 * u ^ 2 := by
      have h512 : (512 : ℝ) ≤ 3969 * u := by nlinarith
      have hc : 0 ≤ ρ ^ 2 * u := by positivity
      calc
        512 * ρ ^ 2 * u = 512 * (ρ ^ 2 * u) := by ring
        _ ≤ (3969 * u) * (ρ ^ 2 * u) := mul_le_mul_of_nonneg_right h512 hc
        _ = 3969 * ρ ^ 2 * u ^ 2 := by ring
    have hstep : 3969 * ρ ^ 2 * u ^ 2 = (63 * ρ * u) ^ 2 := by ring
    have hnum' : 512 * ρ ^ 2 * u ≤ (63 * ρ * u) ^ 2 := by
      rw [← hstep]
      exact hnum
    exact le_trans hnum' hsq
  have hfac : 0 ≤ ρ ^ 2 * L ^ 2 := by positivity
  have hmulL : 512 * ρ ^ 4 * L ^ 2 * u = (ρ ^ 2 * L ^ 2) * (512 * ρ ^ 2 * u) := by ring
  have hmulR : ρ ^ 2 * L ^ 2 * (64 * ρ * u - 1) ^ 2 =
      (ρ ^ 2 * L ^ 2) * (64 * ρ * u - 1) ^ 2 := by ring
  rw [hmulL, hmulR]
  exact mul_le_mul_of_nonneg_left hgoal hfac

lemma m2 (r : ℕ) (hr : 1 ≤ r) : 1 ≤ v0 r / q1 r := by
  have hL : 0 < q1 r := by unfold q1; positivity
  rw [le_div_iff₀ hL]
  unfold q1 v0
  have hden : (0 : ℝ) < ↑(3 * r + 1) + 1 := by positivity
  have hfrac : (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1) ≤ 1 := by
    rw [div_le_one hden]
    exact le_trans (o2 r) (by exact_mod_cast (show (1 : ℕ) ≤ 3 * r + 1 + 1 by omega))
  have hK : (1 : ℝ) ≤ ↑(3 * r + 1) * (2 : ℝ) ^ r := by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ r := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 0 ≤ r by omega)
    have hn : (1 : ℝ) ≤ ↑(3 * r + 1) := by exact_mod_cast (show 1 ≤ 3 * r + 1 by omega)
    exact le_trans hn (le_mul_of_one_le_right (by positivity) hone)
  linarith

lemma y4 (r : ℕ) (hr : 1 ≤ r) : ↑(2 * r) ≤ v0 r / q1 r := by
  have hL : 0 < q1 r := by unfold q1; positivity
  rw [le_div_iff₀ hL]
  unfold q1 v0
  have hden : (0 : ℝ) < ↑(3 * r + 1) + 1 := by positivity
  have hsmall : (↑(2 * r) : ℝ) / (↑(3 * r + 1) + 1) ≤ 1 := by
    rw [div_le_one hden]
    exact_mod_cast (show 2 * r ≤ 3 * r + 2 by omega)
  have hK : (1 : ℝ) ≤ ↑(3 * r + 1) * (2 : ℝ) ^ r := by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ r := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 0 ≤ r by omega)
    have hn : (1 : ℝ) ≤ ↑(3 * r + 1) := by exact_mod_cast (show 1 ≤ 3 * r + 1 by omega)
    exact le_trans hn (le_mul_of_one_le_right (by positivity) hone)
  have hleft : ↑(2 * r) * ((1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1)) ≤
      ↑(2 * r) / (↑(3 * r + 1) + 1) := by
    have hpow : (1 / 2 : ℝ) ^ r ≤ 1 := o2 r
    have hdiv : (1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1) ≤ 1 / (↑(3 * r + 1) + 1) :=
      div_le_div_of_nonneg_right hpow (le_of_lt hden)
    calc
      ↑(2 * r) * ((1 / 2 : ℝ) ^ r / (↑(3 * r + 1) + 1)) ≤
          ↑(2 * r) * (1 / (↑(3 * r + 1) + 1)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = ↑(2 * r) / (↑(3 * r + 1) + 1) := by ring
  linarith

lemma q5 {δ target : ℝ} (hδ : 0 < δ) : ∃ t : ℝ, 1 < t ∧ target ≤ t ^ δ := by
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

lemma s5 (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hdouble : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [pow_succ]
        omega
      have hone : 1 ≤ 2 ^ n := le_trans (by omega : (1 : ℕ) ≤ n + 1) ih
      omega

lemma l2 {r : ℕ} (_hr : 2 ≤ r) {t : ℝ} (ht : 1 < t) (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ y0 r t ∧
      IsMinOn (p0 r t μ) (y0 r t) (path μ))
    {s : ℕ} (_hs : s ≤ 2 ^ (r - 1)) :
    path (t ^ f0 r s) ∈ y0 r t ∧
      IsMinOn (p0 r t (t ^ f0 r s)) (y0 r t) (path (t ^ f0 r s)) := by
  exact hpath _ (Real.rpow_pos_of_pos (by linarith) _)

lemma s3 {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t)
    (_hT : 64 * (v0 r / q1 r) ^ 2 ≤ t ^ i0 r)
    (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ y0 r t ∧
      IsMinOn (p0 r t μ) (y0 r t) (path μ))
    {τ : ℕ} (hτ : 1 ≤ τ) (hτ2 : τ ≤ 2 ^ (r - 1)) :
    (q1 r * t ^ i0 r - v0 r) * t ^ (o0 r (τ - 1)) ≤
      q0 (path (t ^ f0 r τ) - path (t ^ f0 r (τ - 1))) (t0 r τ) := by
  have hτp : τ - 1 ≤ 2 ^ (r - 1) := by omega
  obtain ⟨hx, hmin⟩ := l2 (by omega) ht path hpath hτ2
  obtain ⟨hy, hminq⟩ := l2 (by omega) ht path hpath hτp
  set p := path (t ^ f0 r τ)
  set q := path (t ^ f0 r (τ - 1))
  have hp := t7 hr ht hτ2 hx hmin
  have hscale : t ^ (o0 r τ) = t ^ (o0 r (τ - 1)) * t ^ i0 r := by
    rw [c1 r τ hτ, Real.rpow_add (by linarith)]
  have hq : q0 q (t0 r τ) ≤ v0 r * t ^ (o0 r (τ - 1)) := by
    have hne : t0 r τ ≠ t0 r (τ - 1) := (j4 r τ (by omega) hτ).symm
    have hup := f1 (k := t0 r τ) hr ht hτp
      (by unfold t0; split_ifs <;> omega) hy hminq
    have hif : (if t0 r τ = t0 r (τ - 1) then o0 r (τ - 1)
        else o0 r (τ - 1) - i0 r) ≤ o0 r (τ - 1) := by
      rw [if_neg hne]
      have : 0 ≤ i0 r := by unfold i0; positivity
      linarith
    exact le_trans hup (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) hif) (by unfold v0; positivity))
  rw [b1 _ _ _ (by unfold t0; split_ifs <;> omega)]
  have hlow : q1 r * (t ^ (o0 r (τ - 1)) * t ^ i0 r) ≤ q0 p (t0 r τ) := by
    simpa [hscale, mul_comm, mul_left_comm, mul_assoc] using hp
  linarith

lemma w7 {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t)
    (hT : 64 * (v0 r / q1 r) ^ 2 ≤ t ^ i0 r)
    (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ y0 r t ∧
      IsMinOn (p0 r t μ) (y0 r t) (path μ))
    {τ : ℕ} (hτ : 1 ≤ τ) (hτ2 : τ ≤ 2 ^ (r - 1)) :
    path (t ^ f0 r (τ - 1)) ≠ path (t ^ f0 r τ) := by
  intro hsame
  have hgap := s3 hr ht hT path hpath hτ hτ2
  rw [hsame, sub_self] at hgap
  have hzero : q0 (0 : Space (2 * r)) (t0 r τ) = 0 := by
    unfold q0
    split_ifs <;> simp
  rw [hzero] at hgap
  have hL : 0 < q1 r := by unfold q1; positivity
  have hKL : 1 ≤ v0 r / q1 r := m2 r (by omega)
  have h64 : v0 r / q1 r < 64 * (v0 r / q1 r) ^ 2 := by
    nlinarith [hKL]
  have hTL : v0 r / q1 r < t ^ i0 r := lt_of_lt_of_le h64 hT
  have hA : 0 < q1 r * t ^ i0 r - v0 r := by
    have hmul : v0 r < t ^ i0 r * q1 r := (div_lt_iff₀ hL).mp hTL
    linarith
  have hpos : 0 < t ^ (o0 r (τ - 1)) :=
    Real.rpow_pos_of_pos (by linarith) _
  nlinarith

lemma n1 {a b M : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ M) (hb : b ≤ M) :
    |a - b| ≤ M := by
  rw [abs_le]
  constructor <;> linarith

lemma o7 {r : ℕ} (hr : 3 ≤ r) {t : ℝ} (ht : 1 < t)
    (hT : 64 * (v0 r / q1 r) ^ 2 ≤ t ^ i0 r)
    (path : ℝ → Space (2 * r))
    (hpath : ∀ μ, 0 < μ → path μ ∈ y0 r t ∧
      IsMinOn (p0 r t μ) (y0 r t) (path μ))
    {τ : ℕ} (hτ : 1 ≤ τ) (hτm : τ ≤ 2 ^ (r - 1) - 1) :
    Real.pi / 3 ≤
      angle (path (t ^ f0 r τ) - path (t ^ f0 r (τ - 1)))
        (path (t ^ f0 r (τ + 1)) - path (t ^ f0 r τ)) := by
  have ht0 : 0 < t := by linarith
  have hτle : τ ≤ 2 ^ (r - 1) := by omega
  have hτprev : τ - 1 ≤ 2 ^ (r - 1) := by omega
  have hτnext : τ + 1 ≤ 2 ^ (r - 1) := by omega
  set T : ℝ := t ^ i0 r with hTdef
  set σ : ℝ := t ^ o0 r (τ - 1) with hσdef
  set K : ℝ := v0 r with hKdef
  set L : ℝ := q1 r with hLdef
  set A : ℝ := L * T - K with hAdef
  have hKpos : 0 < K := by rw [hKdef]; unfold v0; positivity
  have hLpos : 0 < L := by rw [hLdef]; unfold q1; positivity
  have hσpos : 0 < σ := by rw [hσdef]; exact Real.rpow_pos_of_pos ht0 _
  have hTpos : 0 < T := by rw [hTdef]; exact Real.rpow_pos_of_pos ht0 _
  have hKL : 1 ≤ K / L := by simpa [← hKdef, ← hLdef] using m2 r (by omega)
  have hKT : 64 * (K / L) ^ 2 ≤ T := by simpa [← hKdef, ← hLdef, ← hTdef] using hT
  have hApos : 0 < A := by
    have h64 : K / L < 64 * (K / L) ^ 2 := by nlinarith [hKL]
    have hTL : K / L < T := lt_of_lt_of_le h64 hKT
    have hmul : K < T * L := (div_lt_iff₀ hLpos).mp hTL
    rw [hAdef]
    linarith
  have hclear : 8 * K ^ 2 * T ≤ A ^ 2 := by
    have h := g6 hKpos hLpos hKL hKT
    simpa [hAdef] using h
  have hTge : ↑(2 * r) ≤ T := by
    have h2 : ↑(2 * r) ≤ K / L := by simpa [← hKdef, ← hLdef] using y4 r (by omega)
    have hsq : K / L ≤ 64 * (K / L) ^ 2 := by nlinarith [hKL]
    exact le_trans (le_trans h2 hsq) hKT
  have hT1 : (1 : ℝ) ≤ T := by
    have hone : (1 : ℝ) ≤ ↑(2 * r) := by exact_mod_cast (show 1 ≤ 2 * r by omega)
    exact le_trans hone hTge
  have hpow1 : t ^ (o0 r τ) = σ * T := by
    rw [c1 r τ hτ, Real.rpow_add ht0, ← hσdef, ← hTdef]
  have hpow2 : t ^ (o0 r (τ + 1)) = σ * T * T := by
    have hpred : (τ + 1) - 1 = τ := by omega
    have hsum : o0 r (τ + 1) = o0 r (τ - 1) + i0 r + i0 r := by
      rw [c1 r (τ + 1) (by omega), hpred, c1 r τ hτ]
    have hgroup : o0 r (τ - 1) + i0 r + i0 r =
        (o0 r (τ - 1) + i0 r) + i0 r := by ring
    rw [hsum, hgroup, Real.rpow_add ht0, Real.rpow_add ht0, ← hσdef, ← hTdef]
  obtain ⟨hpS, hpMin⟩ := l2 (by omega) ht path hpath hτle
  obtain ⟨hqS, hqMin⟩ := l2 (by omega) ht path hpath hτprev
  obtain ⟨huS, huMin⟩ := l2 (by omega) ht path hpath hτnext
  set p := path (t ^ f0 r τ)
  set q := path (t ^ f0 r (τ - 1))
  set nxt := path (t ^ f0 r (τ + 1))
  set α := t0 r τ with hαdef
  set β := t0 r (τ + 1) with hβdef
  have hαβ : α ≠ β := by simpa [hαdef, hβdef] using v2 r τ (by omega)
  have hαlt : α < 2 * r := by rw [hαdef]; unfold t0; split_ifs <;> omega
  have hβlt : β < 2 * r := by rw [hβdef]; unfold t0; split_ifs <;> omega
  have hp_all : ∀ k, k < 2 * r → q0 p k ≤ K * σ * T := by
    intro k hk
    have h := v1 hr ht hτle hk hpS hpMin
    have h' : q0 p k ≤ K * (σ * T) := by simpa [← hKdef, hpow1] using h
    linarith [h']
  have hq_all : ∀ k, k < 2 * r → q0 q k ≤ K * σ := by
    intro k hk
    have h := v1 hr ht hτprev hk hqS hqMin
    simpa [← hKdef, ← hσdef] using h
  have hu_all : ∀ k, k < 2 * r → q0 nxt k ≤ K * σ * T * T := by
    intro k hk
    have h := v1 hr ht hτnext hk huS huMin
    have h' : q0 nxt k ≤ K * (σ * T * T) := by simpa [← hKdef, hpow2] using h
    linarith [h']
  have hp_off : ∀ k, k < 2 * r → k ≠ α → q0 p k ≤ K * σ := by
    intro k hk hkα
    have hup := f1 hr ht hτle hk hpS hpMin
    have hif : (if k = t0 r τ then o0 r τ else o0 r τ - i0 r) ≤
        o0 r (τ - 1) := by
      rw [if_neg (by simpa [hαdef] using hkα)]
      rw [c1 r τ hτ]
      have hδnn : 0 ≤ i0 r := by unfold i0; positivity
      linarith
    have hle : q0 p k ≤ v0 r * t ^ (o0 r (τ - 1)) :=
      le_trans hup (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) hif) (by unfold v0; positivity))
    simpa [← hKdef, ← hσdef] using hle
  have hu_off : ∀ k, k < 2 * r → k ≠ β → q0 nxt k ≤ K * σ * T := by
    intro k hk hkβ
    have hup := f1 hr ht hτnext hk huS huMin
    have hif : (if k = t0 r (τ + 1) then o0 r (τ + 1)
        else o0 r (τ + 1) - i0 r) ≤ o0 r τ := by
      rw [if_neg (by simpa [hβdef] using hkβ)]
      have hpred : (τ + 1) - 1 = τ := by omega
      rw [c1 r (τ + 1) (by omega), hpred]
      exact le_of_eq (by ring)
    have hle : q0 nxt k ≤ v0 r * t ^ (o0 r τ) :=
      le_trans hup (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) hif) (by unfold v0; positivity))
    have h' : q0 nxt k ≤ K * (σ * T) := by simpa [← hKdef, hpow1] using hle
    linarith [h']
  have hnn : ∀ {y : Space (2 * r)}, y ∈ y0 r t → ∀ k, k < 2 * r → 0 ≤ q0 y k := by
    intro y hy k hk
    exact n2 (by omega) ht0 (a1 t hy) k hk
  set v := p - q
  set w := nxt - p
  have hvα : A * σ ≤ q0 v α := by
    have hgap := s3 hr ht hT path hpath hτ hτle
    rw [← hTdef, ← hσdef, ← hKdef, ← hLdef, ← hAdef] at hgap
    simpa only [v, p, q, α] using hgap
  have hwβ : A * σ * T ≤ q0 w β := by
    have hgap := s3 hr ht hT path hpath (by omega : 1 ≤ τ + 1) hτnext
    have hpred : (τ + 1) - 1 = τ := by omega
    rw [hpred] at hgap
    rw [hpow1, ← hTdef, ← hKdef, ← hLdef, ← hAdef] at hgap
    have hgap' : A * σ * T ≤
        q0 (path (t ^ f0 r (τ + 1)) - path (t ^ f0 r τ)) (t0 r (τ + 1)) := by
      have hassoc : A * (σ * T) = A * σ * T := by ring
      linarith only [hgap, hassoc]
    simpa only [w, nxt, p, β] using hgap'
  have hv_abs_off : ∀ k, k < 2 * r → k ≠ α → |q0 v k| ≤ K * σ := by
    intro k hk hkα
    have hvk : q0 v k = q0 p k - q0 q k := by simpa [v] using b1 p q k hk
    rw [hvk]
    exact n1 (hnn hpS k hk) (hnn hqS k hk) (hp_off k hk hkα) (hq_all k hk)
  have hw_abs_off : ∀ k, k < 2 * r → k ≠ β → |q0 w k| ≤ K * σ * T := by
    intro k hk hkβ
    have hwk : q0 w k = q0 nxt k - q0 p k := by
      simpa [w] using b1 nxt p k hk
    rw [hwk]
    exact n1 (hnn huS k hk) (hnn hpS k hk) (hu_off k hk hkβ) (hp_all k hk)
  have hvα_abs : |q0 v α| ≤ K * σ * T := by
    have hle : q0 v α ≤ q0 p α := by
      have hvk : q0 v α = q0 p α - q0 q α := by
        simpa [v] using b1 p q α hαlt
      linarith [hvk, hnn hqS α hαlt]
    have hnnα : 0 ≤ q0 v α := le_trans (le_of_lt (mul_pos hApos hσpos)) hvα
    have habs : |q0 v α| ≤ q0 p α := by
      rw [abs_of_nonneg hnnα]
      exact hle
    exact le_trans habs (hp_all α hαlt)
  have hwβ_abs : |q0 w β| ≤ K * σ * T * T := by
    have hle : q0 w β ≤ q0 nxt β := by
      have hwk : q0 w β = q0 nxt β - q0 p β := by
        simpa [w] using b1 nxt p β hβlt
      linarith [hwk, hnn hpS β hβlt]
    have hnnβ : 0 ≤ q0 w β := by
      have hpos : 0 < A * σ * T := by positivity
      linarith only [hpos, hwβ]
    have habs : |q0 w β| ≤ q0 nxt β := by
      rw [abs_of_nonneg hnnβ]
      exact hle
    exact le_trans habs (hu_all β hβlt)
  have hv_norm : A * σ ≤ ‖v‖ := by
    have habs := t2 v α hαlt
    have hnnα : 0 ≤ q0 v α := le_trans (le_of_lt (mul_pos hApos hσpos)) hvα
    rw [abs_of_nonneg hnnα] at habs
    exact le_trans hvα habs
  have hw_norm : A * σ * T ≤ ‖w‖ := by
    have habs := t2 w β hβlt
    have hnnβ : 0 ≤ q0 w β := by
      have hpos : 0 < A * σ * T := by positivity
      linarith
    rw [abs_of_nonneg hnnβ] at habs
    exact le_trans hwβ habs
  let f : Fin (2 * r) → ℝ := fun k => |q0 v k.val| * |q0 w k.val|
  let αF : Fin (2 * r) := ⟨α, hαlt⟩
  let βF : Fin (2 * r) := ⟨β, hβlt⟩
  have hFne : αF ≠ βF := by
    intro h
    apply hαβ
    exact congrArg Fin.val h
  have hβmem : βF ∈ (univ : Finset (Fin (2 * r))).erase αF := by
    rw [mem_erase]
    exact ⟨hFne.symm, mem_univ _⟩
  let rest : Finset (Fin (2 * r)) := ((univ : Finset (Fin (2 * r))).erase αF).erase βF
  have hdecomp : ∑ k : Fin (2 * r), f k = f αF + f βF + ∑ k ∈ rest, f k := by
    have h1 := add_sum_erase (univ : Finset (Fin (2 * r))) f (mem_univ αF)
    have h2 := add_sum_erase ((univ : Finset (Fin (2 * r))).erase αF) f hβmem
    rw [← h1, ← h2, ← add_assoc]
  have hrest : ∑ k ∈ rest, f k ≤ ↑(2 * r) * ((K * σ) * (K * σ * T)) := by
    have hterm : ∀ k ∈ rest, f k ≤ (K * σ) * (K * σ * T) := by
      intro k hk
      have hkβ : k ≠ βF := (mem_erase.mp hk).1
      have hkα : k ≠ αF := (mem_erase.mp (mem_erase.mp hk).2).1
      have hvk : |q0 v k.val| ≤ K * σ :=
        hv_abs_off k.val k.isLt (by intro h; exact hkα (Fin.ext h))
      have hwk : |q0 w k.val| ≤ K * σ * T :=
        hw_abs_off k.val k.isLt (by intro h; exact hkβ (Fin.ext h))
      have hwk' : |q0 w k.val| ≤ K * σ * T := hwk
      exact mul_le_mul hvk hwk' (abs_nonneg _) (by positivity)
    have hsum := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul] at hsum
    have hcard : rest.card ≤ 2 * r := by
      simpa [Fintype.card_fin] using card_le_univ rest
    have hcardR : (rest.card : ℝ) ≤ ↑(2 * r) := by exact_mod_cast hcard
    exact le_trans hsum (mul_le_mul_of_nonneg_right hcardR (by positivity))
  have hfα : f αF ≤ (K * σ * T) * (K * σ * T) := by
    have hwα : |q0 w α| ≤ K * σ * T := hw_abs_off α hαlt hαβ
    exact mul_le_mul hvα_abs hwα (abs_nonneg _) (by positivity)
  have hfβ : f βF ≤ (K * σ) * (K * σ * T * T) := by
    have hvβ : |q0 v β| ≤ K * σ := hv_abs_off β hβlt hαβ.symm
    exact mul_le_mul hvβ hwβ_abs (abs_nonneg _) (by positivity)
  have hsum_le : ∑ k : Fin (2 * r), f k ≤ 3 * K ^ 2 * σ ^ 2 * T ^ 2 := by
    have hbound : ∑ k : Fin (2 * r), f k ≤
        (K * σ * T) * (K * σ * T) + (K * σ) * (K * σ * T * T) +
          ↑(2 * r) * ((K * σ) * (K * σ * T)) := by
      rw [hdecomp]
      linarith only [hrest, hfα, hfβ]
    have hscaled : ↑(2 * r) * ((K * σ) * (K * σ * T)) ≤ T * ((K * σ) * (K * σ * T)) :=
      mul_le_mul_of_nonneg_right hTge (by positivity)
    calc
      ∑ k : Fin (2 * r), f k ≤
          (K * σ * T) * (K * σ * T) + (K * σ) * (K * σ * T * T) +
            ↑(2 * r) * ((K * σ) * (K * σ * T)) := hbound
      _ ≤ (K * σ * T) * (K * σ * T) + (K * σ) * (K * σ * T * T) +
            T * ((K * σ) * (K * σ * T)) := by linarith only [hscaled]
      _ = 3 * K ^ 2 * σ ^ 2 * T ^ 2 := by ring
  have hinner_le : |inner ℝ v w| ≤ 3 * K ^ 2 * σ ^ 2 * T ^ 2 := by
    have hsum : |inner ℝ v w| ≤ ∑ k : Fin (2 * r), f k := by
      rw [t6]
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      refine sum_le_sum ?_
      intro k _
      exact le_of_eq (abs_mul _ _)
    exact le_trans hsum hsum_le
  have hprod : (A * σ) * (A * σ * T) ≤ ‖v‖ * ‖w‖ :=
    mul_le_mul hv_norm hw_norm (by positivity) (norm_nonneg _)
  have hhalf : 3 * K ^ 2 * σ ^ 2 * T ^ 2 ≤ (1 / 2) * ((A * σ) * (A * σ * T)) := by
    have h6 : 6 * K ^ 2 * T ≤ A ^ 2 := by
      have hx : 0 ≤ K ^ 2 * T := by positivity
      have hcoeff : (6 : ℝ) * (K ^ 2 * T) ≤ 8 * (K ^ 2 * T) := by linarith only [hx]
      have hleft : 6 * K ^ 2 * T = 6 * (K ^ 2 * T) := by ring
      have hright : 8 * K ^ 2 * T = 8 * (K ^ 2 * T) := by ring
      have hle : 6 * K ^ 2 * T ≤ 8 * K ^ 2 * T := by
        rw [hleft, hright]
        exact hcoeff
      exact le_trans hle hclear
    have hcore : 3 * K ^ 2 * T ≤ (1 / 2) * A ^ 2 := by
      have htwice : 2 * (3 * K ^ 2 * T) = 6 * K ^ 2 * T := by ring
      have hhalfA : 2 * ((1 / 2) * A ^ 2) = A ^ 2 := by ring
      have hmul2 : 2 * (3 * K ^ 2 * T) ≤ 2 * ((1 / 2) * A ^ 2) := by
        rw [htwice, hhalfA]
        exact h6
      exact (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp hmul2
    have hmul : 3 * K ^ 2 * T * (σ ^ 2 * T) ≤ ((1 / 2) * A ^ 2) * (σ ^ 2 * T) :=
      mul_le_mul_of_nonneg_right hcore (by positivity)
    have hl : 3 * K ^ 2 * σ ^ 2 * T ^ 2 = 3 * K ^ 2 * T * (σ ^ 2 * T) := by ring
    have hrgt : (1 / 2) * ((A * σ) * (A * σ * T)) = ((1 / 2) * A ^ 2) * (σ ^ 2 * T) := by ring
    rw [hl, hrgt]
    exact hmul
  have hden : 0 < ‖v‖ * ‖w‖ := by
    have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (mul_pos hApos hσpos) hv_norm
    have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw_norm
    exact mul_pos hvpos hwpos
  have hcos : cos (angle v w) ≤ 1 / 2 := by
    rw [cos_angle]
    have habs : inner ℝ v w / (‖v‖ * ‖w‖) ≤ |inner ℝ v w| / (‖v‖ * ‖w‖) :=
      div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hden)
    have hfrac : |inner ℝ v w| / (‖v‖ * ‖w‖) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      have hchain : |inner ℝ v w| ≤ (1 / 2) * (‖v‖ * ‖w‖) := by
        have hmid : |inner ℝ v w| ≤ (1 / 2) * ((A * σ) * (A * σ * T)) := by
          linarith only [hinner_le, hhalf]
        have hscale : (1 / 2) * ((A * σ) * (A * σ * T)) ≤ (1 / 2) * (‖v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
        linarith only [hmid, hscale]
      linarith only [hchain]
    linarith only [habs, hfrac]
  by_contra hlt
  have hlt' : angle v w < Real.pi / 3 := by simpa using hlt
  have hpi3 : Real.pi / 3 ≤ Real.pi := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith only [hpi]
  have hcos_lt : cos (Real.pi / 3) < cos (angle v w) :=
    cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg v w) hpi3 hlt'
  rw [cos_pi_div_three] at hcos_lt
  linarith only [hcos, hcos_lt]

end ContHirsch

open ContHirsch

theorem OMA.solution :
    type_of% @OMA.S_opg_continous_analogue_of_hirsch_conjecture.main := by
  intro C hC
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_trans hC hN
    exact_mod_cast this
  let r : ℕ := 4 * N + 4
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  let m : ℕ := 2 ^ (r - 1) - 1
  have hm1 : m + 1 = 2 ^ (r - 1) := by
    dsimp [m]
    have hone : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by decide)
    omega
  have hδ : 0 < i0 r := by unfold i0; positivity
  obtain ⟨t, ht, hT⟩ := q5 (δ := i0 r)
    (target := 64 * (v0 r / q1 r) ^ 2) hδ
  have hpath_ex : ∀ μ : ℝ, 0 < μ → ∃ x : Space (2 * r),
      x ∈ y0 r t ∧ IsMinOn (p0 r t μ) (y0 r t) x :=
    fun μ hμ => a3 hr2 ht hμ
  let path : ℝ → Space (2 * r) := fun μ =>
    if hμ : 0 < μ then Classical.choose (hpath_ex μ hμ) else 0
  have hpath : ∀ μ : ℝ, 0 < μ → path μ ∈ y0 r t ∧
      IsMinOn (p0 r t μ) (y0 r t) (path μ) := by
    intro μ hμ
    simpa [path, dif_pos hμ] using Classical.choose_spec (hpath_ex μ hμ)
  have hprimal : IsPrimalPath (e1 r t) (n0 r t) (d0 r) path := by
    intro μ hμ
    obtain ⟨hx, hmin⟩ := hpath μ hμ
    refine ⟨hx, ?_⟩
    have hfun : p0 r t μ = fun x => inner ℝ (d0 r) x -
        μ * ∑ i : Fin (3 * r + 1), log (n0 r t i - inner ℝ (e1 r t i) x) := by
      ext x
      simp [p0, w0]
    rw [hfun] at hmin
    exact hmin
  have hc : d0 r ≠ 0 := by
    intro hz
    have h1 : q0 (d0 r) 0 = 1 := by
      rw [o1 _ 0 (by omega)]
      simp [d0]
    rw [hz] at h1
    simp [q0] at h1
  let time : Fin (m + 2) → ℝ := fun i => t ^ f0 r i.val
  have htime_pos : ∀ i, 0 < time i := fun i => Real.rpow_pos_of_pos (by linarith) _
  have hmono : StrictMono time := by
    intro i j hij
    have hval : i.val < j.val := hij
    have hlam : f0 r i.val < f0 r j.val := by
      unfold f0
      have hden : 0 < (2 : ℝ) ^ (r - 1) := by positivity
      exact (div_lt_div_iff_of_pos_right hden).mpr
        (by exact_mod_cast (by omega : 2 * i.val < 2 * j.val))
    exact rpow_lt_rpow_of_exponent_lt ht hlam
  have hdistinct : ∀ i : Fin (m + 1), path (time i.castSucc) ≠ path (time i.succ) := by
    intro i
    have hτ : 1 ≤ i.val + 1 := by omega
    have hτ2 : i.val + 1 ≤ 2 ^ (r - 1) := by
      have hi : i.val + 1 ≤ m + 1 := by omega
      simpa [hm1] using hi
    have hne := w7 hr ht hT path hpath hτ hτ2
    have hsub : (i.val + 1) - 1 = i.val := by omega
    rw [hsub] at hne
    simpa [time] using hne
  have hangle : ∀ i : Fin m, Real.pi / 3 ≤ angle
      ((path ∘ time) i.succ.castSucc - (path ∘ time) i.castSucc.castSucc)
      ((path ∘ time) i.succ.succ - (path ∘ time) i.succ.castSucc) := by
    intro i
    have hτ : 1 ≤ i.val + 1 := by omega
    have hτm : i.val + 1 ≤ 2 ^ (r - 1) - 1 := by
      have hlt : i.val < m := i.isLt
      have : i.val + 1 ≤ m := by omega
      have hmle : m ≤ 2 ^ (r - 1) - 1 := by
        have : m = 2 ^ (r - 1) - 1 := by dsimp [m]
        omega
      exact le_trans this hmle
    have hturn := o7 hr ht hT path hpath hτ hτm
    have hsub : (i.val + 1) - 1 = i.val := by omega
    have hadd : i.val + 1 + 1 = i.val + 2 := by omega
    rw [hsub, hadd] at hturn
    simpa [time, Function.comp] using hturn
  have hsumπ : ∑ i : Fin m, (Real.pi / 3) ≤ turningSum (path ∘ time) := by
    unfold turningSum
    refine sum_le_sum ?_
    intro i _
    exact hangle i
  have hconst : ∑ i : Fin m, (Real.pi / 3) = (m : ℝ) * (Real.pi / 3) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hident : (2 : ℝ) ^ (r - 1) = 8 * ((2 : ℝ) ^ N) ^ 4 := by
    have hrw : r - 1 = 4 * N + 3 := by dsimp [r]
    calc
      (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (4 * N + 3) := by rw [hrw]
      _ = (2 : ℝ) ^ (4 * N) * (2 : ℝ) ^ 3 := by rw [pow_add]
      _ = (2 : ℝ) ^ (4 * N) * 8 := by norm_num
      _ = ((2 : ℝ) ^ N) ^ 4 * 8 := by
        rw [show (4 * N : ℕ) = N * 4 by omega, pow_mul]
      _ = 8 * ((2 : ℝ) ^ N) ^ 4 := by ring
  have hbaseN : (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := by exact_mod_cast s5 N
  have hfour : ((N : ℝ) + 1) ^ 4 ≤ ((2 : ℝ) ^ N) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hbaseN 4
  have h8 : 8 * ((N : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ (r - 1) := by
    rw [hident]
    exact mul_le_mul_of_nonneg_left hfour (by norm_num)
  have h32 : 32 * ((N : ℝ) + 1) ^ 2 ≤ 8 * ((N : ℝ) + 1) ^ 4 := by
    have hsq4 : (4 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show 2 ≤ N + 1 by omega)
      nlinarith
    nlinarith [hsq4]
  have hrEq : (r : ℝ) = 4 * (N : ℝ) + 4 := by
    dsimp [r]
    norm_cast
  have hncast : (↑(3 * r + 1) : ℝ) = 3 * (r : ℝ) + 1 := by norm_cast
  have hpoly : (N : ℝ) * ↑(3 * r + 1) = 12 * (N : ℝ) ^ 2 + 13 * (N : ℝ) := by
    rw [hncast, hrEq]
    ring
  have hgapN : 12 * (N : ℝ) ^ 2 + 13 * (N : ℝ) + 1 < 32 * ((N : ℝ) + 1) ^ 2 := by
    nlinarith
  have hbig : (N : ℝ) * ↑(3 * r + 1) < (2 : ℝ) ^ (r - 1) - 1 := by
    linarith [hpoly, hgapN, h32, h8]
  have hmR : (m : ℝ) = (2 : ℝ) ^ (r - 1) - 1 := by
    have hcast : (m : ℝ) + 1 = (2 : ℝ) ^ (r - 1) := by exact_mod_cast hm1
    linarith
  have hCn : C * ↑(3 * r + 1) < (m : ℝ) := by
    have hnpos : (0 : ℝ) < ↑(3 * r + 1) := by positivity
    have hmul : C * ↑(3 * r + 1) < (N : ℝ) * ↑(3 * r + 1) :=
      mul_lt_mul_of_pos_right hN hnpos
    linarith [hmul, hbig, hmR]
  have hpi : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hturngt : (m : ℝ) < (m : ℝ) * (Real.pi / 3) := by
    have hm0 : 0 < (m : ℝ) := by
      have : 0 < m := by
        have : 1 ≤ m + 1 := by omega
        have : 2 ≤ 2 ^ (r - 1) := by
          have : 1 ≤ r - 1 := by omega
          exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
        omega
      exact_mod_cast this
    nlinarith [hpi, hm0]
  have hfinal : C * ↑(3 * r + 1) < turningSum (path ∘ time) := by
    linarith [hCn, hturngt, hsumπ, hconst]
  refine ⟨2 * r, 3 * r + 1, m, e1 r t, n0 r t, d0 r, path, time,
    x2 hr2 ht, ⟨j0 r t, l3 hr2 ht⟩, hc, hprimal,
    hmono, htime_pos, hdistinct, hfinal⟩


