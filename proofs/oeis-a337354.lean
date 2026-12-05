import OMAStatements.S_oeis_a337354
import Mathlib

namespace OMA.Aux_oeis_a337354

open Filter Finset

/-- The product over the blocks of four. -/
def P (N : ℕ) : ℚ :=
  ∏ k ∈ range N, ((4 * (k : ℚ) + 4) * (4 * k + 1)) / ((4 * k + 3) * (4 * k + 2))

theorem ceil_half (i : ℕ) : ⌈(i : ℚ) / 2⌉₊ = (i + 1) / 2 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
  · have h1 : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
    rw [h1, Nat.ceil_natCast]; omega
  · have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [h2, Nat.ceil_eq_iff (by omega)]
    constructor
    · simp only [Nat.add_sub_cancel]; push_cast; linarith
    · push_cast; linarith

theorem prod_four {M : Type*} [CommMonoid M] (h : ℕ → M) (N : ℕ) :
    ∏ j ∈ range (4 * N), h j =
      ∏ k ∈ range N, (h (4 * k) * h (4 * k + 1) * h (4 * k + 2) * h (4 * k + 3)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 4 * (N + 1) = 4 * N + 1 + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ,
      prod_range_succ, prod_range_succ, prod_range_succ, ih]
    simp only [mul_assoc]

theorem f_four (N : ℕ) : OMA.S_oeis_a337354.f (4 * N) = P N := by
  unfold OMA.S_oeis_a337354.f P
  simp only [ceil_half]
  rw [← prod_range_reflect, prod_four]
  refine prod_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  obtain ⟨m, rfl⟩ : ∃ m, N = k + 1 + m := ⟨N - (k + 1), by omega⟩
  have e0 : 4 * (k + 1 + m) - 1 - 4 * k = 4 * m + 3 := by omega
  have e1 : 4 * (k + 1 + m) - 1 - (4 * k + 1) = 4 * m + 2 := by omega
  have e2 : 4 * (k + 1 + m) - 1 - (4 * k + 2) = 4 * m + 1 := by omega
  have e3 : 4 * (k + 1 + m) - 1 - (4 * k + 3) = 4 * m := by omega
  have d0 : (4 * m + 3 + 1) / 2 = 2 * (m + 1) := by omega
  have d1 : (4 * m + 2 + 1) / 2 = 2 * m + 1 := by omega
  have d2 : (4 * m + 1 + 1) / 2 = 2 * m + 1 := by omega
  have d3 : (4 * m + 1) / 2 = 2 * m := by omega
  have p0 : (-1 : ℤ) ^ (2 * (m + 1)) = 1 := by rw [pow_mul]; simp
  have p1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  have p3 : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul]; simp
  have b0 : ((4 * (k + 1 + m) : ℕ) : ℚ) - ((4 * m + 3 : ℕ) : ℚ) = 4 * k + 1 := by
    push_cast; ring
  have b1 : ((4 * (k + 1 + m) : ℕ) : ℚ) - ((4 * m + 2 : ℕ) : ℚ) = 4 * k + 2 := by
    push_cast; ring
  have b2 : ((4 * (k + 1 + m) : ℕ) : ℚ) - ((4 * m + 1 : ℕ) : ℚ) = 4 * k + 3 := by
    push_cast; ring
  have b3 : ((4 * (k + 1 + m) : ℕ) : ℚ) - ((4 * m : ℕ) : ℚ) = 4 * k + 4 := by
    push_cast; ring
  rw [e0, e1, e2, e3, d0, d1, d2, d3, p0, p1, p3, b0, b1, b2, b3]
  simp only [zpow_one, zpow_neg_one]
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem prods (m : ℕ) :
    (∏ j ∈ range m, ((1 / 4 : ℝ) + j)) * (∏ j ∈ range m, ((1 : ℝ) + j)) =
      ((P m : ℚ) : ℝ) * ((∏ j ∈ range m, ((3 / 4 : ℝ) + j)) * (∏ j ∈ range m, ((1 / 2 : ℝ) + j))) := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    have hP : ((P (m + 1) : ℚ) : ℝ) =
        ((P m : ℚ) : ℝ) * (((4 * (m : ℝ) + 4) * (4 * m + 1)) / ((4 * m + 3) * (4 * m + 2))) := by
      unfold P
      rw [prod_range_succ]
      push_cast
      ring
    have ht : (((4 * (m : ℝ) + 4) * (4 * m + 1)) / ((4 * m + 3) * (4 * m + 2))) *
        ((3 / 4 + (m : ℝ)) * (1 / 2 + m)) = (1 / 4 + (m : ℝ)) * (1 + m) := by
      have h3 : (4 * (m : ℝ) + 3) ≠ 0 := by positivity
      have h2 : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
    rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ, hP]
    linear_combination (1 / 4 + (m : ℝ)) * (1 + m) * ih -
      ((P m : ℚ) : ℝ) * (∏ j ∈ range m, ((3 / 4 : ℝ) + j)) * (∏ j ∈ range m, ((1 / 2 : ℝ) + j)) * ht

theorem alg (x y z w F a b c d p : ℝ) (hz : z ≠ 0) (hw : w ≠ 0) (hF : F ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (h : x * y = z * w) (hp : c * d = p * (a * b)) :
    (x * F / a) * (y * F / b) / ((z * F / c) * (w * F / d)) = p := by
  have e : (x * F / a) * (y * F / b) / ((z * F / c) * (w * F / d)) =
      (x * y) * (c * d) / ((z * w) * (a * b)) := by
    field_simp
  rw [e, h, hp]
  field_simp

theorem Q_eq (n : ℕ) (hn : 1 ≤ n) :
    Real.GammaSeq (3 / 4) n * Real.GammaSeq (1 / 2) n /
      (Real.GammaSeq (1 / 4) n * Real.GammaSeq 1 n) = ((P (n + 1) : ℚ) : ℝ) := by
  unfold Real.GammaSeq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ s : ℝ, 0 < s → (∏ j ∈ range (n + 1), (s + j)) ≠ 0 := by
    intro s hs
    refine (prod_pos fun j _ => ?_).ne'
    positivity
  refine alg _ _ _ _ _ _ _ _ _ _ (Real.rpow_pos_of_pos hn0 _).ne' (Real.rpow_pos_of_pos hn0 _).ne'
    (by positivity) (hpos _ (by norm_num)) (hpos _ (by norm_num)) (hpos _ (by norm_num))
    (hpos _ (by norm_num)) ?_ (prods (n + 1))
  rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
  norm_num

theorem const_eq :
    Real.Gamma (3 / 4) * Real.Gamma (1 / 2) / (Real.Gamma (1 / 4) * Real.Gamma 1) =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (3 / 4) ^ 2 := by
  have hr := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show Real.pi * (1 / 4) = Real.pi / 4 by ring,
    Real.sin_pi_div_four] at hr
  have hG : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG4 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hs : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have ht : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have ht2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) = (√2 * √Real.pi)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  have hr' : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = √2 * √Real.pi ^ 2 := by
    rw [hr, hs2, div_eq_iff (by positivity)]
    linear_combination (-(Real.pi / 2)) * ht2
  rw [hc, Real.Gamma_one, Real.Gamma_one_half_eq, mul_one]
  rw [eq_comm, inv_mul_eq_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination Real.Gamma (3 / 4) * hr'

theorem tendsto_P :
    Tendsto (fun n : ℕ => ((P n : ℚ) : ℝ)) atTop
      (nhds ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (3 / 4) ^ 2)) := by
  have hG4 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG1 : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos (by norm_num)
  have h := ((Real.GammaSeq_tendsto_Gamma (3 / 4)).mul (Real.GammaSeq_tendsto_Gamma (1 / 2))).div
    ((Real.GammaSeq_tendsto_Gamma (1 / 4)).mul (Real.GammaSeq_tendsto_Gamma 1))
    (mul_pos hG4 hG1).ne'
  rw [const_eq] at h
  have h2 : Tendsto (fun n : ℕ => ((P (n + 1) : ℚ) : ℝ)) atTop
      (nhds ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (3 / 4) ^ 2)) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Q_eq n hn
  exact (tendsto_add_atTop_iff_nat 1).mp h2

end OMA.Aux_oeis_a337354

theorem OMA.solution : type_of% @OMA.S_oeis_a337354.main := by
  have h := OMA.Aux_oeis_a337354.tendsto_P
  refine h.congr fun n => ?_
  unfold OMA.S_oeis_a337354.a OMA.S_oeis_a337354.A337355
  rw [OMA.Aux_oeis_a337354.f_four, Rat.cast_def]
