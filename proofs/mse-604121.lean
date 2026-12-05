import OMAStatements.S_mse_604121
import Mathlib

open Set Filter
open scoped Topology

private theorem finite_num_fiber (ξ : ℝ) (hξ : 2 < ξ) (z : ℤ) :
    {q : ℚ | |ξ - (q : ℝ)| < 1 / (q.den : ℝ)^2 ∧ q.num = z}.Finite := by
  let s : Set ℚ := {q | |ξ - (q : ℝ)| < 1 / (q.den : ℝ)^2 ∧ q.num = z}
  have hinj : Set.InjOn Rat.den s := by
    intro p hp q hq he
    have hn : p.num = q.num := hp.2.trans hq.2.symm
    rw [← Rat.num_div_den p, ← Rat.num_div_den q, hn, he]
  have hb : Rat.den '' s ⊆ Set.Iic z.natAbs := by
    rintro d ⟨q, hq, rfl⟩
    have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
    have he : |ξ - (q : ℝ)| < 1 := by
      apply lt_of_lt_of_le hq.1
      apply (div_le_one₀ (by positivity)).2
      nlinarith
    have hqbig : (1 : ℝ) < q := by
      have := (abs_lt.mp he).2
      linarith
    have hqr : (1 : ℚ) < q := by exact_mod_cast hqbig
    have hn : (q.den : ℚ) < q.num := by
      have hp : (0 : ℚ) < q.den := by exact_mod_cast q.pos
      have hh := mul_lt_mul_of_pos_left hqr hp
      simpa [mul_comm, Rat.mul_den_eq_num] using hh
    have hn' : (q.den : ℤ) ≤ q.num := by exact_mod_cast hn.le
    have hn'' : q.den ≤ q.num.natAbs := by omega
    simpa [hq.2] using hn''
  exact (Set.finite_Iic z.natAbs |>.subset hb).of_finite_image hinj

private theorem numerator_infinite (ξ : ℝ) (hξ : Irrational ξ) (hξ2 : 2 < ξ) :
    (Rat.num '' {q : ℚ | |ξ - (q : ℝ)| < 1 / (q.den : ℝ)^2}).Infinite := by
  let s : Set ℚ := {q | |ξ - (q : ℝ)| < 1 / (q.den : ℝ)^2}
  have hs : s.Infinite := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ
  intro himg
  apply hs
  apply Set.Finite.of_finite_fibers Rat.num himg
  intro z hz
  convert finite_num_fiber ξ hξ2 z using 1
  ext q
  simp [s]

private theorem image_infinite (ξ : ℝ) (hξ : Irrational ξ) (hξ2 : 2 < ξ)
    (m : ℕ) (hm : m ≠ 0) :
    ((fun q : ℚ => (q.num : ℚ) / m) ''
      {q : ℚ | |ξ - (q : ℝ)| < 1 / (q.den : ℝ)^2}).Infinite := by
  have hn := numerator_infinite ξ hξ hξ2
  let g : ℤ → ℚ := fun z => (z : ℚ) / m
  have hgi : Function.Injective g := by
    intro a b h
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    dsimp [g] at h
    field_simp at h
    exact_mod_cast h
  have h := hn.image hgi.injOn
  convert h using 1
  ext q
  simp [g]

theorem OMA.solution : type_of% @OMA.S_mse_604121.main := by
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.pi + 1) / c + 1)
  have hm1 : (1 : ℝ) < m := by
    have hp : 0 < (Real.pi + 1) / c := div_pos (by linarith [Real.pi_pos]) hc
    linarith
  have hm0 : m ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans zero_lt_one hm1))
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hmc : (Real.pi + 1) / m < c := by
    have hc' := (div_lt_iff₀ hc).mp (by linarith : (Real.pi + 1) / c < m)
    exact (div_lt_iff₀ hmR).2 (by nlinarith)
  have hirr : Irrational ((m : ℝ) * Real.pi) := irrational_pi.natCast_mul hm0
  have hbig : (2 : ℝ) < m * Real.pi := by nlinarith [Real.pi_gt_three]
  let s : Set ℚ := {q | |(m : ℝ) * Real.pi - (q : ℝ)| < 1 / (q.den : ℝ)^2}
  have hinf := image_infinite ((m : ℝ) * Real.pi) hirr hbig m hm0
  refine ⟨m, hinf.mono ?_⟩
  rintro v ⟨q, hq, rfl⟩
  constructor
  · have hd : (((q.num : ℚ) / m).den : ℤ) ∣ (m : ℤ) := by
      convert Rat.den_dvd q.num m using 1 <;> norm_cast <;> rw [← Rat.intCast_div_eq_divInt] <;> norm_cast
    have := Int.le_of_dvd (by exact_mod_cast Nat.pos_of_ne_zero hm0) hd
    exact_mod_cast this
  · have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
    have hdpos : (0 : ℝ) < q.den := by positivity
    have hnum : (q : ℝ) = (q.num : ℝ) / q.den := by
      exact_mod_cast (Rat.num_div_den q).symm
    have hq' : |(m : ℝ) * Real.pi - (q.num : ℝ) / q.den| < 1 / (q.den : ℝ)^2 := by
      simpa [hnum] using hq
    have hlow := (abs_lt.mp hq').1
    have hupp := (abs_lt.mp hq').2
    have hsmall : (1 : ℝ) / (q.den : ℝ)^2 ≤ 1 := (div_le_one₀ (by positivity)).2 (by nlinarith)
    have hqp : (0 : ℝ) < (q.num : ℝ) := by
      have ht : 1 < (q.num : ℝ) / q.den := by linarith
      exact (div_pos_iff_of_pos_right hdpos).mp (by linarith : 0 < (q.num : ℝ) / q.den)
    have hQbound : |(q.num : ℝ) / m| ≤ (Real.pi + 1) * q.den := by
      rw [abs_of_nonneg (div_nonneg hqp.le hmR.le)]
      apply (div_le_iff₀ hmR).2
      have ht : (q.num : ℝ) / q.den < (m : ℝ) * Real.pi + 1 := by linarith
      have ht' := (div_lt_iff₀ hdpos).mp ht
      nlinarith
    have hdist : |(q.num : ℝ) / m - (q.den : ℝ) * Real.pi| <
        1 / ((m : ℝ) * q.den) := by
      apply abs_lt.mpr
      constructor
      · have hh := hupp
        field_simp at hh ⊢
        nlinarith
      · have hh := hlow
        field_simp at hh ⊢
        nlinarith
    have hsin : |Real.sin ((q.num : ℝ) / m)| ≤
        |(q.num : ℝ) / m - (q.den : ℝ) * Real.pi| := by
      have hs : |Real.sin ((q.num : ℝ) / m - (q.den : ℝ) * Real.pi)| ≤ |(q.num : ℝ) / m - (q.den : ℝ) * Real.pi| := Real.abs_sin_le_abs
      rw [Real.sin_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hs
      exact hs
    have hprod : |(q.num : ℝ) / m| * |Real.sin ((q.num : ℝ) / m)| <
        (Real.pi + 1) / m := by
      have hnon : 0 ≤ |Real.sin ((q.num : ℝ) / m)| := abs_nonneg _
      have hb : 0 < (Real.pi + 1) * q.den := by positivity
      calc
        _ ≤ ((Real.pi + 1) * q.den) * |Real.sin ((q.num : ℝ) / m)| := mul_le_mul_of_nonneg_right hQbound hnon
        _ ≤ ((Real.pi + 1) * q.den) * |(q.num : ℝ) / m - (q.den : ℝ) * Real.pi| := mul_le_mul_of_nonneg_left hsin hb.le
        _ < ((Real.pi + 1) * q.den) * (1 / ((m : ℝ) * q.den)) := mul_lt_mul_of_pos_left hdist hb
        _ = (Real.pi + 1) / m := by field_simp
    push_cast
    rw [abs_mul]
    exact lt_trans hprod hmc