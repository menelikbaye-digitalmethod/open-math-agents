import OMAStatements.S_mo_387532
import Mathlib

-- Disproof of mo-387532: for a₀ = 101/100 and b₀ = 1 the sequence b grows without bound.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Interval arithmetic for seven steps puts (a_7, b_7) in [57.02, 58.9] × [16.56, 17.68], so
-- a_7 ≤ 8 b_7 - 64. That inequality is preserved by the recursion, and while it holds
-- b_{n+1} ≥ (9/8) b_n, so b_n → ∞.

namespace OMA.P_mo_387532

open OMA.S_mo_387532 Filter

theorem step_fst (a b : ℝ) : (step (a, b)).1 = a + b + a / b := rfl

theorem step_snd (a b : ℝ) : (step (a, b)).2 = b + b ^ 2 / a := by
  simp only [step]
  ring

/-- `p` lies in the box `[aL, aH] × [bL, bH]`. -/
def InBox (p : ℝ × ℝ) (aL aH bL bH : ℝ) : Prop :=
  aL ≤ p.1 ∧ p.1 ≤ aH ∧ bL ≤ p.2 ∧ p.2 ≤ bH

/-- Interval arithmetic for one step: both coordinates are monotone in each argument. -/
theorem box_step {p : ℝ × ℝ} {aL aH bL bH aL' aH' bL' bH' : ℝ} (h : InBox p aL aH bL bH)
    (haL : 0 < aL) (hbL : 0 < bL)
    (h1 : aL' ≤ aL + bL + aL / bH) (h2 : aH + bH + aH / bL ≤ aH')
    (h3 : bL' ≤ bL + bL ^ 2 / aH) (h4 : bH + bH ^ 2 / aL ≤ bH') :
    InBox (step p) aL' aH' bL' bH' := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha1, ha2, hb1, hb2⟩ := h
  simp only at ha1 ha2 hb1 hb2
  have ha : 0 < a := lt_of_lt_of_le haL ha1
  have hb : 0 < b := lt_of_lt_of_le hbL hb1
  have haH : 0 < aH := lt_of_lt_of_le ha ha2
  have hbH : 0 < bH := lt_of_lt_of_le hb hb2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [step_fst]
    have : aL / bH ≤ a / b := by
      rw [div_le_div_iff₀ hbH hb]
      nlinarith
    linarith
  · rw [step_fst]
    have : a / b ≤ aH / bL := by
      rw [div_le_div_iff₀ hb hbL]
      nlinarith
    linarith
  · rw [step_snd]
    have : bL ^ 2 / aH ≤ b ^ 2 / a := by
      rw [div_le_div_iff₀ haH ha]
      have : bL ^ 2 ≤ b ^ 2 := by nlinarith
      nlinarith
    linarith
  · rw [step_snd]
    have : b ^ 2 / a ≤ bH ^ 2 / aL := by
      rw [div_le_div_iff₀ ha haL]
      have : b ^ 2 ≤ bH ^ 2 := by nlinarith
      nlinarith
    linarith

theorem box0 : InBox (orbit (101 / 100) 1 0) (101 / 100) (101 / 100) 1 1 := by
  simp [InBox, orbit]

theorem box1 : InBox (orbit (101 / 100) 1 1) (151 / 50) (151 / 50) (199 / 100) 2 :=
  box_step box0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem box2 : InBox (orbit (101 / 100) 1 2) (163 / 25) (327 / 50) (33 / 10) (333 / 100) :=
  box_step box1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem box3 : InBox (orbit (101 / 100) 1 3) (1177 / 100) (593 / 50) (124 / 25) (126 / 25) :=
  box_step box2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem box4 : InBox (orbit (101 / 100) 1 4) (953 / 50) (193 / 10) (703 / 100) (36 / 5) :=
  box_step box3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem box5 : InBox (orbit (101 / 100) 1 5) (2873 / 100) (117 / 4) (959 / 100) (248 / 25) :=
  box_step box4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem box6 : InBox (orbit (101 / 100) 1 6) (4121 / 100) (4223 / 100) (1273 / 100) (267 / 20) :=
  box_step box5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem box7 : InBox (orbit (101 / 100) 1 7) (2851 / 50) (589 / 10) (414 / 25) (442 / 25) :=
  box_step box6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Once `a ≤ 8 b - 64`, this persists and `b` grows by at least the factor `9/8`. -/
theorem inv_step {p : ℝ × ℝ} (ha : 0 < p.1) (hb : 0 < p.2) (h : p.1 ≤ 8 * p.2 - 64) :
    0 < (step p).1 ∧ 0 < (step p).2 ∧ (step p).1 ≤ 8 * (step p).2 - 64 ∧
      9 / 8 * p.2 ≤ (step p).2 := by
  obtain ⟨a, b⟩ := p
  simp only at ha hb h
  rw [step_fst, step_snd]
  have h8 : a ≤ 8 * b := by linarith
  have hab : 0 < a * b := mul_pos ha hb
  have hnum : a ^ 2 + a * b ^ 2 - 8 * b ^ 3 ≤ 0 := by
    have e1 : a ^ 2 ≤ 64 * b ^ 2 := by nlinarith
    have e2 : 64 * b ^ 2 ≤ b ^ 2 * (8 * b - a) := by nlinarith [sq_nonneg b]
    nlinarith
  have hid : a / b + b - 8 * (b ^ 2 / a) = (a ^ 2 + a * b ^ 2 - 8 * b ^ 3) / (a * b) := by
    field_simp
  have hneg : (a ^ 2 + a * b ^ 2 - 8 * b ^ 3) / (a * b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hab.le
  have hb8 : b / 8 ≤ b ^ 2 / a := by
    rw [div_le_div_iff₀ (by norm_num) ha]
    nlinarith
  refine ⟨by positivity, by positivity, by linarith, by linarith⟩

theorem tail (n : ℕ) : 0 < (orbit (101 / 100) 1 (7 + n)).1 ∧ 0 < (orbit (101 / 100) 1 (7 + n)).2 ∧
    (orbit (101 / 100) 1 (7 + n)).1 ≤ 8 * (orbit (101 / 100) 1 (7 + n)).2 - 64 ∧
    414 / 25 * (9 / 8 : ℝ) ^ n ≤ (orbit (101 / 100) 1 (7 + n)).2 := by
  induction n with
  | zero =>
    obtain ⟨h1, h2, h3, h4⟩ := box7
    refine ⟨by linarith, by linarith, by linarith, by simpa using h3⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hs := inv_step h1 h2 h3
    show 0 < (step (orbit (101 / 100) 1 (7 + n))).1 ∧ 0 < (step (orbit (101 / 100) 1 (7 + n))).2 ∧
      (step (orbit (101 / 100) 1 (7 + n))).1 ≤ 8 * (step (orbit (101 / 100) 1 (7 + n))).2 - 64 ∧
      414 / 25 * (9 / 8 : ℝ) ^ (n + 1) ≤ (step (orbit (101 / 100) 1 (7 + n))).2
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    calc 414 / 25 * (9 / 8 : ℝ) ^ (n + 1) = 9 / 8 * (414 / 25 * (9 / 8 : ℝ) ^ n) := by ring
      _ ≤ 9 / 8 * (orbit (101 / 100) 1 (7 + n)).2 := by linarith
      _ ≤ (step (orbit (101 / 100) 1 (7 + n))).2 := hs.2.2.2

theorem b_tendsto : Tendsto (fun n => (orbit (101 / 100) 1 n).2) atTop atTop := by
  rw [← Filter.tendsto_add_atTop_iff_nat 7]
  have hpow : Tendsto (fun n : ℕ => 414 / 25 * (9 / 8 : ℝ) ^ n) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_atTop_mono (fun n => ?_) hpow
  have := (tail n).2.2.2
  rwa [add_comm 7 n] at this

theorem disproof : ¬ (∀ a₀ : ℝ, 1 < a₀ →
    ∃ L : ℝ, Tendsto (fun n => (orbit a₀ 1 n).2) atTop (nhds L)) := by
  intro h
  obtain ⟨L, hL⟩ := h (101 / 100) (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop b_tendsto L hL

end OMA.P_mo_387532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387532.main) := OMA.P_mo_387532.disproof
