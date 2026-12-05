import OMAReductions.R_Erdos562_erdos_562_R1

-- Reduction Erdos562.erdos_562.R1.H2.R1 of step Erdos562.erdos_562.R1.H2
-- Credit: @saphitv

/-! The double-exponential base case and a weak form of classical stepping-up. -/

namespace OMA.R_Erdos562_erdos_562_R1_H2_R1

open Combinatorics Filter Asymptotics Real

/-- A double-exponential lower bound at uniformity three, with a linear change of input. -/
def H1 : Prop := ∃ A : ℕ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∀ n ≥ A*m,
    2 * exp (exp m) ≤ hypergraphRamsey 3 n

/-- A weakened Erdős–Hajnal stepping-up estimate. For fixed r the factor four
absorbs the additive r in the clique size, and 1/2 is smaller than log 2. -/
def H2 : Prop := ∀ r : ℕ, 3 ≤ r → ∀ᶠ n : ℕ in atTop,
    exp ((hypergraphRamsey r (n/4) : ℝ) / 2) ≤ hypergraphRamsey (r+1) n

lemma tower_spacing (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ exp^[j] x ∧ exp^[j] x + 1 ≤ exp^[j] (x+1) := by
  induction j with
  | zero => exact ⟨hx, le_rfl⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨(exp_pos _).le, ?_⟩
    have he : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpos : 1 ≤ exp (exp^[j] x) := Real.one_le_exp ih.1
    calc
      _ ≤ exp (exp^[j] x) * exp 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hpos) (sub_nonneg.mpr he)]
      _ = exp (exp^[j] x + 1) := (Real.exp_add ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr ih.2

lemma tower_bound (base : H1) (step : H2) (r : ℕ) (hr : 3 ≤ r) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∀ n ≥ A*m,
      2 * exp^[r-1] (m : ℝ) ≤ hypergraphRamsey r n := by
  induction r, hr using Nat.le_induction with
  | base => exact base
  | succ r hr ih =>
    obtain ⟨A, hA, hm⟩ := ih
    obtain ⟨L, hL⟩ := eventually_atTop.1 hm
    obtain ⟨K, hK⟩ := eventually_atTop.1 (step r hr)
    refine ⟨8*A, by positivity, eventually_atTop.2 ⟨max (max L K) 1, ?_⟩⟩
    intro m hm n hn
    have hm1 : 1 ≤ m := by omega
    have ham : m ≤ A*m := Nat.le_mul_of_pos_left _ hA
    have hkn : K ≤ n := by nlinarith [show K ≤ m by omega]
    have hdiv : A*(m+1) ≤ n/4 := (Nat.le_div_iff_mul_le (by decide)).2 (by
      have := Nat.mul_le_mul_left A hm1
      nlinarith)
    have hlow := hL (m+1) (by omega) (n/4) hdiv
    have hgap := (tower_spacing (r-1) (Nat.cast_nonneg m)).2
    push_cast at hlow
    have doubled : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (r+1)-1 = (r-1)+1 by omega, Function.iterate_succ_apply']
    calc
      _ ≤ exp 1 * exp (exp^[r-1] (m : ℝ)) := mul_le_mul_of_nonneg_right doubled (exp_pos _).le
      _ = exp (1 + exp^[r-1] (m : ℝ)) := (Real.exp_add ..).symm
      _ ≤ _ := (Real.exp_le_exp.mpr (by linarith : 1 + exp^[r-1] (m : ℝ) ≤
        (hypergraphRamsey r (n/4) : ℝ)/2)).trans (hK n hkn)

lemma peel_logs (j : ℕ) {x y : ℝ} (h : exp^[j] x ≤ y) : x ≤ log^[j] y := by
  induction j generalizing y with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at h
    rw [Function.iterate_succ_apply]
    exact ih ((Real.le_log_iff_exp_le ((exp_pos _).trans_le h)).2 h)

theorem main : H1 → H2 → OMA.R_Erdos562_erdos_562_R1.H2 := by
  intro base step r hr
  obtain ⟨A,hA,hm⟩ := tower_bound base step r hr
  obtain ⟨L,hL⟩ := eventually_atTop.1 hm
  apply Asymptotics.IsBigO.of_bound (2*(A : ℝ))
  filter_upwards [eventually_ge_atTop ((L+1)*A)] with n hn
  let m := n/A
  have hm1 : L+1 ≤ m := (Nat.le_div_iff_mul_le hA).2 hn
  have hmul : A*m ≤ n := Nat.mul_div_le _ _
  have hupper : n < (m+1)*A := (Nat.div_lt_iff_lt_mul hA).1 (Nat.lt_succ_self m)
  have hb := hL m (by omega) n hmul
  have hnneg := (tower_spacing (r-1) (Nat.cast_nonneg m)).1
  have hlog := peel_logs (r-1) (by linarith :
    exp^[r-1] (m : ℝ) ≤ (hypergraphRamsey r n : ℝ))
  have hmpos : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hu : (n : ℝ) < ((m : ℝ)+1)*A := by exact_mod_cast hupper
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  rw [abs_of_nonneg (by linarith : 0 ≤ log^[r-1] (hypergraphRamsey r n : ℝ))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (Nat.cast_nonneg A),
    mul_nonneg (sub_nonneg.mpr hmpos) (Nat.cast_nonneg A)]

end OMA.R_Erdos562_erdos_562_R1_H2_R1
