import OMAReductions.R_OeisA7918_conjecture2_R1

-- Reduction OeisA7918.conjecture2.R1.H1.R1 of step OeisA7918.conjecture2.R1.H1
-- Credit: @Alewawa

/-!
# Prime gap thresholds above the cutoff

Small thresholds are excluded by a logarithm estimate. Intermediate thresholds
 give a finite check, and large thresholds are tested at their first occurrence.
-/

namespace OMA.R_OeisA7918_conjecture2_R1_H1_R1

/-- A prime at the start of an interval with no prime at distance less than `d`. -/
private def gapAtLeast (p d : ℕ) : Prop :=
  p.Prime ∧ ∀ q : ℕ, p < q → q < p + d → ¬ q.Prime

/-- A finite check for the intermediate gap thresholds. -/
def H1 : Prop :=
  ∀ d : ℕ, 1834 < d → d ≤ 2000 →
    ∀ p : ℕ, 4 * 10 ^ 18 ≤ p → p < 10 ^ 20 →
      Real.log p ^ 2 ≤ (d : ℝ) → ¬ gapAtLeast p d

/-- For a large gap threshold, bound its size at the first occurrence after the cutoff. -/
def H2 : Prop :=
  ∀ d : ℕ, 2000 < d →
    ∀ p : ℕ, 4 * 10 ^ 18 ≤ p → gapAtLeast p d →
      (∀ r : ℕ, 4 * 10 ^ 18 ≤ r → r < p → ¬ gapAtLeast r d) →
      (d : ℝ) < Real.log p ^ 2

private theorem logSq_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log a ^ 2 ≤ Real.log b ^ 2 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact pow_le_pow_left₀ (Real.log_nonneg ha')
    (Real.log_le_log (by linarith) hab') 2

private theorem logSq_cutoff {p : ℕ} (hp : 4 * 10 ^ 18 ≤ p) :
    (1834 : ℝ) < Real.log p ^ 2 := by
  have h := logSq_mono (a := 4 * 10 ^ 18) (by norm_num) hp
  have hcast : ((4 * 10 ^ 18 : ℕ) : ℝ) = (4 * 10 ^ 18 : ℝ) := by norm_cast
  rw [hcast, Real.log_mul (by norm_num) (by positivity), Real.log_four_eq,
    Real.log_pow, Real.log_ten_eq] at h
  have hlog : (42.83 : ℝ) < 2 * Real.log 2 + (18 : ℝ) * (Real.log 2 + Real.log 5) := by
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hsq := pow_lt_pow_left₀ hlog (by norm_num) (by decide : 2 ≠ 0)
  exact lt_of_lt_of_le (by norm_num : (1834 : ℝ) < 42.83 ^ 2) (hsq.le.trans h)

private theorem logSq_upper_range {p : ℕ} (hp : 10 ^ 20 ≤ p) :
    (2000 : ℝ) < Real.log p ^ 2 := by
  have h := logSq_mono (a := 10 ^ 20) (by norm_num) hp
  have hcast : ((10 ^ 20 : ℕ) : ℝ) = (10 ^ 20 : ℝ) := by norm_cast
  rw [hcast, Real.log_pow, Real.log_ten_eq] at h
  have hlog : (45 : ℝ) < (20 : ℝ) * (Real.log 2 + Real.log 5) := by
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hsq := pow_lt_pow_left₀ hlog (by norm_num) (by decide : 2 ≠ 0)
  exact lt_of_lt_of_le (by norm_num : (2000 : ℝ) < 45 ^ 2) (hsq.le.trans h)

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R1.H1 := by
  classical
  intro h1 h2 p hp hcut
  let d := ⌈Real.log p ^ 2⌉₊
  have hceil : Real.log p ^ 2 ≤ (d : ℝ) := Nat.le_ceil _
  by_contra hnone
  have hgap : gapAtLeast p d := by
    refine ⟨hp, fun q hpq hqd hq => hnone ⟨q, hq, hpq, ?_⟩⟩
    have hdiff : q - p < d := by omega
    have hlt : ((q - p : ℕ) : ℝ) < Real.log p ^ 2 := Nat.lt_ceil.mp hdiff
    rw [Nat.cast_sub hpq.le] at hlt
    linarith
  by_cases hd : d ≤ 2000
  · have hlo : 1834 < d := by
      exact_mod_cast (logSq_cutoff hcut).trans_le hceil
    have hpmax : p < 10 ^ 20 := by
      by_contra! hbig
      have hd' : (d : ℝ) ≤ 2000 := by exact_mod_cast hd
      exact ((logSq_upper_range hbig).trans_le (hceil.trans hd')).false
    exact h1 d hlo hd p hcut hpmax hceil hgap
  · have hex : ∃ r : ℕ, 4 * 10 ^ 18 ≤ r ∧ gapAtLeast r d :=
      ⟨p, hcut, hgap⟩
    have hr := Nat.find_spec hex
    have hrmin : ∀ r : ℕ, 4 * 10 ^ 18 ≤ r → r < Nat.find hex → ¬ gapAtLeast r d := by
      intro r hrc hlt hrgap
      exact (Nat.find_min' hex ⟨hrc, hrgap⟩).not_gt hlt
    have hfirst := h2 d (lt_of_not_ge hd) (Nat.find hex) hr.1 hr.2 hrmin
    have hmono := logSq_mono (a := Nat.find hex) (by omega)
      (Nat.find_min' hex ⟨hcut, hgap⟩)
    exact (hfirst.trans_le hmono).not_ge hceil

end OMA.R_OeisA7918_conjecture2_R1_H1_R1
