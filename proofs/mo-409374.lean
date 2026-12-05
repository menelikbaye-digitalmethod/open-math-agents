import OMAStatements.S_mo_409374
import Mathlib

namespace OMA.P_mo_409374

open OMA.S_mo_409374

/-- The indicator of the point `w`. -/
def delta (w : ℤ) : ℤ → ℝ := fun z => if z = w then 1 else 0

lemma adv_apply (a b c : ℝ) (f : ℤ → ℝ) (z : ℤ) :
    advance a b c f z = a * f (z + 1) + b * f (z - 1) + c * f z := rfl

lemma pow_succ_apply (a b c : ℝ) (k : ℕ) (f : ℤ → ℝ) :
    (advance a b c ^ (k + 1)) f = (advance a b c ^ k) (advance a b c f) := by
  rw [pow_succ, Module.End.mul_apply]

lemma pow_succ_apply' (a b c : ℝ) (k : ℕ) (f : ℤ → ℝ) :
    (advance a b c ^ (k + 1)) f = advance a b c ((advance a b c ^ k) f) := by
  rw [pow_succ', Module.End.mul_apply]

lemma adv_delta (a b c : ℝ) (w : ℤ) :
    advance a b c (delta w) = a • delta (w - 1) + b • delta (w + 1) + c • delta w := by
  funext z
  simp only [adv_apply, delta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : z = w - 1
  · subst h1
    have h2 : ¬ (w - 1 - 1 = w) := by omega
    have h3 : ¬ (w - 1 = w + 1) := by omega
    have h4 : ¬ (w - 1 = w) := by omega
    simp [h2, h3, h4]
  · by_cases h5 : z = w + 1
    · subst h5
      have h2 : ¬ (w + 1 + 1 = w) := by omega
      have h3 : ¬ (w + 1 = w - 1) := by omega
      have h4 : ¬ (w + 1 = w) := by omega
      simp [h2, h3, h4]
    · by_cases h6 : z = w
      · subst h6
        have h2 : ¬ (z + 1 = z) := by omega
        have h3 : ¬ (z - 1 = z) := by omega
        have h4 : ¬ (z = z - 1) := by omega
        have h7 : ¬ (z = z + 1) := by omega
        simp [h2, h3, h4, h7]
      · have h2 : ¬ (z + 1 = w) := by omega
        have h3 : ¬ (z - 1 = w) := by omega
        simp [h1, h5, h6, h2, h3]

/-- `P k w` is the weight of the score difference `w` after `k` rounds. -/
noncomputable def P (a b c : ℝ) (k : ℕ) (w : ℤ) : ℝ := (advance a b c ^ k) (delta w) 0

lemma P_succ (a b c : ℝ) (k : ℕ) (w : ℤ) :
    P a b c (k + 1) w = a * P a b c k (w - 1) + b * P a b c k (w + 1) + c * P a b c k w := by
  unfold P
  rw [pow_succ_apply, adv_delta]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma P_symm (a b c : ℝ) (k : ℕ) :
    ∀ w : ℕ, b ^ w * P a b c k w = a ^ w * P a b c k (-(w : ℤ)) := by
  induction k with
  | zero =>
    intro w
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp
    · have h1 : ¬ ((0 : ℤ) = (w : ℤ)) := by omega
      have h2 : ¬ ((0 : ℤ) = -(w : ℤ)) := by omega
      simp [P, delta, h1, h2]
  | succ k ih =>
    intro w
    rcases w with _ | m
    · simp
    · rw [P_succ, P_succ]
      have e1 : ((m + 1 : ℕ) : ℤ) - 1 = ((m : ℕ) : ℤ) := by push_cast; ring
      have e2 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
      have e3 : -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) := by push_cast; ring
      have e4 : -((m + 1 : ℕ) : ℤ) + 1 = -((m : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2, e3, e4]
      have i0 := ih m
      have i1 := ih (m + 1)
      have i2 := ih (m + 2)
      calc b ^ (m + 1) * (a * P a b c k (m : ℤ) + b * P a b c k ((m + 2 : ℕ) : ℤ) +
            c * P a b c k ((m + 1 : ℕ) : ℤ))
          = a * b * (b ^ m * P a b c k (m : ℤ)) + b ^ (m + 2) * P a b c k ((m + 2 : ℕ) : ℤ) +
            c * (b ^ (m + 1) * P a b c k ((m + 1 : ℕ) : ℤ)) := by ring
        _ = a * b * (a ^ m * P a b c k (-(m : ℤ))) +
            a ^ (m + 2) * P a b c k (-((m + 2 : ℕ) : ℤ)) +
            c * (a ^ (m + 1) * P a b c k (-((m + 1 : ℕ) : ℤ))) := by rw [i0, i1, i2]
        _ = a ^ (m + 1) * (a * P a b c k (-((m + 2 : ℕ) : ℤ)) + b * P a b c k (-(m : ℤ)) +
            c * P a b c k (-((m + 1 : ℕ) : ℤ))) := by ring

lemma nonneg_pow (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (k : ℕ) :
    ∀ f : ℤ → ℝ, (∀ z, 0 ≤ f z) → ∀ z, 0 ≤ (advance a b c ^ k) f z := by
  induction k with
  | zero => intro f hf z; simpa using hf z
  | succ k ih =>
    intro f hf z
    rw [pow_succ_apply', adv_apply]
    have h1 := ih f hf (z + 1)
    have h2 := ih f hf (z - 1)
    have h3 := ih f hf z
    positivity

lemma score_pos {z : ℤ} (h : 0 < z) : score z = 1 := by simp [score, h]
lemma score_neg {z : ℤ} (h : z < 0) : score z = -1 := by
  have h' : ¬ (0 < z) := by omega
  simp [score, h, h']
lemma score_zero : score 0 = 0 := by simp [score]
lemma delta_self (w : ℤ) : delta w w = 1 := by simp [delta]
lemma delta_ne {z w : ℤ} (h : z ≠ w) : delta w z = 0 := by simp [delta, h]

lemma score_step (a b c : ℝ) (habc : a + b + c = 1) :
    advance a b c score = score + ((a - b) • delta 0 + a • delta (-1) - b • delta 1) := by
  funext z
  simp only [adv_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy z 0 with h | h | h
  · rcases lt_or_eq_of_le (show z ≤ -1 by omega) with h' | h'
    · rw [score_neg (by omega), score_neg (by omega), score_neg h, delta_ne (by omega),
        delta_ne (by omega), delta_ne (by omega)]
      linarith
    · subst h'
      norm_num [score, delta]
      linarith
  · subst h
    norm_num [score, delta]
    ring
  · rcases lt_or_eq_of_le (show 1 ≤ z by omega) with h' | h'
    · rw [score_pos (by omega), score_pos (by omega), score_pos h, delta_ne (by omega),
        delta_ne (by omega), delta_ne (by omega)]
      linarith
    · subst h'
      norm_num [score, delta]
      linarith

lemma increment (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b ≤ a)
    (habc : a + b + c = 1) (k : ℕ) :
    (advance a b c ^ k) score 0 ≤ (advance a b c ^ (k + 1)) score 0 := by
  rw [pow_succ_apply, score_step a b c habc]
  simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  have hs := P_symm a b c k 1
  simp only [pow_one, Nat.cast_one] at hs
  have h0 : 0 ≤ P a b c k 0 :=
    nonneg_pow a b c ha hb hc k (delta 0) (fun z => by unfold delta; split_ifs <;> norm_num) 0
  unfold P at hs h0
  have hab' : 0 ≤ a - b := by linarith
  nlinarith [mul_nonneg hab' h0]

lemma main_aux (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b ≤ a)
    (habc : a + b + c = 1) (k : ℕ) :
    a - b ≤ (advance a b c ^ (k + 1)) score 0 := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, adv_apply]
    norm_num [score]
  | succ k ih =>
    exact le_trans ih (increment a b c ha hb hc hab habc (k + 1))

end OMA.P_mo_409374

theorem OMA.solution : type_of% @OMA.S_mo_409374.main := by
  intro p q k hq hqp hp hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := OMA.P_mo_409374.main_aux (p * (1 - q)) ((1 - p) * q) (p * q + (1 - p) * (1 - q))
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by ring) j
  have e : p * (1 - q) - (1 - p) * q = p - q := by ring
  rw [e] at h
  unfold OMA.S_mo_409374.advantage
  exact h
