import OMAStatements.S_mo_473489
import Mathlib

namespace OMA.P473489

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def E (t : ℝ) : ℕ := 3 * 16 ^ (Nat.log 16 (Nat.log 2 ⌊t⌋₊))

noncomputable def f (t : ℝ) : ℝ := (1/2 : ℝ) ^ (E t)

lemma E_mono {t s : ℝ} (h : t ≤ s) : E t ≤ E s := by
  unfold E
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.log_mono_right
  apply Nat.log_mono_right
  exact Nat.floor_mono h

lemma f_pos (t : ℝ) : 0 < f t := by unfold f; positivity

lemma f_anti {t s : ℝ} (h : t ≤ s) : f s ≤ f t := by
  unfold f
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (E_mono h)

lemma E_at (j : ℕ) : E ((2:ℝ) ^ (4 * 16 ^ j)) = 3 * 16 ^ j := by
  unfold E
  have h1 : ⌊((2:ℝ) ^ (4 * 16 ^ j))⌋₊ = 2 ^ (4 * 16 ^ j) := by
    have : ((2:ℝ) ^ (4 * 16 ^ j)) = ((2 ^ (4 * 16 ^ j) : ℕ) : ℝ) := by push_cast; rfl
    rw [this, Nat.floor_natCast]
  rw [h1, Nat.log_pow (by norm_num)]
  have h2 : Nat.log 16 (4 * 16 ^ j) = j := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
    have hp : 0 < 16 ^ j := by positivity
    constructor
    · omega
    · rw [pow_succ]; omega
  rw [h2]

lemma E_ge (j : ℕ) {s : ℝ} (hs : (2:ℝ) ^ (16 ^ j) ≤ s) : 3 * 16 ^ j ≤ E s := by
  unfold E
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : 2 ^ (16 ^ j) ≤ ⌊s⌋₊ := by
    apply Nat.le_floor
    push_cast; exact hs
  have h2 : 16 ^ j ≤ Nat.log 2 ⌊s⌋₊ := by
    calc 16 ^ j = Nat.log 2 (2 ^ (16^j)) := (Nat.log_pow (by norm_num) _).symm
      _ ≤ _ := Nat.log_mono_right h1
  calc j = Nat.log 16 (16 ^ j) := (Nat.log_pow (by norm_num) _).symm
    _ ≤ _ := Nat.log_mono_right h2

lemma lint_top : (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (f t)) = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨j, hj⟩ := exists_nat_gt (r : ℝ)
  set t : ℝ := (2:ℝ) ^ (4 * 16 ^ j) with ht
  have ht0 : 0 ≤ t := by positivity
  have hft : f t * t = 2 ^ (16 ^ j) := by
    unfold f
    rw [ht, E_at]
    rw [show 4 * 16^j = 3*16^j + 16^j by ring, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  have hge : (r : ℝ) ≤ f t * t := by
    rw [hft]
    have : (j:ℝ) < 2 ^ (16^j) := by
      have h1 : j < 16 ^ j := Nat.lt_pow_self (by norm_num)
      have h2 : 16 ^ j < 2 ^ (16 ^ j) := Nat.lt_two_pow_self
      exact_mod_cast h1.trans h2
    linarith
  calc (r : ℝ≥0∞) ≤ ENNReal.ofReal (f t * t) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hge
    _ = ENNReal.ofReal (f t) * volume (Set.Icc (0:ℝ) t) := by
        rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_mul (f_pos t).le]
    _ = ∫⁻ _ in Set.Icc (0:ℝ) t, ENNReal.ofReal (f t) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ s in Set.Icc (0:ℝ) t, ENNReal.ofReal (f s) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro s hs
        exact ENNReal.ofReal_le_ofReal (f_anti hs.2)
    _ ≤ ∫⁻ s in Set.Ici (0:ℝ), ENNReal.ofReal (f s) := by
        apply lintegral_mono_set
        intro s hs; exact hs.1

end OMA.P473489

open Filter MeasureTheory OMA.P473489 in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_473489.main := by
  intro H
  obtain ⟨h, hpos, hanti, hcont, hle, hint, hrv⟩ :=
    H f (fun t _ => f_pos t) (fun t _ s _ hts => f_anti hts) lint_top
  have h2 := hrv 2 (by norm_num)
  have hev : ∀ᶠ t in atTop, (1/4 : ℝ) < h (2 * t) / h t :=
    h2.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨T, hT⟩ := (hev.and (eventually_ge_atTop (1:ℝ))).exists_forall_of_atTop
  have hT1 : 1 ≤ T := (hT T le_rfl).2
  have key : ∀ k : ℕ, h T / 4 ^ k ≤ h (2 ^ k * T) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos' : 0 < h (2^k * T) := hpos _ (by positivity)
      have hge : T ≤ 2 ^ k * T := by
        have : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have h5 := (hT _ hge).1
      rw [lt_div_iff₀ hpos'] at h5
      have e : (2:ℝ) ^ (k+1) * T = 2 * (2 ^ k * T) := by ring
      rw [e, pow_succ, div_mul_eq_div_div]
      linarith
  have hT0 : 0 < h T := hpos T (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hT0 (by norm_num : (1/2:ℝ) < 1)
  have hk := key (16 ^ n)
  have hs : (2:ℝ) ^ (16 ^ n) ≤ 2 ^ (16 ^ n) * T := by
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) (16^n)]
  have hf := hle (2 ^ (16 ^ n) * T) (by positivity)
  have hE := E_ge n hs
  have hfu : f (2 ^ (16 ^ n) * T) ≤ (1/2) ^ (3 * 16 ^ n) := by
    unfold f; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hE
  have h3 : h T ≤ (1/2:ℝ) ^ (16 ^ n) := by
    have h6 : h T / 4 ^ (16^n) ≤ (1/2:ℝ) ^ (3 * 16 ^ n) := by linarith
    rw [div_le_iff₀ (by positivity)] at h6
    have e : (1/2:ℝ) ^ (3 * 16 ^ n) * 4 ^ (16 ^ n) = (1/2) ^ (16^n) := by
      rw [pow_mul, ← mul_pow]; norm_num
    linarith
  have h4 : (1/2:ℝ) ^ (16 ^ n) ≤ (1/2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_pow_self (by norm_num)).le
  linarith
