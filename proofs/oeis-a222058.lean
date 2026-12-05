import OMAStatements.S_oeis_a222058
import Mathlib.Tactic

/-! Expand k^n in falling factorials via Stirling numbers of the second kind, and sum each falling-factorial series against (H_k - log 2)/2^(k+1) by a telescoping recurrence that matches the recurrence of stirlingFirst (j+1) 2. -/

open OMA.S_oeis_a222058 Finset

noncomputable def b (j k : ℕ) : ℝ := k.descFactorial j/2^(k+1)
noncomputable def c (j k : ℕ) : ℝ := b j k*(harmonic k-Real.log 2)

lemma A (j k : ℕ) : b (j+1) k = (k-j)*b j k := by
  rw [b,b,← descPochhammer_eval_eq_descFactorial ℝ,descPochhammer_succ_eval,descPochhammer_eval_eq_descFactorial]
  ring

lemma B (j k : ℕ) : b (j+1) (k+1) = (k+1)*b j k/2 := by
  rw [b,b,Nat.succ_descFactorial_succ,pow_succ]
  push_cast
  ring

lemma Hb (k : ℕ) : 0 ≤ (harmonic k:ℝ) ∧ (harmonic k:ℝ) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast [harmonic_succ]
    have : ((k:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    have := ih.1
    constructor <;> [positivity; linarith]

lemma M (j : ℕ) : Summable fun k : ℕ => (k:ℝ)^j/2^(k+1) :=
  ((summable_pow_mul_geometric_of_norm_lt_one j (show ‖(2⁻¹:ℝ)‖<1 by norm_num)).div_const 2).congr fun k => by rw [inv_pow]; ring

lemma bb (j k : ℕ) : 0 ≤ b j k ∧ b j k ≤ k^j/2^(k+1) := by
  unfold b
  exact ⟨by positivity,by gcongr; exact mod_cast Nat.descFactorial_le_pow k j⟩

lemma sB (j : ℕ) : Summable (b j) :=
  (M j).of_nonneg_of_le (fun k => (bb j k).1) fun k => (bb j k).2

lemma sH (j : ℕ) : Summable fun k => b j k*harmonic k :=
  (M (j+1)).of_nonneg_of_le (fun k => mul_nonneg (bb j k).1 (Hb k).1) fun k =>
    (mul_le_mul (bb j k).2 (Hb k).2 (Hb k).1 ((bb j k).1.trans (bb j k).2)).trans_eq (by ring)

lemma T {f g : ℕ → ℝ} {s} (hf : Summable f) (hg : HasSum g s)
    (e : ∀ k, f (k+1) = (f k+g k)/2) : HasSum f (2*f 0+s) := by
  have z := hf.tsum_eq_zero_add
  rw [(((hf.hasSum.add hg).div_const 2).congr_fun e).tsum_eq] at z
  exact hf.hasSum_iff.2 (by linarith)

lemma ms (j : ℕ) : HasSum (b j) j.factorial := by
  induction j with
  | zero => simpa [b] using T (sB 0) hasSum_zero fun k => by simp [b]; ring
  | succ j ih =>
    simpa [b,Nat.factorial_succ] using T (sB (j+1)) (ih.mul_left ((j:ℝ)+1)) fun k => by
      linear_combination B j k-A j k/2

lemma cc (j : ℕ) : HasSum (c j) (Nat.stirlingFirst (j+1) 2) := by
  have s (j) : Summable (c j) :=
    ((sH j).sub ((sB j).mul_right (Real.log 2))).congr fun k => by rw [c]; ring
  induction j with
  | zero =>
    convert T (s 0) (Real.hasSum_pow_div_log_of_abs_lt_one (x:=2⁻¹) (by norm_num)) fun k => ?_ using 1
    · rw [show (1:ℝ)-2⁻¹=2⁻¹ by norm_num,Real.log_inv]
      simp [c,b,Nat.stirlingFirst]
    · simp only [c,b,Nat.descFactorial_zero,harmonic_succ,inv_pow]
      push_cast
      field_simp
      ring
  | succ j ih =>
    convert T (s (j+1)) ((ih.mul_left ((j:ℝ)+1)).add (ms j)) fun k => ?_ using 1
    · rw [Nat.stirlingFirst_succ_succ (j+1) 1,Nat.stirlingFirst_one_right]
      simp [c,b]
    · rw [c,c,c,B,A]
      push_cast [harmonic_succ]
      field_simp
      ring

lemma E (k n : ℕ) : ∑ j ∈ range (n+1), Nat.stirlingSecond n j*b j k = k^n/2^(k+1) := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    rw [sum_range_succ',Nat.stirlingSecond_succ_zero,Nat.cast_zero,zero_mul,add_zero,pow_succ,
      mul_div_right_comm,← ih,sum_mul,← sub_eq_zero,← sum_sub_distrib]
    exact (sum_congr rfl fun j _ => by
      push_cast [Nat.stirlingSecond_succ_succ]
      linear_combination (Nat.stirlingSecond n j:ℝ)*A j k).trans
      ((sum_range_sub (fun j => (j:ℝ)*Nat.stirlingSecond n j*b j k) (n+1)).trans
        (by simp [Nat.stirlingSecond_eq_zero_of_lt]))

theorem OMA.solution : type_of% @OMA.S_oeis_a222058.main := by
  intro n
  unfold geometricHarmonic
  push_cast
  refine (hasSum_sum fun j (_ : j ∈ range (n+1)) =>
    (cc j).mul_left (Nat.stirlingSecond n j:ℝ)).congr_fun fun k => ?_
  simp_rw [c,← mul_assoc]
  rw [← sum_mul,E]
  ring
