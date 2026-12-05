import OMAStatements.S_mo_267273
import Mathlib

namespace OMA.P267273

open OMA.S_mo_267273

noncomputable section

abbrev V := Fin 3 → ℝ

/-- The coordinate sum as a continuous functional. -/
def sm : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ) + (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
    + (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ)

def kv : V := fun _ => 4

/-- `T x = 4 (x 0 + x 1 + x 2) (1,1,1)`. -/
def T : V →L[ℝ] V := ContinuousLinearMap.smulRight sm kv

/-- The form `(x 0 y 0 + x 1 y 1 + x 2 y 2) / 2`. -/
def phi : V →L[ℝ] V →L[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)
        (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)
      + ContinuousLinearMap.smulRight (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
        (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
      + ContinuousLinearMap.smulRight (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ)
        (ContinuousLinearMap.proj 2 : V →L[ℝ] ℝ))

def a : ℕ → V
  | 0 => ![-(3 / 32), -(3 / 32), -(3 / 32)]
  | 1 => ![9 / 32, 9 / 32, -(9 / 32)]
  | 2 => ![9 / 32, -(9 / 32), 9 / 32]
  | 3 => ![9 / 32, -(9 / 32), -(9 / 32)]
  | _ => 0

def b : ℕ → V
  | 0 => ![1, 1, 1]
  | 1 => ![1, 1, -1]
  | 2 => ![1, -1, 1]
  | 3 => ![1, -1, -1]
  | _ => 0

lemma a_zero (n : ℕ) (h : n ∉ Finset.range 4) : a n = 0 := by
  have h4 : 4 ≤ n := by simpa using h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h4
  rfl

lemma sm_apply (x : V) : sm x = x 0 + x 1 + x 2 := by
  simp [sm]

lemma phi_apply (x y : V) : phi x y = (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) / 2 := by
  simp [phi]
  ring

lemma norm_T (x : V) : ‖T x‖ = 4 * |x 0 + x 1 + x 2| := by
  have : T x = (sm x) • kv := rfl
  rw [this, norm_smul, sm_apply]
  have : ‖kv‖ = 4 := by
    unfold kv
    rw [pi_norm_const]
    norm_num
  rw [this, Real.norm_eq_abs]
  ring

lemma abs3 (p q r m : ℝ) (hp : |p| ≤ m) (hq : |q| ≤ m) (hr : |r| ≤ m) :
    (|p| + |q| + |r|) / 2 ≤ m + |p + q + r| / 2 := by
  have ⟨hp1, hp2⟩ := abs_le.mp hp
  have ⟨hq1, hq2⟩ := abs_le.mp hq
  have ⟨hr1, hr2⟩ := abs_le.mp hr
  rcases abs_cases p with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases q with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases r with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases abs_cases (p + q + r) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rw [h1, h2, h3, h4] <;> linarith

/-- The key bound on the form. -/
lemma phi_bound (x y : V) : |phi x y| ≤ ‖x‖ * ‖y‖ + (1 / 8) * (‖T x‖ * ‖y‖) := by
  rw [phi_apply, norm_T]
  have hx : ∀ i, |x i| ≤ ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hy : ∀ i, |y i| ≤ ‖y‖ := fun i => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
  have h3 := abs3 (x 0) (x 1) (x 2) ‖x‖ (hx 0) (hx 1) (hx 2)
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hm : ∀ i, |x i * y i| ≤ |x i| * ‖y‖ := fun i => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)
  have h1 : |(x 0 * y 0 + x 1 * y 1 + x 2 * y 2) / 2|
      ≤ (|x 0| + |x 1| + |x 2|) / 2 * ‖y‖ := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_add_three (x 0 * y 0) (x 1 * y 1) (x 2 * y 2)
    have := hm 0
    have := hm 1
    have := hm 2
    linarith
  have h2 : (|x 0| + |x 1| + |x 2|) / 2 * ‖y‖ ≤ (‖x‖ + |x 0 + x 1 + x 2| / 2) * ‖y‖ :=
    mul_le_mul_of_nonneg_right h3 hy0
  linarith

lemma norm_le3 (v : V) (r : ℝ) (h0 : |v 0| ≤ r) (h1 : |v 1| ≤ r) (h2 : |v 2| ≤ r) :
    ‖v‖ ≤ r := by
  have hr : 0 ≤ r := le_trans (abs_nonneg _) h0
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  fin_cases i <;> simpa [Real.norm_eq_abs]

lemma cost_ab : IsRep a b ∧ cost a b < 1 := by
  have hz : ∀ n ∉ Finset.range 4, ‖a n‖ * ‖b n‖ = 0 := fun n hn => by
    rw [a_zero n hn]; simp
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  unfold cost
  rw [tsum_eq_sum hz]
  have ha0 : ‖a 0‖ ≤ 3 / 32 := by
    apply norm_le3 <;> simp [a] <;> norm_num [abs_of_pos]
  have ha1 : ‖a 1‖ ≤ 9 / 32 := by
    apply norm_le3 <;> simp [a] <;> norm_num [abs_of_pos]
  have ha2 : ‖a 2‖ ≤ 9 / 32 := by
    apply norm_le3 <;> simp [a] <;> norm_num [abs_of_pos]
  have ha3 : ‖a 3‖ ≤ 9 / 32 := by
    apply norm_le3 <;> simp [a] <;> norm_num [abs_of_pos]
  have hb0 : ‖b 0‖ ≤ 1 := by apply norm_le3 <;> simp [b]
  have hb1 : ‖b 1‖ ≤ 1 := by apply norm_le3 <;> simp [b]
  have hb2 : ‖b 2‖ ≤ 1 := by apply norm_le3 <;> simp [b]
  have hb3 : ‖b 3‖ ≤ 1 := by apply norm_le3 <;> simp [b]
  have m0 := mul_le_mul ha0 hb0 (norm_nonneg _) (by norm_num)
  have m1 := mul_le_mul ha1 hb1 (norm_nonneg _) (by norm_num)
  have m2 := mul_le_mul ha2 hb2 (norm_nonneg _) (by norm_num)
  have m3 := mul_le_mul ha3 hb3 (norm_nonneg _) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith

lemma phi_ab : ∑' n, phi (a n) (b n) = 9 / 8 := by
  have hz : ∀ n ∉ Finset.range 4, phi (a n) (b n) = 0 := fun n hn => by
    rw [a_zero n hn]; simp
  rw [tsum_eq_sum hz]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, phi_apply]
  simp [a, b]
  norm_num

lemma Tab (φ : V →L[ℝ] V →L[ℝ] ℝ) : ∑' n, φ (T (a n)) (b n) = 0 := by
  have hz : ∀ n ∉ Finset.range 4, φ (T (a n)) (b n) = 0 := fun n hn => by
    rw [a_zero n hn]; simp
  rw [tsum_eq_sum hz]
  have key : ∀ n, φ (T (a n)) (b n) = φ kv (sm (a n) • b n) := fun n => by
    have : T (a n) = (sm (a n)) • kv := rfl
    rw [this]
    simp
  simp only [key]
  rw [← map_sum]
  have : ∑ n ∈ Finset.range 4, sm (a n) • b n = 0 := by
    ext i
    fin_cases i <;>
      simp [Finset.sum_range_succ, sm_apply, a, b] <;> norm_num
  rw [this, map_zero]

end

end OMA.P267273

open OMA.P267273 OMA.S_mo_267273 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267273.main) := by
  intro h
  have hc : IsRep (fun _ : ℕ => (0 : V)) (fun _ : ℕ => (0 : V)) := by
    unfold IsRep
    simpa using (summable_zero : Summable fun _ : ℕ => (0 : ℝ))
  have hc1 : cost (fun _ : ℕ => (0 : V)) (fun _ : ℕ => (0 : V)) < 1 := by
    unfold cost
    simp
  have hsame : SameTensor (fun n => T (a n)) (fun n => (ContinuousLinearMap.id ℝ V) (b n))
      (fun _ : ℕ => (0 : V)) (fun _ : ℕ => (0 : V)) := by
    intro φ
    simpa using Tab φ
  obtain ⟨x, y, hxy, hA, hst, hTxy, hB⟩ :=
    h V V T (ContinuousLinearMap.id ℝ V) a b (fun _ => 0) (fun _ => 0)
      cost_ab.1 cost_ab.2 hc hc1 hsame
  have hphi := hst phi
  rw [phi_ab] at hphi
  unfold IsRep at hxy hTxy
  unfold cost at hA hB
  simp only [ContinuousLinearMap.id_apply] at hTxy hB
  have hsum : Summable fun n => ‖x n‖ * ‖y n‖ + (1 / 8) * (‖T (x n)‖ * ‖y n‖) :=
    hxy.add (hTxy.mul_left _)
  have hle : ∀ n, phi (x n) (y n) ≤ ‖x n‖ * ‖y n‖ + (1 / 8) * (‖T (x n)‖ * ‖y n‖) :=
    fun n => le_trans (le_abs_self _) (phi_bound (x n) (y n))
  have hphis : Summable fun n => phi (x n) (y n) :=
    Summable.of_norm_bounded hsum (fun n => by
      rw [Real.norm_eq_abs]; exact phi_bound (x n) (y n))
  have h1 := hphis.tsum_le_tsum hle hsum
  rw [hxy.tsum_add (hTxy.mul_left _), tsum_mul_left] at h1
  linarith
