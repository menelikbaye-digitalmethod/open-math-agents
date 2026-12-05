import OMAStatements.S_mo_446017
import Mathlib
namespace OMA.Aux_mo_446017
open Filter
open scoped Topology

noncomputable def seq (K t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -t
  | (n + 2) => (K * seq K t n - 2 * seq K t (n + 1)) / (((n : ℝ) + 3) * ((n : ℝ) + 2))

lemma seq_zero (K t : ℝ) : seq K t 0 = 1 := by rw [seq]
lemma seq_one (K t : ℝ) : seq K t 1 = -t := by rw [seq]
lemma seq_ss (K t : ℝ) (n : ℕ) :
    seq K t (n + 2) = (K * seq K t n - 2 * seq K t (n + 1)) / (((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  rw [seq]

lemma seq_rec (K t : ℝ) (n : ℕ) :
    ((n : ℝ) + 3) * (n + 2) * seq K t (n + 2) + 2 * seq K t (n + 1) = K * seq K t n := by
  have h : ((n : ℝ) + 3) * ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [seq_ss]
  field_simp
  ring

noncomputable def bb (K t : ℝ) (n : ℕ) : ℝ := (-1 : ℝ) ^ n * seq K t n

lemma bb_ss (K t : ℝ) (n : ℕ) :
    bb K t (n + 2) = (K * bb K t n + 2 * bb K t (n + 1)) / (((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  have h : ((n : ℝ) + 3) * ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [bb, seq_ss, pow_succ]
  field_simp
  ring

lemma bb_pos_pair (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) :
    0 < bb K t n ∧ 0 < bb K t (n + 1) := by
  induction n with
  | zero => simp [bb, seq_zero, seq_one, ht]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [bb_ss]
    have := ih.1
    have := ih.2
    positivity

lemma bb_pos (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) : 0 < bb K t n :=
  (bb_pos_pair K t hK ht n).1

lemma abs_seq (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) : |seq K t n| = bb K t n := by
  have h := bb_pos K t hK ht n
  have : |bb K t n| = |seq K t n| := by
    simp [bb, abs_mul]
  rw [← this, abs_of_pos h]

lemma cc_pair (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) :
    bb K t n * ((n + 1).factorial : ℝ) ≤ (K + 2 * t + 2) ^ n ∧
    bb K t (n + 1) * ((n + 2).factorial : ℝ) ≤ (K + 2 * t + 2) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [bb, seq_zero, seq_one, Nat.factorial]
    nlinarith
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    set M := K + 2 * t + 2 with hM
    have hx := bb_pos K t hK ht n
    have hy := bb_pos K t hK ht (n + 1)
    have hf : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have e1 : ((n + 3).factorial : ℝ) = ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [show n + 3 = (n + 2) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have e2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ]
      push_cast; ring
    rw [e2] at h2
    show bb K t (n + 2) * ((n + 3).factorial : ℝ) ≤ M ^ (n + 2)
    have e3 : bb K t (n + 2) * ((n + 3).factorial : ℝ)
        = K * (bb K t n * ((n + 1).factorial : ℝ)) + 2 * (bb K t (n + 1) * ((n + 1).factorial : ℝ)) := by
      rw [bb_ss, e1]
      have h : ((n : ℝ) + 3) * ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hyf : 0 ≤ bb K t (n + 1) * ((n + 1).factorial : ℝ) := by positivity
    have h3 : 2 * (bb K t (n + 1) * ((n + 1).factorial : ℝ)) ≤ M ^ (n + 1) := by
      have : 0 ≤ (n : ℝ) * (bb K t (n + 1) * ((n + 1).factorial : ℝ)) := mul_nonneg hn hyf
      nlinarith
    have h4 : K * (bb K t n * ((n + 1).factorial : ℝ)) ≤ K * M ^ n := mul_le_mul_of_nonneg_left h1 hK
    have hM2 : K + M ≤ M ^ 2 := by
      have : 0 ≤ t := ht.le
      nlinarith
    have h5 : M ^ n * (K + M) ≤ M ^ n * M ^ 2 :=
      mul_le_mul_of_nonneg_left hM2 (pow_nonneg (by positivity) _)
    rw [e3]
    calc _ ≤ K * M ^ n + M ^ (n + 1) := by linarith
      _ = M ^ n * (K + M) := by ring
      _ ≤ M ^ n * M ^ 2 := h5
      _ = M ^ (n + 2) := by ring

lemma seq_bound (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) :
    |seq K t n| ≤ (K + 2 * t + 2) ^ n / ((n + 1).factorial : ℝ) := by
  rw [abs_seq K t hK ht, le_div_iff₀ (by exact_mod_cast Nat.factorial_pos _)]
  exact (cc_pair K t hK ht n).1

lemma seq_limit (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) :
    Tendsto (fun n : ℕ => |seq K t n| ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
  set M := K + 2 * t + 2 with hM
  have hM0 : 0 < M := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  set δ := ε / 2 with hδdef
  have ht' := (FloorSemiring.tendsto_pow_div_factorial_atTop (M / δ)).eventually (gt_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht'
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : n ≠ 0 := by have := le_of_max_le_right hn; omega
  have hnN : N ≤ n := le_of_max_le_left hn
  have h1 := hN n hnN
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hδn : 0 < δ ^ n := pow_pos hδ n
  have key : M ^ n / (n.factorial : ℝ) < δ ^ n := by
    have : M ^ n / (n.factorial : ℝ) = ((M / δ) ^ n / (n.factorial : ℝ)) * δ ^ n := by
      rw [div_pow]; field_simp
    rw [this]
    exact mul_lt_of_lt_one_left hδn h1
  have hb : |seq K t n| ≤ δ ^ n := by
    refine (seq_bound K t hK ht n).trans ?_
    refine le_trans ?_ key.le
    apply div_le_div_of_nonneg_left (by positivity) hfpos
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have h2 : |seq K t n| ^ ((n : ℝ)⁻¹) ≤ (δ ^ n) ^ ((n : ℝ)⁻¹) :=
    Real.rpow_le_rpow (abs_nonneg _) hb (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Real.pow_rpow_inv_natCast hδ.le hn1] at h2
  have h3 : 0 ≤ |seq K t n| ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h3]
  linarith

lemma seq_ratio (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) :
    |seq K t 2| / |seq K t 1| = (K + 2 * t) / (6 * t) := by
  have h2 : seq K t 2 = (K + 2 * t) / 6 := by
    rw [seq_ss]; simp [seq_zero, seq_one]; norm_num
  have hpos : 0 < (K + 2 * t) / 6 := by positivity
  rw [h2, seq_one, abs_of_pos hpos, abs_neg, abs_of_pos ht]
  field_simp

end OMA.Aux_mo_446017

theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  refine ⟨OMA.Aux_mo_446017.seq K t, OMA.Aux_mo_446017.seq_zero K t, OMA.Aux_mo_446017.seq_one K t,
    OMA.Aux_mo_446017.seq_rec K t, ?_, OMA.Aux_mo_446017.seq_bound K t hK ht,
    OMA.Aux_mo_446017.seq_limit K t hK ht, OMA.Aux_mo_446017.seq_ratio K t hK ht⟩
  intro n
  exact OMA.Aux_mo_446017.bb_pos K t hK ht n
