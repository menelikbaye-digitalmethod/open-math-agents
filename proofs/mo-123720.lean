import OMAStatements.S_mo_123720
import Mathlib

namespace OMA.P123720
open Filter Topology

lemma fact_pow_dvd (k : ℕ) : ∀ m : ℕ, k.factorial ^ m ∣ (k * m).factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma norm_p_lt (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']
  exact Padic.norm_p_lt_one

lemma scalar (p : ℕ) [Fact p.Prime] (x : ℂ_[p])
    (h : HasSum (fun k : ℕ => (k.factorial : ℂ_[p])⁻¹ * x ^ k) (p : ℂ_[p])) : False := by
  set a : ℕ → ℂ_[p] := fun k : ℕ => (k.factorial : ℂ_[p])⁻¹ * x ^ k with ha
  have ht : Tendsto a atTop (𝓝 0) := h.summable.tendsto_atTop_zero
  have hev : ∀ᶠ j in atTop, ‖a j‖ < 1 := ht.norm.eventually_lt_const (by simp)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have key : ∀ k m : ℕ, ‖a k‖ ^ m ≤ ‖a (k * m)‖ := by
    intro k m
    obtain ⟨D, hD⟩ := fact_pow_dvd k m
    have hk0 : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hD0 : (D : ℂ_[p]) ≠ 0 := by
      apply Nat.cast_ne_zero.2
      rintro rfl
      rw [mul_zero] at hD
      exact Nat.factorial_ne_zero _ hD
    have hc : (((k * m).factorial : ℕ) : ℂ_[p]) = (k.factorial : ℂ_[p]) ^ m * (D : ℂ_[p]) := by
      rw [hD]; push_cast; ring
    have e : a k ^ m = a (k * m) * (D : ℂ_[p]) := by
      simp only [ha]
      have hkm : (k.factorial : ℂ_[p]) ^ m ≠ 0 := pow_ne_zero _ hk0
      rw [hc, mul_pow, ← pow_mul, inv_pow, mul_inv]
      field_simp
    rw [← norm_pow, e, norm_mul]
    have hD1 : ‖(D : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] D
    calc ‖a (k * m)‖ * ‖(D : ℂ_[p])‖ ≤ ‖a (k * m)‖ * 1 :=
          mul_le_mul_of_nonneg_left hD1 (norm_nonneg _)
      _ = ‖a (k * m)‖ := mul_one _
  have hk : ∀ k : ℕ, 1 ≤ k → ‖a k‖ < 1 := by
    intro k hk1
    by_contra hc
    rw [not_lt] at hc
    have h1 := hN (k * (N + 1)) (by nlinarith)
    have h2 := key k (N + 1)
    have h3 : 1 ≤ ‖a k‖ ^ (N + 1) := one_le_pow₀ hc
    linarith
  have hpart : ∀ n : ℕ, ‖(∑ i ∈ Finset.range (n + 1), a i) - 1‖ < 1 := by
    intro n
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have e : (∑ i ∈ Finset.range (n + 1), a i) + a (n + 1) - 1 =
          ((∑ i ∈ Finset.range (n + 1), a i) - 1) + a (n + 1) := by ring
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt ih (hk (n + 1) (by omega)))
  have hlim : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), a i) atTop (𝓝 (p : ℂ_[p])) :=
    h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hmem : (p : ℂ_[p]) ∈ Metric.ball (1 : ℂ_[p]) 1 := by
    refine (IsUltrametricDist.isClosed_ball (1 : ℂ_[p]) 1).mem_of_tendsto hlim ?_
    refine Filter.Eventually.of_forall fun n => ?_
    rw [Metric.mem_ball, dist_eq_norm]
    exact hpart n
  rw [Metric.mem_ball, dist_eq_norm] at hmem
  have hp := norm_p_lt p
  have h1 : ‖(1 : ℂ_[p])‖ < 1 := by
    have e : (1 : ℂ_[p]) = (p : ℂ_[p]) + -((p : ℂ_[p]) - 1) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt hp (by rw [norm_neg]; exact hmem))
  rw [norm_one] at h1
  exact lt_irrefl _ h1

lemma pow_entry {R : Type*} [CommRing R] (X : Matrix (Fin 1) (Fin 1) R) (k : ℕ) :
    (X ^ k) 0 0 = (X 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

end OMA.P123720

open OMA.P123720 in
theorem OMA.solution : type_of% @OMA.S_mo_123720.main := by
  intro p hp h
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  obtain ⟨X, hX⟩ := h 1 one_pos
    (Units.map (Matrix.scalar (Fin 1)).toMonoidHom (Units.mk0 (p : ℂ_[p]) hp0))
  have h2 := hX.map (Matrix.entryAddMonoidHom ℂ_[p] (0 : Fin 1) (0 : Fin 1))
    (continuous_id.matrix_elem 0 0)
  apply scalar p (X 0 0)
  convert h2 using 1
  · ext k
    simp [pow_entry]
  · change _ = (Matrix.scalar (Fin 1) (p : ℂ_[p])) 0 0
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
