import OMAStatements.S_mo_430580
import Mathlib

open scoped BigOperators
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_430580.main := by
  intro p hp k hk
  classical
  let f : ℕ → ℚ_[p] := fun q =>
    if q.Prime ∧ q ≠ p then (1 - (q : ℚ_[p]) ^ k)⁻¹ else 1
  let P : ℕ → ℚ_[p] := fun N => ∏ q ∈ Finset.range N, f q
  change ¬ ∃ L, Tendsto P atTop (nhds L)
  have hlocal (q : ℕ) (hq : q.Prime) (hne : q ≠ p) :
      1 ≤ ‖f q‖ ∧ 1 ≤ ‖f q - 1‖ := by
    have hqnorm : ‖(q : ℚ_[p])‖ = 1 := by
      apply Padic.norm_natCast_eq_one_iff.mpr
      apply hp.out.coprime_iff_not_dvd.mpr
      intro hd
      exact hne ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.out.ne_one).symm
    have hpow : ‖(q : ℚ_[p]) ^ k‖ = 1 := by simp [norm_pow, hqnorm]
    have hlt : 1 < q ^ k := one_lt_pow₀ hq.one_lt (Nat.ne_of_gt hk)
    have hzero : (1 - (q : ℚ_[p]) ^ k) ≠ 0 := by
      intro he
      have hh : (q : ℚ_[p]) ^ k = 1 := (sub_eq_zero.mp he).symm
      have hh' : q ^ k = 1 := by exact_mod_cast hh
      omega
    have hle : ‖(1 : ℚ_[p]) - (q : ℚ_[p]) ^ k‖ ≤ 1 := by
      simpa [dist_eq_norm, hpow] using
        (IsUltrametricDist.dist_triangle_max (1 : ℚ_[p]) 0 ((q : ℚ_[p]) ^ k))
    have hf : f q = (1 - (q : ℚ_[p]) ^ k)⁻¹ := if_pos ⟨hq, hne⟩
    have hd : f q - 1 = (q : ℚ_[p]) ^ k / (1 - (q : ℚ_[p]) ^ k) := by
      rw [hf]
      field_simp
      <;> ring
    constructor
    · rw [hf, norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hzero)).mpr hle
    · rw [hd, norm_div, hpow, one_div]
      exact (one_le_inv₀ (norm_pos_iff.mpr hzero)).mpr hle
  have hstep (N : ℕ) : P (N + 1) = P N * f N := Finset.prod_range_succ _ _
  have hb (N : ℕ) : 1 ≤ ‖P N‖ := by
    induction N with
    | zero => simp [P]
    | succ N ih =>
      rw [hstep, norm_mul]
      have hh : 1 ≤ ‖f N‖ := by
        by_cases h : N.Prime ∧ N ≠ p
        · exact (hlocal N h.1 h.2).1
        · simp [f, h]
      simpa using mul_le_mul ih hh (by norm_num) (norm_nonneg _)
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (1/2) (by norm_num)
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes (max N (p + 1))
  have hqN' : N ≤ q := (le_max_left _ _).trans hqN
  have hqp : q ≠ p := by have := (le_max_right N (p+1)).trans hqN; omega
  have hlo : 1 ≤ ‖P (q + 1) - P q‖ := by
    rw [hstep, ← mul_sub_one, norm_mul]
    simpa using mul_le_mul (hb q) (hlocal q hq hqp).2 (by norm_num) (norm_nonneg _)
  have hu := dist_triangle (P (q + 1)) L (P q)
  rw [dist_comm L (P q)] at hu
  rw [dist_eq_norm] at hu
  linarith [hN q hqN', hN (q + 1) (by omega)]
