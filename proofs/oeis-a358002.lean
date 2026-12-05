import OMAStatements.S_oeis_a358002
import Mathlib

open OMA.S_oeis_a358002
open Polynomial

theorem hh_irr_lin (a b u v : ℤ) (ha : a ≠ 0) (huv : u * b + v * a = 1) :
    Irreducible (C a * X + C b) := by
  apply irreducible_of_degree_eq_one_of_isRelPrime_coeff (degree_linear ha)
  have : IsCoprime ((C a * X + C b).coeff 0) ((C a * X + C b).coeff 1) := by
    simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C,
      mul_zero, zero_add, mul_one]
    simp
    exact ⟨u, v, huv⟩
  exact this.isRelPrime

theorem hh_irr_quad (a b c u v w : ℤ) (ha : a ≠ 0) (huvw : u * a + v * b + w * c = 1)
    (hroot : ∀ x : ℚ, (a : ℚ) * x ^ 2 + b * x + c ≠ 0) :
    Irreducible (C a * X ^ 2 + C b * X + C c) := by
  have hprim : (C a * X ^ 2 + C b * X + C c).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0 h1 h2
    norm_num at h0 h1 h2
    apply isUnit_of_dvd_one
    rw [← huvw]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _))
      (dvd_mul_of_dvd_right h0 _)
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hm : (C a * X ^ 2 + C b * X + C c).map (Int.castRingHom ℚ) =
      C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ) := by
    simp [Polynomial.map_add, Polynomial.map_mul]
  rw [hm]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic (by exact_mod_cast ha)]; decide
  · intro x hx
    apply hroot x
    simpa [IsRoot] using hx

theorem sopfr27 (r : ℕ) (hr : r.Prime) : sopfr (27 * r) = 9 + r := by
  unfold sopfr
  have h3 : Nat.Prime 3 := by norm_num
  rw [Nat.factorization_mul (by norm_num) hr.ne_zero, show (27 : ℕ) = 3 ^ 3 by norm_num,
    h3.factorization_pow, hr.factorization, Finsupp.sum_add_index' (by simp) (by intros; ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  ring

theorem div26 (t : ℕ) : ((26 * t + 11) ^ 2 + 9) / 26 = 26 * t ^ 2 + 22 * t + 5 := by
  rw [show (26 * t + 11) ^ 2 + 9 = 26 * (26 * t ^ 2 + 22 * t + 5) by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem part1 (q : ℕ) (h : Special q) : IsTerm (27 * ((q ^ 2 + 9) / 26)) := by
  obtain ⟨hq, hmod, hr, hs⟩ := h
  obtain ⟨t, rfl⟩ : ∃ t, q = 26 * t + 11 := ⟨q / 26, by omega⟩
  rw [div26] at hr hs ⊢
  right
  rw [sopfr27 _ hr]
  refine ⟨?_, 26 * t + 11, hq, ?_⟩
  · rwa [show 27 * (26 * t ^ 2 + 22 * t + 5) + (9 + (26 * t ^ 2 + 22 * t + 5)) =
      28 * (26 * t ^ 2 + 22 * t + 5) + 9 by ring]
  · apply Nat.sub_eq_of_eq_add
    ring

theorem natAbs_eq (z : ℤ) (n : ℕ) (h : z = (n : ℤ)) : z.natAbs = n := by
  rw [h, Int.natAbs_natCast]

theorem OMA.solution : type_of% @OMA.S_oeis_a358002.main := by
  refine ⟨part1, ?_⟩
  intro hH
  have hirr : ∀ i, Irreducible ((![C 26 * X + C 11, C 26 * X ^ 2 + C 22 * X + C 5,
      C 728 * X ^ 2 + C 616 * X + C 149] : Fin 3 → ℤ[X]) i) ∧
      0 < ((![C 26 * X + C 11, C 26 * X ^ 2 + C 22 * X + C 5,
      C 728 * X ^ 2 + C 616 * X + C 149] : Fin 3 → ℤ[X]) i).leadingCoeff := by
    intro i
    fin_cases i
    · refine ⟨hh_irr_lin 26 11 (-7) 3 (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 26 * X + C 11 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_linear (by norm_num)]; norm_num
    · refine ⟨hh_irr_quad 26 22 5 1 0 (-5) (by norm_num) (by norm_num) ?_, ?_⟩
      · intro x hx; push_cast at hx; nlinarith [sq_nonneg (26 * x + 11)]
      · show 0 < (C 26 * X ^ 2 + C 22 * X + C 5 : ℤ[X]).leadingCoeff
        rw [leadingCoeff_quadratic (by norm_num)]; norm_num
    · refine ⟨hh_irr_quad 728 616 149 35 0 (-171) (by norm_num) (by norm_num) ?_, ?_⟩
      · intro x hx; push_cast at hx; nlinarith [sq_nonneg (728 * x + 308)]
      · show 0 < (C 728 * X ^ 2 + C 616 * X + C 149 : ℤ[X]).leadingCoeff
        rw [leadingCoeff_quadratic (by norm_num)]; norm_num
  have hadm : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, ((![C 26 * X + C 11,
      C 26 * X ^ 2 + C 22 * X + C 5, C 728 * X ^ 2 + C 616 * X + C 149] : Fin 3 → ℤ[X]) i).eval m := by
    intro p hp
    simp only [Fin.prod_univ_three]
    simp
    by_cases h : (p : ℤ) ∣ 11 * 5 * 149
    · refine ⟨1, ?_⟩
      have h' : p ∣ 11 * 5 * 149 := by exact_mod_cast h
      have e : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hd => (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
      rcases hp.dvd_mul.1 h' with h' | h149
      · rcases hp.dvd_mul.1 h' with h11 | h5
        · rw [e 11 (by norm_num) h11]; norm_num
        · rw [e 5 (by norm_num) h5]; norm_num
      · rw [e 149 (by norm_num) h149]; norm_num
    · exact ⟨0, by simpa using h⟩
  have hS := hH 3 _ hirr hadm
  refine Set.Infinite.mono ?_ (hS.image (f := fun m => 26 * m + 11) (by intro a _ b _ h; simp at h; omega))
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  have h0 := (hm 0).2
  have h1 := (hm 1).2
  have h2 := (hm 2).2
  simp at h0 h1 h2
  rw [natAbs_eq _ (26 * m + 11) (by push_cast; ring)] at h0
  rw [natAbs_eq _ (26 * m ^ 2 + 22 * m + 5) (by push_cast; ring)] at h1
  rw [natAbs_eq _ (728 * m ^ 2 + 616 * m + 149) (by push_cast; ring)] at h2
  refine ⟨h0, by omega, ?_, ?_⟩
  · rwa [div26]
  · rw [div26]
    rwa [show 28 * (26 * m ^ 2 + 22 * m + 5) + 9 = 728 * m ^ 2 + 616 * m + 149 by ring]
