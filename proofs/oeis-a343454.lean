import OMAStatements.S_oeis_a343454
import Mathlib

open OMA.S_oeis_a343454

open Polynomial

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

theorem sopfr3 (r : ℕ) (hr : r.Prime) : sopfr (3 * r) = 3 + r := by
  unfold sopfr
  have h3 : Nat.Prime 3 := by norm_num
  rw [Nat.factorization_mul (by norm_num) hr.ne_zero, h3.factorization, hr.factorization,
    Finsupp.sum_add_index' (by simp) (by intros; ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  ring

theorem part1 (p : ℕ) (h : Special p) : IsTerm (3 * p) := by
  obtain ⟨hp, h1, h2⟩ := h
  unfold IsTerm
  rw [sopfr3 _ hp]
  refine ⟨?_, ?_⟩
  · rwa [show (3 * p) ^ 2 + 2 * (3 + p) = 9 * p ^ 2 + 2 * p + 6 by ring]
  · rwa [show (3 * p) ^ 2 - 2 * (3 + p) = 9 * p ^ 2 - 2 * p - 6 by
      rw [Nat.sub_sub, show (3 * p) ^ 2 = 9 * p ^ 2 by ring, show 2 * (3 + p) = 2 * p + 6 by ring]]

theorem no_rat_root (x : ℚ) : (9 : ℚ) * x ^ 2 + (-2) * x + (-6) ≠ 0 := by
  intro hx
  have hy : ((9 * x - 1 : ℚ) : ℝ) ^ 2 = ((55 : ℕ) : ℝ) := by
    have : (9 * x - 1) ^ 2 = (55 : ℚ) := by linear_combination 9 * hx
    exact_mod_cast this
  have hirr : Irrational (Real.sqrt ((55 : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.mpr (by
      rintro ⟨r, hr⟩
      have : r ≤ 8 := by nlinarith
      interval_cases r <;> omega)
  apply hirr
  refine ⟨|9 * x - 1|, ?_⟩
  rw [← hy, Real.sqrt_sq_eq_abs]
  push_cast
  rfl

theorem natAbs_eq (z : ℤ) (n : ℕ) (h : z = (n : ℤ)) : z.natAbs = n := by
  rw [h, Int.natAbs_natCast]

theorem OMA.solution : type_of% @OMA.S_oeis_a343454.main := by
  refine ⟨part1, ?_⟩
  intro hH
  have hirr : ∀ i, Irreducible ((![X, C 9 * X ^ 2 + C 2 * X + C 6,
      C 9 * X ^ 2 + C (-2) * X + C (-6)] : Fin 3 → ℤ[X]) i) ∧
      0 < ((![X, C 9 * X ^ 2 + C 2 * X + C 6,
      C 9 * X ^ 2 + C (-2) * X + C (-6)] : Fin 3 → ℤ[X]) i).leadingCoeff := by
    intro i
    fin_cases i
    · refine ⟨irreducible_X, ?_⟩
      show 0 < (X : ℤ[X]).leadingCoeff
      rw [leadingCoeff_X]; norm_num
    · refine ⟨hh_irr_quad 9 2 6 1 (-4) 0 (by norm_num) (by norm_num) ?_, ?_⟩
      · intro x hx; push_cast at hx; nlinarith [sq_nonneg (9 * x + 1)]
      · show 0 < (C 9 * X ^ 2 + C 2 * X + C 6 : ℤ[X]).leadingCoeff
        rw [leadingCoeff_quadratic (by norm_num)]; norm_num
    · refine ⟨hh_irr_quad 9 (-2) (-6) 1 4 0 (by norm_num) (by norm_num) ?_, ?_⟩
      · intro x; push_cast; exact no_rat_root x
      · show 0 < (C 9 * X ^ 2 + C (-2) * X + C (-6) : ℤ[X]).leadingCoeff
        rw [leadingCoeff_quadratic (by norm_num)]; norm_num
  have hadm : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, ((![X, C 9 * X ^ 2 + C 2 * X + C 6,
      C 9 * X ^ 2 + C (-2) * X + C (-6)] : Fin 3 → ℤ[X]) i).eval m := by
    intro p hp
    simp only [Fin.prod_univ_three]
    simp
    by_cases h : (p : ℤ) ∣ 17
    · refine ⟨2, ?_⟩
      have h' : p ∣ 17 := by exact_mod_cast h
      rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h']; norm_num
    · exact ⟨1, by norm_num; exact h⟩
  have hS := hH 3 _ hirr hadm
  refine Set.Infinite.mono ?_ (hS.image (f := fun m => 3 * m) (by intro a _ b _ h; simp at h; omega))
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp at h0 h1 h2
  have hle : 2 * m + 6 ≤ 9 * m ^ 2 := by
    have := h2.1
    have h' : ((2 * m + 6 : ℕ) : ℤ) < ((9 * m ^ 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h'.le
  rw [natAbs_eq _ (9 * m ^ 2 + 2 * m + 6) (by push_cast; ring)] at h1
  rw [natAbs_eq _ (9 * m ^ 2 - 2 * m - 6) (by rw [Nat.sub_sub]; push_cast [hle]; ring)] at h2
  exact ⟨m, ⟨h0.2, h1.2, h2.2⟩, rfl⟩
