import OMAStatements.S_oeis_a343448
import Mathlib

open OMA.S_oeis_a343448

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

theorem part1 (p : ℕ) (h : Special p) : IsTerm p := by
  obtain ⟨⟨i, e0, e1, e2, e3⟩, hq⟩ := h
  refine ⟨i, e0, ?_⟩
  rw [e1, e2, e3]
  rwa [show p + (p + 2) * (p + 6 + (p + 8)) = 2 * p ^ 2 + 19 * p + 28 by ring]

theorem no_rat_root (x : ℚ) : (1800 : ℚ) * x ^ 2 + 1890 * x + 479 ≠ 0 := by
  intro hx
  have hy : ((120 * x + 63 : ℚ) : ℝ) ^ 2 = ((137 : ℕ) : ℝ) := by
    have : (120 * x + 63) ^ 2 = (137 : ℚ) := by linear_combination 8 * hx
    exact_mod_cast this
  have hirr : Irrational (Real.sqrt ((137 : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.mpr (by
      rintro ⟨r, hr⟩
      have : r ≤ 12 := by nlinarith
      interval_cases r <;> omega)
  apply hirr
  refine ⟨|120 * x + 63|, ?_⟩
  rw [← hy, Real.sqrt_sq_eq_abs]
  push_cast
  rfl

theorem natAbs_eq (z : ℤ) (n : ℕ) (h : z = (n : ℤ)) : z.natAbs = n := by
  rw [h, Int.natAbs_natCast]

theorem cntP (n : ℕ) (h : n.Prime) : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 := by
  rw [Nat.count_succ, if_pos h]

theorem cntN (n : ℕ) (h : ¬ n.Prime) : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n := by
  rw [Nat.count_succ, if_neg h]; rfl

theorem nth_of (i q : ℕ) (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) : Nat.nth Nat.Prime i = q := by
  subst hc; exact Nat.nth_count hq

theorem special_of (m : ℕ) (h0 : (30 * m + 11).Prime) (h1 : (30 * m + 13).Prime)
    (h2 : (30 * m + 17).Prime) (h3 : (30 * m + 19).Prime)
    (h4 : (1800 * m ^ 2 + 1890 * m + 479).Prime) : Special (30 * m + 11) := by
  have n1 : ¬ (30 * m + 12).Prime := fun h => by
    rcases h.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  have n3 : ¬ (30 * m + 14).Prime := fun h => by
    rcases h.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  have n4 : ¬ (30 * m + 15).Prime := fun h => by
    rcases h.eq_one_or_self_of_dvd 5 (by omega) with h' | h' <;> omega
  have n5 : ¬ (30 * m + 16).Prime := fun h => by
    rcases h.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  have n7 : ¬ (30 * m + 18).Prime := fun h => by
    rcases h.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  have c12 := cntP _ h0
  have c13 := cntN _ n1
  have c14 := cntP _ h1
  have c15 := cntN _ n3
  have c16 := cntN _ n4
  have c17 := cntN _ n5
  have c18 := cntP _ h2
  have c19 := cntN _ n7
  simp only [show 30 * m + 11 + 1 = 30 * m + 12 from rfl, show 30 * m + 12 + 1 = 30 * m + 13 from rfl,
    show 30 * m + 13 + 1 = 30 * m + 14 from rfl, show 30 * m + 14 + 1 = 30 * m + 15 from rfl,
    show 30 * m + 15 + 1 = 30 * m + 16 from rfl, show 30 * m + 16 + 1 = 30 * m + 17 from rfl,
    show 30 * m + 17 + 1 = 30 * m + 18 from rfl, show 30 * m + 18 + 1 = 30 * m + 19 from rfl]
    at c12 c13 c14 c15 c16 c17 c18 c19
  refine ⟨⟨Nat.count Nat.Prime (30 * m + 11), nth_of _ _ h0 rfl, ?_, ?_, ?_⟩, ?_⟩
  · rw [show 30 * m + 11 + 2 = 30 * m + 13 by ring]
    exact nth_of _ _ h1 (by omega)
  · rw [show 30 * m + 11 + 6 = 30 * m + 17 by ring]
    exact nth_of _ _ h2 (by omega)
  · rw [show 30 * m + 11 + 8 = 30 * m + 19 by ring]
    exact nth_of _ _ h3 (by omega)
  · rwa [show 2 * (30 * m + 11) ^ 2 + 19 * (30 * m + 11) + 28 = 1800 * m ^ 2 + 1890 * m + 479 by ring]

theorem OMA.solution : type_of% @OMA.S_oeis_a343448.main := by
  refine ⟨part1, ?_⟩
  intro hH
  have hirr : ∀ i, Irreducible ((![C 30 * X + C 11, C 30 * X + C 13, C 30 * X + C 17,
      C 30 * X + C 19, C 1800 * X ^ 2 + C 1890 * X + C 479] : Fin 5 → ℤ[X]) i) ∧
      0 < ((![C 30 * X + C 11, C 30 * X + C 13, C 30 * X + C 17,
      C 30 * X + C 19, C 1800 * X ^ 2 + C 1890 * X + C 479] : Fin 5 → ℤ[X]) i).leadingCoeff := by
    intro i
    fin_cases i
    · refine ⟨hh_irr_lin 30 11 11 (-4) (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 30 * X + C 11 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_linear (by norm_num)]; norm_num
    · refine ⟨hh_irr_lin 30 13 7 (-3) (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 30 * X + C 13 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_linear (by norm_num)]; norm_num
    · refine ⟨hh_irr_lin 30 17 23 (-13) (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 30 * X + C 17 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_linear (by norm_num)]; norm_num
    · refine ⟨hh_irr_lin 30 19 19 (-12) (by norm_num) (by norm_num), ?_⟩
      show 0 < (C 30 * X + C 19 : ℤ[X]).leadingCoeff
      rw [leadingCoeff_linear (by norm_num)]; norm_num
    · refine ⟨hh_irr_quad 1800 1890 479 128 0 (-481) (by norm_num) (by norm_num) ?_, ?_⟩
      · intro x; push_cast; exact no_rat_root x
      · show 0 < (C 1800 * X ^ 2 + C 1890 * X + C 479 : ℤ[X]).leadingCoeff
        rw [leadingCoeff_quadratic (by norm_num)]; norm_num
  have hadm : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, ((![C 30 * X + C 11, C 30 * X + C 13,
      C 30 * X + C 17, C 30 * X + C 19, C 1800 * X ^ 2 + C 1890 * X + C 479] : Fin 5 → ℤ[X]) i).eval m := by
    intro p hp
    simp only [Fin.prod_univ_five]
    simp
    by_cases h : (p : ℤ) ∣ 11 * 13 * 17 * 19 * 479
    · have h' : p ∣ 11 * 13 * 17 * 19 * 479 := by exact_mod_cast h
      have e : ∀ q : ℕ, q.Prime → p ∣ q → p = q := fun q hq hd => (Nat.prime_dvd_prime_iff_eq hp hq).1 hd
      rcases hp.dvd_mul.1 h' with h' | h479
      · rcases hp.dvd_mul.1 h' with h' | h19
        · rcases hp.dvd_mul.1 h' with h' | h17
          · rcases hp.dvd_mul.1 h' with h11 | h13
            · refine ⟨3, ?_⟩; rw [e 11 (by norm_num) h11]; norm_num
            · refine ⟨1, ?_⟩; rw [e 13 (by norm_num) h13]; norm_num
          · refine ⟨1, ?_⟩; rw [e 17 (by norm_num) h17]; norm_num
        · refine ⟨1, ?_⟩; rw [e 19 (by norm_num) h19]; norm_num
      · refine ⟨1, ?_⟩; rw [e 479 (by norm_num) h479]; norm_num
    · exact ⟨0, by simpa using h⟩
  have hS := hH 5 _ hirr hadm
  refine Set.Infinite.mono ?_ (hS.image (f := fun m => 30 * m + 11) (by intro a _ b _ h; simp at h; omega))
  rintro _ ⟨m, hm, rfl⟩
  dsimp only
  have h0 := (hm 0).2
  have h1 := (hm 1).2
  have h2 := (hm 2).2
  have h3 := (hm 3).2
  have h4 := (hm 4).2
  simp at h0 h1 h2 h3 h4
  rw [natAbs_eq _ (30 * m + 11) (by push_cast; ring)] at h0
  rw [natAbs_eq _ (30 * m + 13) (by push_cast; ring)] at h1
  rw [natAbs_eq _ (30 * m + 17) (by push_cast; ring)] at h2
  rw [natAbs_eq _ (30 * m + 19) (by push_cast; ring)] at h3
  rw [natAbs_eq _ (1800 * m ^ 2 + 1890 * m + 479) (by push_cast; ring)] at h4
  exact special_of m h0 h1 h2 h3 h4
