import OMAStatements.S_oeis_a386915

-- Problem: A386915, numbers k with k^3 - 1 a product of three primes, and two prime-pair families (under Schinzel).
-- Credit: @ReSparkOS
-- Each polynomial is primitive and irreducible over Z (linear, or quadratic with negative discriminant), and the
-- product of their values at two integer points has no common prime factor (13 and 62 for part 1; 558 and
-- 52195 for part 2), so no prime divides every product. Schinzel's hypothesis gives the two infinite sets.
-- Part 3 follows from part 2 with k = 14j + 4: k^3 - 1 = 7 (14j + 3)(28j^2 + 18j + 3) and
-- (k + 1)^3 - 1 = 2 (7j + 2)(196j^2 + 154j + 31), each a product of three primes.

namespace OMA.A386915Proof

open Polynomial

theorem quad_irred (a b c : ℤ) (ha : a ≠ 0) (hprim : (C a * X ^ 2 + C b * X + C c : ℤ[X]).IsPrimitive)
    (hdisc : ¬ IsSquare (b ^ 2 - 4 * a * c)) : Irreducible (C a * X ^ 2 + C b * X + C c : ℤ[X]) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (C a * X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom ℚ) =
      C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ) := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmap]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic (by exact_mod_cast ha)]
    simp
  · intro x hx
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
    apply hdisc
    have hs : IsSquare (((b ^ 2 - 4 * a * c : ℤ)) : ℚ) :=
      ⟨2 * a * x + b, by push_cast; linear_combination (-(4 : ℚ) * a) * hx⟩
    exact Rat.isSquare_intCast_iff.mp hs

theorem lin_irred (a b : ℤ) (ha : a ≠ 0) (hprim : (C a * X + C b : ℤ[X]).IsPrimitive) :
    Irreducible (C a * X + C b : ℤ[X]) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (C a * X + C b : ℤ[X]).map (Int.castRingHom ℚ) = C (a : ℚ) * X + C (b : ℚ) := by
    simp [Polynomial.map_add, Polynomial.map_mul]
  rw [hmap]
  apply irreducible_of_degree_eq_one
  exact degree_linear (by exact_mod_cast ha)

theorem not_sq_neg (d : ℤ) (hd : d < 0) : ¬ IsSquare d := by
  rintro ⟨s, hs⟩
  nlinarith [mul_self_nonneg s]

theorem prim_of (f : ℤ[X]) (i j : ℕ) (a b u v : ℤ) (hi : f.coeff i = a) (hj : f.coeff j = b)
    (huv : u * a + v * b = 1) : f.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 := hr i
  have h2 := hr j
  rw [hi] at h1
  rw [hj] at h2
  exact isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v))

theorem three_primes (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    (a * b * c).primeFactorsList.length = 3 := by
  have h1 := Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero
  have h2 := Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero
  rw [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] at h2
  rw [Nat.primeFactorsList_prime hc] at h1
  rw [(h1.trans (h2.append_right [c])).length_eq]
  rfl

theorem natAbs_eq (z : ℤ) (n : ℕ) (h : z = n) : z.natAbs = n := by
  rw [h, Int.natAbs_natCast]

end OMA.A386915Proof

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a386915.main := by
  intro hH
  -- part 1
  have hq1 : Irreducible (C (4 : ℤ) * X ^ 2 + C 6 * X + C 3) :=
    OMA.A386915Proof.quad_irred 4 6 3 (by norm_num)
      (OMA.A386915Proof.prim_of _ 2 0 4 3 1 (-1) (by simp [coeff_X, coeff_C, coeff_X_pow])
        (by simp [coeff_X, coeff_C, coeff_X_pow]) (by norm_num))
      (OMA.A386915Proof.not_sq_neg _ (by norm_num))
  have inf1 := hH 2 ![X, C (4 : ℤ) * X ^ 2 + C 6 * X + C 3]
    (Fin.forall_fin_two.mpr
      ⟨by
        show Irreducible (X : ℤ[X]) ∧ 0 < (X : ℤ[X]).leadingCoeff
        exact ⟨irreducible_X, by simp⟩,
       by
        show Irreducible (C (4 : ℤ) * X ^ 2 + C 6 * X + C 3) ∧ 0 < (C (4 : ℤ) * X ^ 2 + C 6 * X + C 3).leadingCoeff
        exact ⟨hq1, by rw [leadingCoeff_quadratic (by norm_num)]; norm_num⟩⟩)
    (fun l hl => by
      by_cases h13 : (l : ℤ) ∣ 13
      · refine ⟨2, ?_⟩
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          eval_add, eval_mul, eval_C, eval_pow, eval_X]
        norm_num
        intro h62
        have a1 : l ∣ 13 := by exact_mod_cast h13
        have a2 : l ∣ 62 := by exact_mod_cast h62
        have hg := Nat.dvd_gcd a1 a2
        norm_num at hg
        exact hl.ne_one hg
      · refine ⟨1, ?_⟩
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          eval_add, eval_mul, eval_C, eval_pow, eval_X]
        norm_num
        exact h13)
  -- part 2
  have hl1 : Irreducible (C (14 : ℤ) * X + C 3) :=
    OMA.A386915Proof.lin_irred 14 3 (by norm_num)
      (OMA.A386915Proof.prim_of _ 1 0 14 3 (-1) 5 (by simp [coeff_X, coeff_C]) (by simp [coeff_X, coeff_C]) (by norm_num))
  have hl2 : Irreducible (C (7 : ℤ) * X + C 2) :=
    OMA.A386915Proof.lin_irred 7 2 (by norm_num)
      (OMA.A386915Proof.prim_of _ 1 0 7 2 1 (-3) (by simp [coeff_X, coeff_C]) (by simp [coeff_X, coeff_C]) (by norm_num))
  have hq2 : Irreducible (C (28 : ℤ) * X ^ 2 + C 18 * X + C 3) :=
    OMA.A386915Proof.quad_irred 28 18 3 (by norm_num)
      (OMA.A386915Proof.prim_of _ 2 0 28 3 1 (-9) (by simp [coeff_X, coeff_C, coeff_X_pow])
        (by simp [coeff_X, coeff_C, coeff_X_pow]) (by norm_num))
      (OMA.A386915Proof.not_sq_neg _ (by norm_num))
  have hq3 : Irreducible (C (196 : ℤ) * X ^ 2 + C 154 * X + C 31) :=
    OMA.A386915Proof.quad_irred 196 154 31 (by norm_num)
      (OMA.A386915Proof.prim_of _ 2 0 196 31 (-3) 19 (by simp [coeff_X, coeff_C, coeff_X_pow])
        (by simp [coeff_X, coeff_C, coeff_X_pow]) (by norm_num))
      (OMA.A386915Proof.not_sq_neg _ (by norm_num))
  have inf2 := hH 4 ![C (14 : ℤ) * X + C 3, C (28 : ℤ) * X ^ 2 + C 18 * X + C 3, C (7 : ℤ) * X + C 2,
      C (196 : ℤ) * X ^ 2 + C 154 * X + C 31]
    (by
      intro i
      fin_cases i
      · exact ⟨hl1, by show 0 < (C (14 : ℤ) * X + C 3).leadingCoeff; rw [leadingCoeff_linear (by norm_num)]; norm_num⟩
      · exact ⟨hq2, by show 0 < (C (28 : ℤ) * X ^ 2 + C 18 * X + C 3).leadingCoeff; rw [leadingCoeff_quadratic (by norm_num)]; norm_num⟩
      · exact ⟨hl2, by show 0 < (C (7 : ℤ) * X + C 2).leadingCoeff; rw [leadingCoeff_linear (by norm_num)]; norm_num⟩
      · exact ⟨hq3, by show 0 < (C (196 : ℤ) * X ^ 2 + C 154 * X + C 31).leadingCoeff; rw [leadingCoeff_quadratic (by norm_num)]; norm_num⟩)
    (fun l hl => by
      by_cases h558 : (l : ℤ) ∣ 558
      · refine ⟨-1, ?_⟩
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
          eval_add, eval_mul, eval_C, eval_pow, eval_X]
        norm_num
        intro hb
        have a1 : l ∣ 558 := by exact_mod_cast h558
        have a2 : l ∣ 52195 := by exact_mod_cast hb
        have hg := Nat.dvd_gcd a1 a2
        norm_num at hg
        exact hl.ne_one hg
      · refine ⟨0, ?_⟩
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
          eval_add, eval_mul, eval_C, eval_pow, eval_X]
        norm_num
        exact h558)
  -- membership facts for part 2
  have mem2 : ∀ j ∈ {m : ℕ | ∀ i, 0 < (![C (14 : ℤ) * X + C 3, C (28 : ℤ) * X ^ 2 + C 18 * X + C 3, C (7 : ℤ) * X + C 2,
      C (196 : ℤ) * X ^ 2 + C 154 * X + C 31] i).eval (m : ℤ) ∧ ((![C (14 : ℤ) * X + C 3, C (28 : ℤ) * X ^ 2 + C 18 * X + C 3,
      C (7 : ℤ) * X + C 2, C (196 : ℤ) * X ^ 2 + C 154 * X + C 31] i).eval (m : ℤ)).natAbs.Prime},
      (14 * j + 3).Prime ∧ (28 * j ^ 2 + 18 * j + 3).Prime ∧ (7 * j + 2).Prime ∧ (196 * j ^ 2 + 154 * j + 31).Prime := by
    intro j hj
    have h0 := (hj 0).2
    have h1 := (hj 1).2
    have h2 := (hj 2).2
    have h3 := (hj 3).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0 h1 h2 h3
    rw [OMA.A386915Proof.natAbs_eq _ (14 * j + 3) (by push_cast; ring)] at h0
    rw [OMA.A386915Proof.natAbs_eq _ (28 * j ^ 2 + 18 * j + 3) (by push_cast; ring)] at h1
    rw [OMA.A386915Proof.natAbs_eq _ (7 * j + 2) (by push_cast; ring)] at h2
    rw [OMA.A386915Proof.natAbs_eq _ (196 * j ^ 2 + 154 * j + 31) (by push_cast; ring)] at h3
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨?_, inf2.mono (fun j hj => mem2 j hj), ?_⟩
  · refine inf1.mono (fun p hp => ?_)
    have h0 := (hp 0).2
    have h1 := (hp 1).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, eval_add, eval_mul, eval_C,
      eval_pow, eval_X] at h0 h1
    rw [Int.natAbs_natCast] at h0
    rw [OMA.A386915Proof.natAbs_eq _ (4 * p ^ 2 + 6 * p + 3) (by push_cast; ring)] at h1
    exact ⟨h0, h1⟩
  · have himg := inf2.image (f := fun j : ℕ => 14 * j + 4) (fun a _ b _ hab => by simp only at hab; omega)
    refine himg.mono ?_
    rintro k ⟨j, hj, rfl⟩
    obtain ⟨p1, p2, p3, p4⟩ := mem2 j hj
    have e1 : (14 * j + 4) ^ 3 - 1 = 7 * (14 * j + 3) * (28 * j ^ 2 + 18 * j + 3) := by
      have : (14 * j + 4) ^ 3 = 7 * (14 * j + 3) * (28 * j ^ 2 + 18 * j + 3) + 1 := by ring
      omega
    have e2 : (14 * j + 4 + 1) ^ 3 - 1 = 2 * (7 * j + 2) * (196 * j ^ 2 + 154 * j + 31) := by
      have : (14 * j + 4 + 1) ^ 3 = 2 * (7 * j + 2) * (196 * j ^ 2 + 154 * j + 31) + 1 := by ring
      omega
    refine ⟨?_, ?_⟩
    · show ((14 * j + 4) ^ 3 - 1).primeFactorsList.length = 3
      rw [e1]
      exact OMA.A386915Proof.three_primes 7 _ _ (by norm_num) p1 p2
    · show ((14 * j + 4 + 1) ^ 3 - 1).primeFactorsList.length = 3
      rw [e2]
      exact OMA.A386915Proof.three_primes 2 _ _ Nat.prime_two p3 p4
