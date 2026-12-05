import OMAStatements.S_mo_377294

namespace OMA.P_mo_377294

open LaurentPolynomial OMA.S_mo_377294

lemma coeff_T_mul (k n : ℤ) (g : L) : (T k * g).coeff n = g.coeff (n - k) := by
  simp only [T]
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  simp only [one_mul]
  congr 1
  ring

lemma coeff_mul_T (k n : ℤ) (g : L) : (g * T k).coeff n = g.coeff (n - k) := by
  simp only [T]
  rw [AddMonoidAlgebra.coeff_mul_single_apply]
  simp only [mul_one]
  congr 1

lemma T_mul_T (m n : ℤ) : (T m : L) * T n = T (m + n) := (T_add m n).symm

lemma jac_eq : jac = !![0, -T (-4); T (-2), -T (-3)] := by
  have h1 : (T (-2) : L) ^ 2 = T (-4) := by rw [T_pow]; norm_num
  have h2 : (T 1 : L) * T (-2) ^ 2 = T (-3) := by rw [h1, T_mul_T]; norm_num
  show !![0, -(T (-2) : L) ^ 2; T (-2), -T 1 * T (-2) ^ 2] = _
  rw [neg_mul, h2, h1]

lemma eq_zero_of_coeff (g : L) (h : ∀ m, g.coeff m = 0) : g = 0 := by
  ext m
  simpa using h m

lemma col_arg (a : ℤ) (ha : 4 ≤ a) (p0 p1 q0 q1 : L) (hp0 : p0 ∈ PolU) (hp1 : p1 ∈ PolU)
    (hq0 : q0 ∈ PolUinv) (hq1 : q1 ∈ PolUinv)
    (h0 : -(T (-4) * p1) = q0 * T (-a)) (h1 : T (-2) * p0 + -(T (-3) * p1) = q1 * T (-a)) :
    p0 = 0 ∧ p1 = 0 := by
  have e0 : ∀ n, -(p1.coeff (n + 4)) = q0.coeff (n + a) := by
    intro n
    have := congrArg (fun x : L => x.coeff n) h0
    simpa [coeff_T_mul, coeff_mul_T, AddMonoidAlgebra.coeff_neg] using this
  have e1 : ∀ n, p0.coeff (n + 2) - p1.coeff (n + 3) = q1.coeff (n + a) := by
    intro n
    have := congrArg (fun x : L => x.coeff n) h1
    simpa [coeff_T_mul, coeff_mul_T, AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_add,
      sub_eq_add_neg] using this
  have hp1' : ∀ m, p1.coeff m = 0 := by
    intro m
    rcases lt_trichotomy m 0 with hm | hm | hm
    · exact hp1 m hm
    · subst hm
      have := e1 (-3)
      rw [hp0 (-3 + 2) (by norm_num), hq1 (-3 + a) (by omega)] at this
      norm_num at this
      exact this
    · have := e0 (m - 4)
      rw [show m - 4 + 4 = m by ring, hq0 (m - 4 + a) (by omega)] at this
      simpa using this
  have hp0' : ∀ m, p0.coeff m = 0 := by
    intro m
    rcases lt_or_ge m 0 with hm | hm
    · exact hp0 m hm
    · have := e1 (m - 2)
      rw [show m - 2 + 2 = m by ring, hp1' (m - 2 + 3), hq1 (m - 2 + a) (by omega)] at this
      simpa using this
  exact ⟨eq_zero_of_coeff _ hp0', eq_zero_of_coeff _ hp1'⟩

lemma row_arg (a : ℤ) (ha : a ≤ 2) (r0 r1 s0 s1 : L) (hr0 : r0 ∈ PolUinv) (hr1 : r1 ∈ PolUinv)
    (hs0 : s0 ∈ PolU) (hs1 : s1 ∈ PolU)
    (h0 : r1 * T (-2) = T (-a) * s0) (h1 : -(r0 * T (-4)) + -(r1 * T (-3)) = T (-a) * s1) :
    r0 = 0 ∧ r1 = 0 := by
  have e0 : ∀ n, r1.coeff (n + 2) = s0.coeff (n + a) := by
    intro n
    have := congrArg (fun x : L => x.coeff n) h0
    simpa [coeff_T_mul, coeff_mul_T] using this
  have e1 : ∀ n, -(r0.coeff (n + 4)) - r1.coeff (n + 3) = s1.coeff (n + a) := by
    intro n
    have := congrArg (fun x : L => x.coeff n) h1
    simpa [coeff_T_mul, coeff_mul_T, AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_add,
      sub_eq_add_neg] using this
  have hr1' : ∀ m, r1.coeff m = 0 := by
    intro m
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have := e0 (m - 2)
      rw [show m - 2 + 2 = m by ring, hs0 (m - 2 + a) (by omega)] at this
      exact this
    · subst hm
      have := e1 (-3)
      rw [hr0 (-3 + 4) (by norm_num), hs1 (-3 + a) (by omega)] at this
      norm_num at this
      exact this
    · exact hr1 m hm
  have hr0' : ∀ m, r0.coeff m = 0 := by
    intro m
    rcases lt_or_ge 0 m with hm | hm
    · exact hr0 m hm
    · have := e1 (m - 4)
      rw [show m - 4 + 4 = m by ring, hr1' (m - 4 + 3), hs1 (m - 4 + a) (by omega)] at this
      simpa using this
  exact ⟨eq_zero_of_coeff _ hr0', eq_zero_of_coeff _ hr1'⟩

lemma T_mem_Pos (k : ℤ) (hk : 0 ≤ k) : (T k : L) ∈ PolU := by
  intro n hn
  rw [T_apply]
  split_ifs with h <;> [omega; rfl]

lemma T_mem_Neg (k : ℤ) (hk : k ≤ 0) : (T k : L) ∈ PolUinv := by
  intro n hn
  rw [T_apply]
  split_ifs with h <;> [omega; rfl]

lemma neg_mem_Pos (g : L) (hg : g ∈ PolU) : -g ∈ PolU := by
  intro n hn
  simp [AddMonoidAlgebra.coeff_neg, hg n hn]

lemma neg_mem_Neg (g : L) (hg : g ∈ PolUinv) : -g ∈ PolUinv := by
  intro n hn
  simp [AddMonoidAlgebra.coeff_neg, hg n hn]

lemma zero_mem_Pos : (0 : L) ∈ PolU := by
  intro n hn
  simp

lemma zero_mem_Neg : (0 : L) ∈ PolUinv := by
  intro n hn
  simp

theorem main_proof : ∀ a : Fin 2 → ℤ, IsSplitType jac a ↔ a = ![3, 3] := by
  intro a
  constructor
  · rintro ⟨B, A, ⟨hB, B', hB', hBB', hB'B⟩, ⟨hA, A', hA', hAA', hA'A⟩, h⟩
    have hcol : jac * A' = B * Matrix.diagonal (fun i => T (-a i)) := by
      rw [h, Matrix.mul_assoc, hAA', Matrix.mul_one]
    have hrow : B' * jac = Matrix.diagonal (fun i => T (-a i)) * A := by
      rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB'B, Matrix.one_mul]
    have key : ∀ i, a i = 3 := by
      intro i
      have hle : a i ≤ 3 := by
        by_contra hc
        have c0 : -(T (-4) * A' 1 i) = B 0 i * T (-a i) := by
          have := congrFun (congrFun hcol 0) i
          rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two, jac_eq] at this
          simpa using this
        have c1 : T (-2) * A' 0 i + -(T (-3) * A' 1 i) = B 1 i * T (-a i) := by
          have := congrFun (congrFun hcol 1) i
          rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two, jac_eq] at this
          simpa using this
        obtain ⟨z0, z1⟩ := col_arg (a i) (by omega) (A' 0 i) (A' 1 i) (B 0 i) (B 1 i)
          (hA' 0 i) (hA' 1 i) (hB 0 i) (hB 1 i) c0 c1
        have := congrFun (congrFun hAA' i) i
        simp [Matrix.mul_apply, Fin.sum_univ_two, z0, z1] at this
      have hge : 3 ≤ a i := by
        by_contra hc
        have c0 : B' i 1 * T (-2) = T (-a i) * A i 0 := by
          have := congrFun (congrFun hrow i) 0
          rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two, jac_eq] at this
          simpa using this
        have c1 : -(B' i 0 * T (-4)) + -(B' i 1 * T (-3)) = T (-a i) * A i 1 := by
          have := congrFun (congrFun hrow i) 1
          rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two, jac_eq] at this
          simpa using this
        obtain ⟨z0, z1⟩ := row_arg (a i) (by omega) (B' i 0) (B' i 1) (A i 0) (A i 1)
          (hB' i 0) (hB' i 1) (hA i 0) (hA i 1) c0 c1
        have := congrFun (congrFun hB'B i) i
        simp [Matrix.mul_apply, Fin.sum_univ_two, z0, z1] at this
      omega
    funext i
    fin_cases i
    · simpa using key 0
    · simpa using key 1
  · rintro rfl
    refine ⟨!![-1, -T (-1); 0, -1], !![1, 0; -T 1, 1], ⟨?_, !![-1, T (-1); 0, -1], ?_, ?_, ?_⟩,
      ⟨?_, !![1, 0; T 1, 1], ?_, ?_, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · exact neg_mem_Neg _ (T_mem_Neg 0 le_rfl)
      · exact neg_mem_Neg _ (T_mem_Neg (-1) (by norm_num))
      · exact zero_mem_Neg
      · exact neg_mem_Neg _ (T_mem_Neg 0 le_rfl)
    · intro i j
      fin_cases i <;> fin_cases j
      · exact neg_mem_Neg _ (T_mem_Neg 0 le_rfl)
      · exact T_mem_Neg (-1) (by norm_num)
      · exact zero_mem_Neg
      · exact neg_mem_Neg _ (T_mem_Neg 0 le_rfl)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro i j
      fin_cases i <;> fin_cases j
      · exact T_mem_Pos 0 le_rfl
      · exact zero_mem_Pos
      · exact neg_mem_Pos _ (T_mem_Pos 1 (by norm_num))
      · exact T_mem_Pos 0 le_rfl
    · intro i j
      fin_cases i <;> fin_cases j
      · exact T_mem_Pos 0 le_rfl
      · exact zero_mem_Pos
      · exact T_mem_Pos 1 (by norm_num)
      · exact T_mem_Pos 0 le_rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have hD : (Matrix.diagonal fun i => T (-(![3, 3] : Fin 2 → ℤ) i) :
          Matrix (Fin 2) (Fin 2) L) = !![T (-3), 0; 0, T (-3)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [hD, jac_eq, Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [-T_mul, T_mul_T]

end OMA.P_mo_377294

theorem OMA.solution : type_of% @OMA.S_mo_377294.main := OMA.P_mo_377294.main_proof
