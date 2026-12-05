import OMAStatements.S_mo_456385

open Filter Asymptotics
open OMA.S_mo_456385

namespace MO456385

private lemma norm2_nonneg (v : Fin 2 → ℤ) : 0 ≤ norm2 v :=
  Real.sqrt_nonneg _

private lemma norm2_ge_one {v : Fin 2 → ℤ} (hv : v ≠ 0) : 1 ≤ norm2 v := by
  have hex : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hsq : (1 : ℝ) ≤ (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 := by
    rcases hex with h0 | h1
    · have ha : (1 : ℤ) ≤ |v 0| := Int.one_le_abs h0
      have ha' : (1 : ℝ) ≤ |(v 0 : ℝ)| := by exact_mod_cast ha
      have h0sq : (1 : ℝ) ≤ (v 0 : ℝ) ^ 2 := by
        rw [← sq_abs]
        nlinarith
      nlinarith [sq_nonneg (v 1 : ℝ)]
    · have ha : (1 : ℤ) ≤ |v 1| := Int.one_le_abs h1
      have ha' : (1 : ℝ) ≤ |(v 1 : ℝ)| := by exact_mod_cast ha
      have h1sq : (1 : ℝ) ≤ (v 1 : ℝ) ^ 2 := by
        rw [← sq_abs]
        nlinarith
      nlinarith [sq_nonneg (v 0 : ℝ)]
  unfold norm2
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt ((v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq

private lemma norm2_smul (m : ℤ) (v : Fin 2 → ℤ) :
    norm2 (m • v) = |(m : ℝ)| * norm2 v := by
  unfold norm2
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  have h1 : ((m : ℝ) * (v 0 : ℝ)) ^ 2 + ((m : ℝ) * (v 1 : ℝ)) ^ 2 =
      (m : ℝ) ^ 2 * ((v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma norm2_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    norm2 (A.mulVec v) ≤
      Real.sqrt ((A 0 0 : ℝ) ^ 2 + (A 0 1 : ℝ) ^ 2 + (A 1 0 : ℝ) ^ 2 + (A 1 1 : ℝ) ^ 2) *
        norm2 v := by
  unfold norm2
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hm0 : ((A.mulVec v 0 : ℤ) : ℝ) = (A 0 0 : ℝ) * (v 0 : ℝ) + (A 0 1 : ℝ) * (v 1 : ℝ) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm1 : ((A.mulVec v 1 : ℤ) : ℝ) = (A 1 0 : ℝ) * (v 0 : ℝ) + (A 1 1 : ℝ) * (v 1 : ℝ) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hm0, hm1]
  nlinarith [sq_nonneg ((A 0 0 : ℝ) * (v 1 : ℝ) - (A 0 1 : ℝ) * (v 0 : ℝ)),
    sq_nonneg ((A 1 0 : ℝ) * (v 1 : ℝ) - (A 1 1 : ℝ) * (v 0 : ℝ))]

private lemma hadamard_2x2 (v w : Fin 2 → ℤ) :
    |((v 0 : ℝ) * (w 1 : ℝ) - (v 1 : ℝ) * (w 0 : ℝ))| ≤ norm2 v * norm2 w := by
  unfold norm2
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg ((v 0 : ℝ) * (w 0 : ℝ) + (v 1 : ℝ) * (w 1 : ℝ))]

private lemma frob_ge_one {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 1 < |A.det|) :
    (1 : ℝ) ≤ Real.sqrt ((A 0 0 : ℝ) ^ 2 + (A 0 1 : ℝ) ^ 2 + (A 1 0 : ℝ) ^ 2 + (A 1 1 : ℝ) ^ 2) := by
  have hne : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hd0 : A.det = 0 := by
      rw [Matrix.det_fin_two, h.1, h.2.1, h.2.2.1, h.2.2.2]
      norm_num
    rw [hd0, abs_zero] at hdet
    omega
  have hsq : (1 : ℝ) ≤ (A 0 0 : ℝ) ^ 2 + (A 0 1 : ℝ) ^ 2 + (A 1 0 : ℝ) ^ 2 + (A 1 1 : ℝ) ^ 2 := by
    have h1 : ∀ z : ℤ, z ≠ 0 → (1 : ℝ) ≤ (z : ℝ) ^ 2 := fun z hz => by
      have ha : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      rw [← sq_abs]
      nlinarith
    rcases hne with h00 | h01 | h10 | h11
    · nlinarith [h1 _ h00, sq_nonneg (A 0 1 : ℝ), sq_nonneg (A 1 0 : ℝ), sq_nonneg (A 1 1 : ℝ)]
    · nlinarith [h1 _ h01, sq_nonneg (A 0 0 : ℝ), sq_nonneg (A 1 0 : ℝ), sq_nonneg (A 1 1 : ℝ)]
    · nlinarith [h1 _ h10, sq_nonneg (A 0 0 : ℝ), sq_nonneg (A 0 1 : ℝ), sq_nonneg (A 1 1 : ℝ)]
    · nlinarith [h1 _ h11, sq_nonneg (A 0 0 : ℝ), sq_nonneg (A 0 1 : ℝ), sq_nonneg (A 1 0 : ℝ)]
  calc (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq

private lemma exists_int_eigenvalue_of_collinear (A : Matrix (Fin 2) (Fin 2) ℤ)
    {y : Fin 2 → ℤ} (hy : y ≠ 0) (hcol : y 0 * A.mulVec y 1 = y 1 * A.mulVec y 0) :
    ∃ m : ℤ, A.mulVec y = m • y := by
  let g : ℤ := (Int.gcd (y 0) (y 1) : ℤ)
  have hg_pos : 0 < Int.gcd (y 0) (y 1) := by
    by_contra h0
    have hgcd0 : Int.gcd (y 0) (y 1) = 0 := Nat.eq_zero_of_not_pos h0
    have hy0 : y 0 = 0 := Int.gcd_eq_zero_iff.mp hgcd0 |>.1
    have hy1 : y 1 = 0 := Int.gcd_eq_zero_iff.mp hgcd0 |>.2
    apply hy
    funext i
    fin_cases i
    · exact hy0
    · exact hy1
  have hg_ne : g ≠ 0 := by dsimp [g]; exact_mod_cast Nat.ne_of_gt hg_pos
  have hd0 : g ∣ y 0 := Int.gcd_dvd_left (y 0) (y 1)
  have hd1 : g ∣ y 1 := Int.gcd_dvd_right (y 0) (y 1)
  rcases hd0 with ⟨a, ha⟩
  rcases hd1 with ⟨b, hb⟩
  have hcop : IsCoprime a b := by
    have hgcd_ab : Int.gcd a b = 1 := by
      have h1 : Int.gcd (g * a) (g * b) = Int.gcd (y 0) (y 1) := by rw [← ha, ← hb]
      have h2 : Int.gcd (g * a) (g * b) = g.natAbs * Int.gcd a b := by
        simpa [g] using Int.gcd_mul_left g a b
      have hgn : g.natAbs = Int.gcd (y 0) (y 1) := by simp [g]
      rw [hgn] at h2
      have hmul : Int.gcd (y 0) (y 1) * Int.gcd a b = Int.gcd (y 0) (y 1) * 1 := by
        rw [← h2, h1, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
    exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd_ab
  let y' : Fin 2 → ℤ := ![a, b]
  have hy_eq : y = g • y' := by
    funext i
    fin_cases i
    · simp [y', ha]
    · simp [y', hb]
  have hcol' : a * A.mulVec y' 1 = b * A.mulVec y' 0 := by
    have hmul : A.mulVec y = g • A.mulVec y' := by
      rw [hy_eq, Matrix.mulVec_smul]
    rw [hmul, hy_eq] at hcol
    simp only [y', Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hcol
    have hg2 : g * g ≠ 0 := mul_ne_zero hg_ne hg_ne
    apply mul_left_cancel₀ hg2
    linarith
  have hdvd_a : a ∣ A.mulVec y' 0 :=
    hcop.dvd_of_dvd_mul_left ⟨A.mulVec y' 1, by linarith⟩
  have hdvd_b : b ∣ A.mulVec y' 1 :=
    hcop.symm.dvd_of_dvd_mul_left ⟨A.mulVec y' 0, by linarith⟩
  by_cases ha0 : a = 0
  · rcases hdvd_b with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hAy0 : A.mulVec y' 0 = 0 := by
      rw [ha0, zero_mul] at hcol'
      have hb_ne : b ≠ 0 := by
        intro hb0
        apply hy
        rw [hy_eq]
        funext i
        fin_cases i <;> simp [y', ha0, hb0]
      exact (mul_eq_zero.mp hcol'.symm).resolve_left hb_ne
    have hAy' : A.mulVec y' = m • y' := by
      funext i
      fin_cases i
      · change A.mulVec y' 0 = m * a; rw [hAy0, ha0, mul_zero]
      · change A.mulVec y' 1 = m * b; rw [hm]; ring
    rw [hy_eq, Matrix.mulVec_smul, hAy', smul_comm]
  · rcases hdvd_a with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hAy1 : A.mulVec y' 1 = b * m := by
      apply mul_left_cancel₀ ha0
      calc a * A.mulVec y' 1 = b * A.mulVec y' 0 := hcol'
        _ = b * (a * m) := by rw [hm]
        _ = a * (b * m) := by ring
    have hAy' : A.mulVec y' = m • y' := by
      funext i
      fin_cases i
      · change A.mulVec y' 0 = m * a; rw [hm]; ring
      · change A.mulVec y' 1 = m * b; rw [hAy1]; ring
    rw [hy_eq, Matrix.mulVec_smul, hAy', smul_comm]

private lemma mulVec_pow_of_eigen (A : Matrix (Fin 2) (Fin 2) ℤ) (m : ℤ) (y : Fin 2 → ℤ)
    (hy : A.mulVec y = m • y) : ∀ n : ℕ, (A ^ n).mulVec y = (m ^ n) • y := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hy, smul_smul, pow_succ]

private lemma hasEigenvalue_of_int_eigen (A : Matrix (Fin 2) (Fin 2) ℤ) (m : ℤ)
    {y : Fin 2 → ℤ} (hy : y ≠ 0) (hm : A.mulVec y = m • y) :
    Module.End.HasEigenvalue (Matrix.toLin' (A.map (Int.cast : ℤ → ℝ))) (m : ℝ) := by
  let x : Fin 2 → ℝ := fun i => (y i : ℝ)
  have hx : x ≠ 0 := by
    intro h0
    apply hy
    funext i
    have hi : (y i : ℝ) = 0 := congr_fun h0 i
    exact Int.cast_eq_zero.mp hi
  have hfx : Matrix.toLin' (A.map (Int.cast : ℤ → ℝ)) x = (m : ℝ) • x := by
    funext i
    rw [Matrix.toLin'_apply]
    have h1 : ((A.map (Int.cast : ℤ → ℝ)).mulVec x) i = ((A.mulVec y i : ℤ) : ℝ) := by
      simp [Matrix.mulVec, dotProduct, x, Fin.sum_univ_two]
    rw [h1, hm]
    simp [x]
  have hev : Module.End.HasEigenvector (Matrix.toLin' (A.map (Int.cast : ℤ → ℝ))) (m : ℝ) x :=
    ⟨Module.End.mem_eigenspace_iff.mpr hfx, hx⟩
  intro hbot
  have hmem := hev.1
  rw [hbot, Submodule.mem_bot] at hmem
  exact hev.2 hmem

private lemma pow_mulVec_nonempty {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 1 < |A.det|) (n : ℕ) :
    ∃ y : Fin 2 → ℤ, (A ^ n).mulVec y ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : (A ^ n).mulVec ![1, 0] = 0 := h ![1, 0]
  have hcol00 : (A ^ n) 0 0 = 0 := by
    have := congr_fun h0 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hcol10 : (A ^ n) 1 0 = 0 := by
    have := congr_fun h0 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hdet0 : (A ^ n).det = 0 := by
    rw [Matrix.det_fin_two, hcol00, hcol10]
    norm_num
  rw [Matrix.det_pow] at hdet0
  have hAdet0 : A.det = 0 := eq_zero_of_pow_eq_zero hdet0
  rw [hAdet0, abs_zero] at hdet
  omega

private lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

end MO456385

theorem OMA.solution : type_of% @OMA.S_mo_456385.main := by
  intro A heig hdet
  refine ⟨Real.sqrt 2, ?_, ?_⟩
  · calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let C : ℝ := Real.sqrt ((A 0 0 : ℝ) ^ 2 + (A 0 1 : ℝ) ^ 2 + (A 1 0 : ℝ) ^ 2 + (A 1 1 : ℝ) ^ 2)
  have hC1 : 1 ≤ C := MO456385.frob_ge_one hdet
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hsqC_ge_one : 1 ≤ Real.sqrt C := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt C := Real.sqrt_le_sqrt hC1
  have hsqC_pos : 0 < Real.sqrt C := lt_of_lt_of_le zero_lt_one hsqC_ge_one
  have hdet2 : (2 : ℝ) ≤ |(A.det : ℝ)| := by
    have h2 : (2 : ℤ) ≤ |A.det| := by omega
    exact_mod_cast h2
  have hlb : ∀ n : ℕ, (Real.sqrt 2) ^ n ≤ Real.sqrt C * delta A n := by
    intro n
    have hne : {r : ℝ | ∃ y : Fin 2 → ℤ, (A ^ n).mulVec y ≠ 0 ∧ r = norm2 ((A ^ n).mulVec y)}.Nonempty := by
      rcases MO456385.pow_mulVec_nonempty hdet n with ⟨y, hy⟩
      exact ⟨norm2 ((A ^ n).mulVec y), y, hy, rfl⟩
    have hmem_lb : ∀ r ∈ {r : ℝ | ∃ y : Fin 2 → ℤ, (A ^ n).mulVec y ≠ 0 ∧ r = norm2 ((A ^ n).mulVec y)},
        (Real.sqrt 2) ^ n / Real.sqrt C ≤ r := by
      rintro r ⟨y, hy_pow_ne, rfl⟩
      have hy_ne : y ≠ 0 := by
        intro h0
        apply hy_pow_ne
        rw [h0, Matrix.mulVec_zero]
      let D : ℤ := y 0 * A.mulVec y 1 - y 1 * A.mulVec y 0
      by_cases hD0 : D = 0
      · -- Case 1: y and A y are collinear, so y is an integer eigenvector with |m| ≥ 2.
        have hcol : y 0 * A.mulVec y 1 = y 1 * A.mulVec y 0 := sub_eq_zero.mp hD0
        obtain ⟨m, hm⟩ := MO456385.exists_int_eigenvalue_of_collinear A hy_ne hcol
        have hmeig := MO456385.hasEigenvalue_of_int_eigen A m hy_ne hm
        have hm0 : m ≠ 0 := fun h => heig 0 (by simp) (by simpa [h] using hmeig)
        have hm1 : m ≠ 1 := fun h => heig 1 (by simp) (by simpa [h] using hmeig)
        have hmm1 : m ≠ -1 := fun h => heig (-1) (by simp) (by simpa [h] using hmeig)
        have hm2 : (2 : ℝ) ≤ |(m : ℝ)| := by
          have : (2 : ℤ) ≤ |m| := by
            rcases abs_cases m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          exact_mod_cast this
        rw [MO456385.mulVec_pow_of_eigen A m y hm n, MO456385.norm2_smul]
        have hny : 1 ≤ norm2 y := MO456385.norm2_ge_one hy_ne
        have hsq2_le_2 : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := by norm_num
        have hpow : (Real.sqrt 2) ^ n ≤ |(m : ℝ)| ^ n :=
          pow_le_pow_left₀ (Real.sqrt_nonneg 2) (hsq2_le_2.trans hm2) n
        have hdiv : (Real.sqrt 2) ^ n / Real.sqrt C ≤ (Real.sqrt 2) ^ n :=
          div_le_self (pow_nonneg (Real.sqrt_nonneg 2) n) hsqC_ge_one
        calc (Real.sqrt 2) ^ n / Real.sqrt C
            ≤ (Real.sqrt 2) ^ n := hdiv
          _ ≤ |(m : ℝ)| ^ n := hpow
          _ = |(m : ℝ)| ^ n * 1 := (mul_one _).symm
          _ ≤ |(m : ℝ)| ^ n * norm2 y :=
              mul_le_mul_of_nonneg_left hny (pow_nonneg (abs_nonneg _) n)
          _ = |((m ^ n : ℤ) : ℝ)| * norm2 y := by rw [Int.cast_pow, abs_pow]
      · -- Case 2: D ≠ 0, so |det([A^n y, A^(n+1) y])| ≥ |det A|^n ≥ 2^n.
        let v : Fin 2 → ℤ := (A ^ n).mulVec y
        let w : Fin 2 → ℤ := A.mulVec v
        let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![y 0, A.mulVec y 0], ![y 1, A.mulVec y 1]]
        have hM_det : M.det = D := by
          simp only [M, D, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          ring
        have hAM_eq : (A ^ n) * M = Matrix.of ![![v 0, w 0], ![v 1, w 1]] := by
          have hw_eq : (A ^ n).mulVec (A.mulVec y) = w := by
            dsimp only [w, v]
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pow_mul_comm']
          ext i k
          fin_cases i <;> fin_cases k
          · simp [M, v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · rw [← hw_eq]
            simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · simp [M, v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · rw [← hw_eq]
            simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hvw_det : v 0 * w 1 - v 1 * w 0 = (A.det) ^ n * D := by
          have h1 := congr_arg Matrix.det hAM_eq
          rw [Matrix.det_mul, Matrix.det_pow, hM_det] at h1
          have h2 : (Matrix.of ![![v 0, w 0], ![v 1, w 1]] : Matrix (Fin 2) (Fin 2) ℤ).det =
              v 0 * w 1 - v 1 * w 0 := by
            simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            ring
          rw [h2] at h1
          exact h1.symm
        have hD_ge : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hD0
        have h2n_le : (2 : ℝ) ^ n ≤ |((v 0 : ℝ) * (w 1 : ℝ) - (v 1 : ℝ) * (w 0 : ℝ))| := by
          have hcast : (v 0 : ℝ) * (w 1 : ℝ) - (v 1 : ℝ) * (w 0 : ℝ) = ((A.det : ℝ) ^ n) * (D : ℝ) := by
            exact_mod_cast hvw_det
          rw [hcast, abs_mul, abs_pow]
          calc (2 : ℝ) ^ n = (2 : ℝ) ^ n * 1 := (mul_one _).symm
            _ ≤ |(A.det : ℝ)| ^ n * |(D : ℝ)| :=
                mul_le_mul (pow_le_pow_left₀ (by norm_num) hdet2 n) hD_ge (by norm_num)
                  (pow_nonneg (abs_nonneg _) n)
        have hhad := MO456385.hadamard_2x2 v w
        have hwf : norm2 w ≤ C * norm2 v := MO456385.norm2_mulVec_le A v
        have hsq_le : (2 : ℝ) ^ n ≤ C * (norm2 v) ^ 2 := by
          calc (2 : ℝ) ^ n ≤ norm2 v * norm2 w := h2n_le.trans hhad
            _ ≤ norm2 v * (C * norm2 v) :=
                mul_le_mul_of_nonneg_left hwf (MO456385.norm2_nonneg v)
            _ = C * (norm2 v) ^ 2 := by ring
        have hrt := Real.sqrt_le_sqrt hsq_le
        rw [MO456385.sqrt_two_pow n, Real.sqrt_mul (le_of_lt hC_pos),
          Real.sqrt_sq (MO456385.norm2_nonneg v)] at hrt
        exact (div_le_iff₀' hsqC_pos).mpr hrt
    have hinf := le_csInf hne hmem_lb
    exact (div_le_iff₀' hsqC_pos).mp hinf
  have hdelta_nn : ∀ n : ℕ, 0 ≤ delta A n := fun n => by
    have h := hlb n
    have hpow_nn : 0 ≤ (Real.sqrt 2) ^ n := pow_nonneg (Real.sqrt_nonneg 2) n
    nlinarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt C, Filter.Eventually.of_forall fun n => ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg 2) n),
    Real.norm_of_nonneg (hdelta_nn n)]
  exact hlb n
