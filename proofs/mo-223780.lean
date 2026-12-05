import OMAStatements.S_mo_223780
import Mathlib

open OMA.S_mo_223780

private lemma approxMat_sub_fern (k : ℕ) (hk : 0 < k) (i : Fin 3) (a b : Fin 2) :
    approxMat k i a b - fern i a b = (tag i a b : ℚ) / (500 * (k : ℚ)) := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [approxMat, fern, numerator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  field_simp [hk0]
  ring

private lemma abs_tag_le_two (i : Fin 3) (a b : Fin 2) : |(tag i a b : ℚ)| ≤ 2 := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [tag]

private lemma approxMat_eq_smul (k : ℕ) (i : Fin 3) :
    approxMat k i = ((500 * (k : ℚ))⁻¹) • (numerator k i).map (Int.cast : ℤ → ℚ) := by
  ext a b
  simp [approxMat, div_eq_inv_mul]

private lemma det_numerator_ne_zero (k : ℕ) (hk : 0 < k) (i : Fin 3) :
    (numerator k i).det ≠ 0 := by
  have hk' : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
  fin_cases i <;>
  · simp [numerator, C, tag, Matrix.det_fin_two]
    nlinarith

private lemma det_approxMat_ne_zero (k : ℕ) (hk : 0 < k) (i : Fin 3) :
    (approxMat k i).det ≠ 0 := by
  have hk0 : (500 * (k : ℚ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [approxMat_eq_smul, Matrix.det_smul]
  have hmap : ((numerator k i).map (Int.cast : ℤ → ℚ)).det = ((numerator k i).det : ℚ) := by
    simpa using ((Int.castRingHom ℚ).map_det (numerator k i)).symm
  rw [hmap]
  exact mul_ne_zero (pow_ne_zero _ hk0) (Int.cast_ne_zero.mpr (det_numerator_ne_zero k hk i))

private lemma prod_approxMat_eq (k : ℕ) (w : List (Fin 3)) :
    (w.map (approxMat k)).prod =
      (((500 * (k : ℚ))⁻¹) ^ w.length) • ((w.map (numerator k)).prod).map (Int.cast : ℤ → ℚ) := by
  induction w with
  | nil =>
    simp [Matrix.map_one]
  | cons i ws ih =>
    have hmap :
        (numerator k i).map (Int.cast : ℤ → ℚ) *
          ((ws.map (numerator k)).prod).map (Int.cast : ℤ → ℚ) =
        (numerator k i * (ws.map (numerator k)).prod).map (Int.cast : ℤ → ℚ) := by
      simpa using ((Int.castRingHom ℚ).mapMatrix.map_mul
        (numerator k i) (ws.map (numerator k)).prod).symm
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih, approxMat_eq_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmap]

private lemma tag_mul_tag (i j : Fin 3) : tag i * tag j = tag i := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tag, Matrix.mul_apply, Fin.sum_univ_two]

private lemma prod_numerator_mod5 (k : ℕ) (i : Fin 3) (w : List (Fin 3)) :
    ∀ a b : Fin 2, 5 ∣ ((i :: w).map (numerator k)).prod a b - tag i a b := by
  induction w generalizing i with
  | nil =>
    intro a b
    refine ⟨(k : ℤ) * C i a b, ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      numerator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  | cons j ws ih =>
    intro a b
    have hmul : ((i :: j :: ws).map (numerator k)).prod =
        numerator k i * ((j :: ws).map (numerator k)).prod := by
      simp
    rw [hmul, ← tag_mul_tag i j]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h0 := ih j 0 b
    have h1 := ih j 1 b
    have hL0 : 5 ∣ numerator k i a 0 - tag i a 0 :=
      ⟨(k : ℤ) * C i a 0, by
        simp only [numerator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩
    have hL1 : 5 ∣ numerator k i a 1 - tag i a 1 :=
      ⟨(k : ℤ) * C i a 1, by
        simp only [numerator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩
    rcases h0 with ⟨x0, hx0⟩
    rcases h1 with ⟨x1, hx1⟩
    rcases hL0 with ⟨y0, hy0⟩
    rcases hL1 with ⟨y1, hy1⟩
    refine ⟨y0 * ((j :: ws).map (numerator k)).prod 0 b + tag i a 0 * x0 +
      y1 * ((j :: ws).map (numerator k)).prod 1 b + tag i a 1 * x1, ?_⟩
    linear_combination ((j :: ws).map (numerator k)).prod 0 b * hy0 + tag i a 0 * hx0 +
      ((j :: ws).map (numerator k)).prod 1 b * hy1 + tag i a 1 * hx1

private lemma int_rel_of_rat_prop {k : ℕ} (hk : 0 < k) {u v : List (Fin 3)} {c : ℚ}
    (h : (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod) :
    ∃ a b : ℤ, ¬ (5 ∣ a ∧ 5 ∣ b) ∧
      ∀ r s : Fin 2, a * (u.map (numerator k)).prod r s = b * (v.map (numerator k)).prod r s := by
  have hk0 : (500 * (k : ℚ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  set s : ℚ := ((500 * (k : ℚ))⁻¹) ^ u.length
  have hs : s ≠ 0 := pow_ne_zero _ hk0
  rw [prod_approxMat_eq, prod_approxMat_eq, smul_smul] at h
  let q : ℚ := s⁻¹ * (c * (((500 * (k : ℚ))⁻¹) ^ v.length))
  have hq : ((u.map (numerator k)).prod).map (Int.cast : ℤ → ℚ) =
      q • ((v.map (numerator k)).prod).map (Int.cast : ℤ → ℚ) := by
    have h' := congrArg (fun M => s⁻¹ • M) h
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul] at h'
    exact h'
  refine ⟨(q.den : ℤ), q.num, ?_, ?_⟩
  · rintro ⟨ha, hb⟩
    have ha' : (5 : ℕ) ∣ q.den := Int.natCast_dvd_natCast.mp ha
    have hb' : (5 : ℕ) ∣ q.num.natAbs := Int.natCast_dvd.mp hb
    have hg : 5 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hb' ha'
    rw [q.reduced] at hg
    omega
  · intro r s
    have hrs := congrArg (fun M => M r s) hq
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hrs
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hqeq] at hrs
    have hrs' : ((((q.den : ℤ) * (u.map (numerator k)).prod r s : ℤ) : ℚ)) =
        (((q.num * (v.map (numerator k)).prod r s : ℤ) : ℚ)) := by
      push_cast
      field_simp [hden0] at hrs ⊢
      linarith
    exact Int.cast_injective hrs'

private lemma projective_free {k : ℕ} (hk : 0 < k) :
    ∀ (u v : List (Fin 3)) (c : ℚ), c ≠ 0 →
      (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod → u = v := by
  intro u
  induction u with
  | nil =>
    intro v c _ h
    cases v with
    | nil => rfl
    | cons j v' =>
      obtain ⟨a, b, hcop, hrel⟩ := int_rel_of_rat_prop hk h
      have h00 := hrel 0 0
      have h11 := hrel 1 1
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply_eq, mul_one] at h00 h11
      obtain ⟨x0, hx0⟩ := prod_numerator_mod5 k j v' 0 0
      obtain ⟨x1, hx1⟩ := prod_numerator_mod5 k j v' 1 1
      simp only [tag, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hx0 hx1
      have ha : 5 ∣ a := ⟨b * x1, by linear_combination h11 + b * hx1⟩
      rcases ha with ⟨ta, hta⟩
      have hb : 5 ∣ b := ⟨ta - b * x0, by linear_combination hta - h00 - b * hx0⟩
      exact absurd ⟨⟨ta, hta⟩, hb⟩ hcop
  | cons i u' ih =>
    intro v c hc h
    cases v with
    | nil =>
      obtain ⟨a, b, hcop, hrel⟩ := int_rel_of_rat_prop hk h
      have h00 := hrel 0 0
      have h11 := hrel 1 1
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply_eq, mul_one] at h00 h11
      obtain ⟨x0, hx0⟩ := prod_numerator_mod5 k i u' 0 0
      obtain ⟨x1, hx1⟩ := prod_numerator_mod5 k i u' 1 1
      simp only [tag, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hx0 hx1
      have hb : 5 ∣ b := ⟨a * x1, by linear_combination -h11 + a * hx1⟩
      rcases hb with ⟨tb, htb⟩
      have ha : 5 ∣ a := ⟨tb - a * x0, by linear_combination htb + h00 - a * hx0⟩
      exact absurd ⟨ha, ⟨tb, htb⟩⟩ hcop
    | cons j v' =>
      obtain ⟨a, b, hcop, hrel⟩ := int_rel_of_rat_prop hk h
      have h00 := hrel 0 0
      have h10 := hrel 1 0
      obtain ⟨xu0, hxu0⟩ := prod_numerator_mod5 k i u' 0 0
      obtain ⟨xv0, hxv0⟩ := prod_numerator_mod5 k j v' 0 0
      obtain ⟨xu1, hxu1⟩ := prod_numerator_mod5 k i u' 1 0
      obtain ⟨xv1, hxv1⟩ := prod_numerator_mod5 k j v' 1 0
      simp only [tag, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hxu0 hxv0 hxu1 hxv1
      have hab : 5 ∣ a - b := ⟨b * xv0 - a * xu0, by
        linear_combination h00 - a * hxu0 + b * hxv0⟩
      have hna : ¬ (5 ∣ a) := by
        intro ha
        rcases ha with ⟨ta, hta⟩
        rcases hab with ⟨tab, htab⟩
        exact hcop ⟨⟨ta, hta⟩, ⟨ta - tab, by linarith⟩⟩
      have hij_dvd : 5 ∣ a * ((i.val : ℤ) - (j.val : ℤ)) := by
        rcases hab with ⟨tab, htab⟩
        refine ⟨b * xv1 - a * xu1 - tab * (j.val : ℤ), ?_⟩
        linear_combination h10 - a * hxu1 + b * hxv1 - (j.val : ℤ) * htab
      have hij : i = j := by
        rcases hij_dvd with ⟨t, ht⟩
        apply Fin.ext
        by_contra hne
        apply hna
        have hi : i.val < 3 := i.isLt
        have hj : j.val < 3 := j.isLt
        have hcases : (i.val : ℤ) - (j.val : ℤ) = 1 ∨ (i.val : ℤ) - (j.val : ℤ) = -1 ∨
            (i.val : ℤ) - (j.val : ℤ) = 2 ∨ (i.val : ℤ) - (j.val : ℤ) = -2 := by omega
        rcases hcases with h1 | h1 | h1 | h1 <;> rw [h1] at ht <;> exact ⟨a / 5, by omega⟩
      subst hij
      have hinv : (approxMat k i)⁻¹ * approxMat k i = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_approxMat_ne_zero k hk i))
      have htail : (u'.map (approxMat k)).prod = c • (v'.map (approxMat k)).prod := by
        simp only [List.map_cons, List.prod_cons] at h
        rw [← Matrix.mul_smul] at h
        have h' := congrArg ((approxMat k i)⁻¹ * ·) h
        simpa [← mul_assoc, hinv] using h'
      exact congrArg (i :: ·) (ih v' c hc htail)

theorem OMA.solution : type_of% @OMA.S_mo_223780.main := by
  intro ε hε
  let k : ℕ := Nat.floor (1 / ε) + 1
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨k, hk, ?_, det_approxMat_ne_zero k hk, projective_free hk⟩
  intro i a b
  rw [approxMat_sub_fern k hk i a b, abs_div]
  have h500k : (0 : ℚ) < 500 * (k : ℚ) := by positivity
  rw [abs_of_pos h500k]
  have hlt : 1 / ε < (k : ℚ) := by simpa [k] using Nat.lt_floor_add_one (1 / ε)
  have h1 : 1 < ε * (k : ℚ) := by
    have := mul_lt_mul_of_pos_left hlt hε
    rwa [mul_one_div_cancel hε.ne'] at this
  have htag : |(tag i a b : ℚ)| ≤ 2 := abs_tag_le_two i a b
  rw [div_lt_iff₀ h500k]
  nlinarith
