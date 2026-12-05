import OMAStatements.S_mo_435098

open Polynomial Polynomial.Chebyshev Real OMA.S_mo_435098

namespace OMA.Aux_mo435098

noncomputable def tt (m b : ℕ) : ℝ := (2 * (b:ℝ) + 1) * (4 * π / (4 * (m:ℝ) + 1))

lemma sin_tt_ne (m b : ℕ) (hb : b < m) : Real.sin (tt m b) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  unfold tt at hk
  have hN : (4 * (m:ℝ) + 1) ≠ 0 := by positivity
  have h2 : (4 * (2 * (b:ℝ) + 1)) = k * (4 * (m:ℝ) + 1) := by
    field_simp at hk
    have hp := Real.pi_pos
    nlinarith [hp]
  have h3 : (4 * (2 * (b:ℤ) + 1)) = k * (4 * (m:ℤ) + 1) := by exact_mod_cast h2
  have hb' : (b:ℤ) + 1 ≤ m := by exact_mod_cast hb
  have hk0 : 0 < k := by
    by_contra hh
    push Not at hh
    nlinarith
  have hk4 : k < 4 := by
    by_contra hh
    push Not at hh
    nlinarith
  interval_cases k <;> omega

lemma cos_tt_inj (m b b' : ℕ) (hb : b < m) (hb' : b' < m)
    (h : Real.cos (tt m b) = Real.cos (tt m b')) : b = b' := by
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp h
  unfold tt at hk
  have hN : (4 * (m:ℝ) + 1) ≠ 0 := by positivity
  have hp := Real.pi_pos
  have h2 : ((2 * (b':ℝ) + 1) * 4) = k * 2 * (4 * (m:ℝ) + 1) + ((2 * (b:ℝ) + 1) * 4) ∨
      ((2 * (b':ℝ) + 1) * 4) = k * 2 * (4 * (m:ℝ) + 1) - ((2 * (b:ℝ) + 1) * 4) := by
    rcases hk with hk | hk
    · left
      field_simp at hk
      nlinarith [hp]
    · right
      field_simp at hk
      nlinarith [hp]
  have hb1 : (b:ℤ) + 1 ≤ m := by exact_mod_cast hb
  have hb1' : (b':ℤ) + 1 ≤ m := by exact_mod_cast hb'
  rcases h2 with h2 | h2
  · have h3 : ((2 * (b':ℤ) + 1) * 4) = k * 2 * (4 * (m:ℤ) + 1) + ((2 * (b:ℤ) + 1) * 4) := by exact_mod_cast h2
    have : (b':ℤ) = b := by
      have hk0 : k = 0 := by
        by_contra hh
        rcases lt_or_gt_of_ne hh with hh | hh
        · nlinarith
        · nlinarith
      subst hk0; omega
    omega
  · have h3 : ((2 * (b':ℤ) + 1) * 4) = k * 2 * (4 * (m:ℤ) + 1) - ((2 * (b:ℤ) + 1) * 4) := by exact_mod_cast h2
    exfalso
    have hk1 : k = 1 := by
      have : 0 < k := by nlinarith
      have : k < 2 := by nlinarith
      omega
    subst hk1
    omega

noncomputable def cc (m b : ℕ) : ℝ := Real.cos (tt m b)

lemma det_U_ne (m : ℕ) :
    (Matrix.of fun a b : Fin m => (U ℝ (a:ℕ)).eval (cc m b)).det ≠ 0 := by
  set p : Fin m → ℝ[X] := fun a => C (((2:ℝ) ^ (a:ℕ))⁻¹) * U ℝ (a:ℕ) with hp
  have hdeg : ∀ i, (p i).natDegree = i := by
    intro i
    simp only [hp]
    rw [natDegree_C_mul (by positivity)]
    exact natDegree_U_natCast ℝ _
  have hmon : ∀ i, Monic (p i) := by
    intro i
    simp only [hp]
    unfold Monic
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_U_natCast]
    field_simp
  have hinj : Function.Injective (fun b : Fin m => cc m b) := by
    intro b b' h
    exact Fin.ext (cos_tt_inj m b b' b.2 b'.2 h)
  have hv := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun b : Fin m => cc m b) p hdeg hmon
  have hne : (Matrix.vandermonde fun b : Fin m => cc m b).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  rw [hv] at hne
  set F : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b : Fin m => (U ℝ (a:ℕ)).eval (cc m b)
  have hM : (Matrix.of (fun i j : Fin m => ((p j).eval (cc m i)))) =
      F.transpose * Matrix.diagonal (fun j : Fin m => ((2:ℝ) ^ (j:ℕ))⁻¹) := by
    ext i j
    simp [F, hp, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  rw [hM, Matrix.det_mul, Matrix.det_transpose] at hne
  intro h0
  apply hne
  rw [h0, zero_mul]


lemma sum_range_split (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), g k = ∑ a ∈ Finset.range n, (g (2 * a) + g (2 * a + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring_nf

lemma sum_split (m : ℕ) (f : Fin (2 * m) → ℝ) :
    ∑ k, f k = ∑ a : Fin m, f ⟨2 * a, by omega⟩ + ∑ a : Fin m, f ⟨2 * a + 1, by omega⟩ := by
  set g : ℕ → ℝ := fun k => if h : k < 2 * m then f ⟨k, h⟩ else 0 with hg
  have h1 : ∑ k, f k = ∑ k : Fin (2 * m), g k := by
    apply Finset.sum_congr rfl; intro k _; simp [hg, k.2]
  have h2 := sum_range_split g m
  rw [← Fin.sum_univ_eq_sum_range g (2 * m), Finset.sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range (fun a => g (2 * a)) m,
    ← Fin.sum_univ_eq_sum_range (fun a => g (2 * a + 1)) m] at h2
  rw [h1, h2]
  congr 1
  · apply Finset.sum_congr rfl; intro a _; simp [hg]
  · apply Finset.sum_congr rfl; intro a _; simp only [hg]
    rw [dif_pos (by omega)]

lemma entry (m : ℕ) (a b : Fin m) :
    dstVSub m a b = (U ℝ (a:ℕ)).eval (cc m b) * Real.sin (tt m b) := by
  unfold dstVSub dstV cc
  rw [U_real_cos]
  unfold tt
  have hN : (4 * (m:ℝ) + 1) ≠ 0 := by positivity
  have hN2 : (2 * (m:ℝ) + 1/2) ≠ 0 := by positivity
  simp only [Matrix.of_apply]
  push_cast
  congr 1
  field_simp
  ring

lemma det_ne (m : ℕ) : (dstVSub m).det ≠ 0 := by
  have h : dstVSub m = (Matrix.of fun a b : Fin m => (U ℝ (a:ℕ)).eval (cc m b)) *
      Matrix.diagonal (fun b : Fin m => Real.sin (tt m b)) := by
    ext a b
    simp [Matrix.mul_apply, Matrix.diagonal_apply, entry]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (det_U_ne m) (Finset.prod_ne_zero_iff.mpr fun b _ => sin_tt_ne m b b.2)


noncomputable def SS (m k : ℕ) : ℝ := Real.sin (2 * ((k:ℝ) + 1) * Real.pi / ((2 * (m:ℝ)) + 1 / 2))

lemma exists_x (m : ℕ) : ∃ x : Fin m → ℝ, ∀ b : Fin m,
    ∑ a : Fin m, x a * dstVSub m a b =
      (if (2 * (b:ℕ)) = 0 then (1:ℝ) else 0) -
        ∑ b' : Fin m, SS m (2 * (b':ℕ)) * dstV (2 * m) ⟨2 * b', by omega⟩ ⟨2 * b, by omega⟩ := by
  set r : Fin m → ℝ := fun b => (if (2 * (b:ℕ)) = 0 then (1:ℝ) else 0) -
        ∑ b' : Fin m, SS m (2 * (b':ℕ)) * dstV (2 * m) ⟨2 * b', by omega⟩ ⟨2 * b, by omega⟩ with hr
  refine ⟨Matrix.vecMul r (dstVSub m)⁻¹, ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul r (dstVSub m)⁻¹) (dstVSub m) = r := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne m)),
      Matrix.vecMul_one]
  intro b
  have := congrFun h b
  simpa [Matrix.vecMul, dotProduct, hr] using this

lemma exists_v (m : ℕ) :
    ∃ v : Fin (2 * m) → ℝ,
        (∀ j : Fin (2 * m), Even j.val →
          v j = Real.sin (2 * ((j.val : ℝ) + 1) * Real.pi / ((2 * m : ℝ) + 1 / 2))) ∧
        (∀ l : Fin (2 * m), Even l.val →
          ∑ k : Fin (2 * m), v k * dstV (2 * m) k l = if l.val = 0 then 1 else 0) := by
  obtain ⟨x, hx⟩ := exists_x m
  let xN : ℕ → ℝ := fun n => if h : n < m then x ⟨n, h⟩ else 0
  let v : Fin (2 * m) → ℝ := fun k => if Even k.val then SS m k.val else xN (k.val / 2)
  refine ⟨v, ?_, ?_⟩
  · intro j hj
    simp [v, hj, SS]
  · intro l hl
    obtain ⟨b, hb⟩ := hl
    have hbm : b < m := by have := l.2; omega
    have hl' : l = ⟨2 * b, by omega⟩ := Fin.ext (by simp; omega)
    rw [hl']
    rw [sum_split]
    have e1 : ∀ a : Fin m, v ⟨2 * a, by omega⟩ = SS m (2 * (a:ℕ)) := by
      intro a; simp [v]
    have e2 : ∀ a : Fin m, v ⟨2 * a + 1, by omega⟩ = x a := by
      intro a
      have : ¬ Even (2 * (a:ℕ) + 1) := by simp
      simp only [v, if_neg this, xN]
      rw [dif_pos (by omega)]
      congr 2
      omega
    simp only [e1, e2]
    have := hx ⟨b, hbm⟩
    have e3 : ∀ a : Fin m, dstV (2 * m) ⟨2 * (a:ℕ) + 1, by omega⟩ ⟨2 * b, by omega⟩ = dstVSub m a ⟨b, hbm⟩ := by
      intro a; rfl
    simp only [e3]
    simp only [] at this ⊢
    linarith

end OMA.Aux_mo435098

theorem OMA.solution : type_of% @OMA.S_mo_435098.main := by
  intro m hm
  exact ⟨OMA.Aux_mo435098.det_ne m, OMA.Aux_mo435098.exists_v m⟩
