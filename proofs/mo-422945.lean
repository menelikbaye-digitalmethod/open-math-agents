import OMAStatements.S_mo_422945
import Mathlib

namespace OMA.P_mo_422945

open OMA.S_mo_422945

private theorem prodBound (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    s.prod ≤ Real.exp (s.sum - s.card) ∧
      (s.prod = Real.exp (s.sum - s.card) → ∀ x ∈ s, x = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      obtain ⟨hle, heq⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      have hab : a ≤ Real.exp (a - 1) := by linarith [Real.add_one_le_exp (a - 1)]
      have he : Real.exp ((a ::ₘ s).sum - (a ::ₘ s).card) =
          Real.exp (a - 1) * Real.exp (s.sum - s.card) := by
        rw [← Real.exp_add]
        congr 1
        simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        ring
      rw [he, Multiset.prod_cons]
      refine ⟨(mul_le_mul_of_nonneg_left hle ha).trans
        (mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le), ?_⟩
      intro hprod
      have ha1 : a = 1 := by
        by_contra h
        have hab' : a < Real.exp (a - 1) := by
          linarith [Real.add_one_lt_exp (sub_ne_zero.mpr h)]
        exact (ne_of_lt ((mul_le_mul_of_nonneg_left hle ha).trans_lt
          (mul_lt_mul_of_pos_right hab' (Real.exp_pos _)))) hprod
      subst a
      have ht : s.prod = Real.exp (s.sum - s.card) := by simpa using hprod
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · rfl
      · exact heq ht x hx

private theorem detNilpotent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : IsNilpotent A) : (A + 1).det = 1 := by
  have hpoly : (-A).charpoly = Polynomial.X ^ n := by
    simpa using sub_eq_zero.mp ((Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA.neg).eq_zero)
  have h := congrArg (Polynomial.eval 1) hpoly
  rw [Matrix.eval_charpoly] at h
  simpa [sub_neg_eq_add, add_comm] using h

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
    A.trace = 0 → (shifted A).charpoly.Splits →
    (∀ x ∈ (shifted A).charpoly.roots, 0 ≤ x) →
    (A + 1).det ≤ 1 ∧ ((A + 1).det = 1 ↔ IsNilpotent A) := by
  intro n A htr hsp hNonneg
  let B := shifted A
  let roots := B.charpoly.roots
  have hcard : roots.card = n := by rw [← hsp.natDegree_eq_card_roots]; simp
  have hsum : roots.sum = (n : ℝ) := by
    rw [← Matrix.trace_eq_sum_roots_charpoly_of_splits hsp]
    change ((A + 1).map (algebraMap ℚ ℝ)).trace = _
    rw [← AddMonoidHom.map_trace, Matrix.trace_add, htr]
    simp
  have hd : B.det = ((A + 1).det : ℝ) := ((algebraMap ℚ ℝ).map_det _).symm
  obtain ⟨hb, hall⟩ := prodBound roots hNonneg
  rw [hcard, hsum, sub_self, Real.exp_zero] at hb hall
  have hrootProd := Matrix.det_eq_prod_roots_charpoly_of_splits hsp
  change B.det = roots.prod at hrootProd
  refine ⟨?_, ⟨?_, detNilpotent⟩⟩
  · rw [← hrootProd, hd] at hb
    exact_mod_cast hb
  · intro hEq
    have hr : roots = Multiset.replicate n 1 := Multiset.eq_replicate.mpr
      ⟨hcard, hall (by rw [← hrootProd, hd, hEq, Rat.cast_one])⟩
    have hpoly : B.charpoly = (Polynomial.X - 1) ^ n := by
      rw [hsp.eq_prod_roots_of_monic B.charpoly_monic]
      change (roots.map (fun x => Polynomial.X - Polynomial.C x)).prod = _
      simp [hr]
    have hpower : (B - 1) ^ n = 0 := by
      simpa [hpoly] using B.aeval_self_charpoly
    let M : Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) ℝ :=
      (algebraMap ℚ ℝ).mapMatrix
    have hM : B - 1 = M A := by
      change M (A + 1) - 1 = M A
      rw [map_add, map_one, add_sub_cancel_right]
    have hh : M (A ^ n) = M 0 := by simpa [hM, map_pow] using hpower
    refine ⟨n, ?_⟩
    ext i j
    exact (algebraMap ℚ ℝ).injective (congrArg (fun x => x i j) hh)

end OMA.P_mo_422945

theorem OMA.solution : type_of% @OMA.S_mo_422945.main := OMA.P_mo_422945.main
