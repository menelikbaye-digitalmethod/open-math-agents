import OMAStatements.S_mo_315063
import Mathlib

/-! Proof for mo-315063: the mixed partials of log det at a positive definite A are
-(A^-1)_{li} (A^-1)_{jk} (rank two determinant identity plus one-variable calculus), so the sum in (2)
equals -trace(A^-1 P A^-1 P^H) = -trace(Q Q^H) with Q = S P S, S the square root of A^-1. -/

namespace OMA.P315063
open OMA.S_mo_315063 Matrix
open scoped ComplexOrder

theorem det_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) (i j k l : Fin n)
    (s t : ℂ) :
    (A + s • single i j 1 + t • single k l 1).det =
      A.det * ((1 + s * A⁻¹ j i) * (1 + t * A⁻¹ l k) - s * t * (A⁻¹ l i * A⁻¹ j k)) := by
  let U : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun r c => ![s * A⁻¹ r i, t * A⁻¹ r k] c
  let V : Matrix (Fin 2) (Fin n) ℂ :=
    Matrix.of fun p c => ![if j = c then (1 : ℂ) else 0, if l = c then (1 : ℂ) else 0] p
  have hUV : U * V = A⁻¹ * (s • single i j 1 + t • single k l 1) := by
    ext r c
    simp only [U, V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_add, Finset.sum_add_distrib]
    simp only [mul_ite, mul_zero, mul_one, ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> ring
  have h1 : A + s • single i j 1 + t • single k l 1 = A * (1 + U * V) := by
    rw [Matrix.mul_add, Matrix.mul_one, hUV, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA,
      Matrix.one_mul, add_assoc]
  have e00 : (V * U) 0 0 = s * A⁻¹ j i := by
    simp [U, V, Matrix.mul_apply]
  have e01 : (V * U) 0 1 = t * A⁻¹ j k := by
    simp [U, V, Matrix.mul_apply]
  have e10 : (V * U) 1 0 = s * A⁻¹ l i := by
    simp [U, V, Matrix.mul_apply]
  have e11 : (V * U) 1 1 = t * A⁻¹ l k := by
    simp [U, V, Matrix.mul_apply]
  rw [h1, det_mul, det_one_add_mul_comm, det_fin_two]
  simp only [Matrix.add_apply, e00, e01, e10, e11, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

theorem trace_nonneg_aux {n : ℕ} (a P : Matrix (Fin n) (Fin n) ℂ) (ha : a.PosSemidef) :
    0 ≤ (a * P * a * Pᴴ).trace := by
  open scoped MatrixOrder in
  have h0 : 0 ≤ a := Matrix.nonneg_iff_posSemidef.mpr ha
  open scoped MatrixOrder in
  obtain ⟨S, hS, hSS⟩ : ∃ S : Matrix (Fin n) (Fin n) ℂ, Sᴴ = S ∧ S * S = a :=
    ⟨CFC.sqrt a, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a h0⟩
  have key : (a * P * a * Pᴴ).trace = ((S * P * S) * (S * P * S)ᴴ).trace := by
    rw [← hSS]
    simp only [Matrix.conjTranspose_mul, hS, Matrix.mul_assoc]
    rw [← Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [key]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg

theorem slit_near {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (c : ℂ) :
    ∀ᶠ s in nhds (0 : ℂ), A.det * (1 + s * c) ∈ Complex.slitPlane := by
  have hd : A.det ∈ Complex.slitPlane := by
    have := hA.det_pos
    rw [Complex.pos_iff] at this
    rw [Complex.mem_slitPlane_iff]; exact Or.inl this.1
  have hc : ContinuousAt (fun s : ℂ => A.det * (1 + s * c)) 0 := by fun_prop
  have := hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using hd))
  exact this

theorem inner_deriv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) (i j k l : Fin n)
    (s : ℂ) (hs : A.det * (1 + s * A⁻¹ j i) ∈ Complex.slitPlane) :
    deriv (fun t : ℂ => F (A + s • single i j 1 + t • single k l 1)) 0 =
      ((1 + s * A⁻¹ j i) * A⁻¹ l k - s * (A⁻¹ l i * A⁻¹ j k)) / (1 + s * A⁻¹ j i) := by
  have hf : (fun t : ℂ => F (A + s • single i j 1 + t • single k l 1)) = fun t : ℂ =>
      Complex.log (A.det * ((1 + s * A⁻¹ j i) +
        t * ((1 + s * A⁻¹ j i) * A⁻¹ l k - s * (A⁻¹ l i * A⁻¹ j k)))) := by
    funext t
    simp only [F, det_two A hA]
    congr 2
    ring
  rw [hf]
  have h1 : HasDerivAt (fun t : ℂ => A.det * ((1 + s * A⁻¹ j i) +
        t * ((1 + s * A⁻¹ j i) * A⁻¹ l k - s * (A⁻¹ l i * A⁻¹ j k))))
      (A.det * ((1 + s * A⁻¹ j i) * A⁻¹ l k - s * (A⁻¹ l i * A⁻¹ j k))) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul_const
      ((1 + s * A⁻¹ j i) * A⁻¹ l k - s * (A⁻¹ l i * A⁻¹ j k))).const_add (1 + s * A⁻¹ j i)
    simpa using this.const_mul A.det
  have h2 := h1.clog (by simpa using hs)
  rw [h2.deriv]
  simp only [zero_mul, add_zero]
  rw [mul_div_mul_left _ _ hA.ne_zero]

theorem hess_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (i j k l : Fin n) :
    hess A i j k l = -(A⁻¹ l i * A⁻¹ j k) := by
  have hu : IsUnit A.det := hA.isUnit.map Matrix.detMonoidHom
  unfold hess
  have hev : (fun s : ℂ =>
      deriv (fun t : ℂ => F (A + s • single i j 1 + t • single k l 1)) 0) =ᶠ[nhds 0]
      fun s => ((1 + s * A⁻¹ j i) * A⁻¹ l k - s * (A⁻¹ l i * A⁻¹ j k)) / (1 + s * A⁻¹ j i) := by
    filter_upwards [slit_near A hA (A⁻¹ j i)] with s hs
    exact inner_deriv A hu i j k l s hs
  rw [hev.deriv_eq]
  have hN : HasDerivAt (fun s : ℂ => (1 + s * A⁻¹ j i) * A⁻¹ l k - s * (A⁻¹ l i * A⁻¹ j k))
      (A⁻¹ j i * A⁻¹ l k - A⁻¹ l i * A⁻¹ j k) 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).mul_const (A⁻¹ j i)).const_add 1).mul_const (A⁻¹ l k)
    have h' := (hasDerivAt_id (0 : ℂ)).mul_const (A⁻¹ l i * A⁻¹ j k)
    exact (h.sub h').congr_deriv (by ring)
  have hD : HasDerivAt (fun s : ℂ => 1 + s * A⁻¹ j i) (A⁻¹ j i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (A⁻¹ j i)).const_add 1
  have h3 : HasDerivAt
      (fun s : ℂ => ((1 + s * A⁻¹ j i) * A⁻¹ l k - s * (A⁻¹ l i * A⁻¹ j k)) / (1 + s * A⁻¹ j i))
      (((A⁻¹ j i * A⁻¹ l k - A⁻¹ l i * A⁻¹ j k) * (1 + 0 * A⁻¹ j i) -
        ((1 + 0 * A⁻¹ j i) * A⁻¹ l k - 0 * (A⁻¹ l i * A⁻¹ j k)) * A⁻¹ j i) /
        (1 + 0 * A⁻¹ j i) ^ 2) 0 := hN.div hD (by simp)
  rw [h3.deriv]
  simp only [zero_mul, add_zero, mul_one, sub_zero, one_pow, div_one]
  ring

theorem swap4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ l, ∑ k, ∑ j, ∑ i, f i j k l := by
  calc _ = ∑ i, ∑ j, ∑ l, ∑ k, f i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ j, ∑ k, f i j k l := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ k, ∑ j, f i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ i, ∑ j, f i j k l := Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ j, ∑ i, f i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm

theorem trace_expand {n : ℕ} (a P : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, a l i * a j k * P i j * star (P l k) = (a * P * a * Pᴴ).trace := by
  rw [swap4]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem solution_main : ∀ (n : ℕ) (A P : Matrix (Fin n) (Fin n) ℂ), A.PosDef →
      ∑ i, ∑ j, ∑ k, ∑ l, hess A i j k l * P i j * star (P l k) ≤ 0 := by
  intro n A P hA
  simp only [hess_eq A hA, neg_mul, Finset.sum_neg_distrib]
  rw [trace_expand, neg_nonpos]
  exact trace_nonneg_aux _ _ hA.inv.posSemidef

end OMA.P315063

theorem OMA.solution : type_of% @OMA.S_mo_315063.main :=
  OMA.P315063.solution_main
