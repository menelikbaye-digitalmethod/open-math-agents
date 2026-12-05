-- Credit: @zhibuzhibu
import OMAStatements.S_mo_278600

namespace OMA.Work

open OMA.S_mo_278600
open TrivSqZeroExt

noncomputable section

lemma chern_coeff (k l : ℤ) : (totalChernPoly k l).coeff 2 = k * l := by
  have h : totalChernPoly k l =
      1 + Polynomial.C (k + l) * Polynomial.X +
        Polynomial.C (k * l) * Polynomial.X ^ 2 := by
    unfold totalChernPoly lineBundleChernPoly
    simp only [map_add, map_mul]
    ring
  rw [h]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one]
  norm_num

lemma euler_formula (n : ℕ) (k l : ℤ) :
    eulerClass n k l = (k * l) • hyperplaneClass n ^ 2 := by
  unfold eulerClass
  rw [chern_coeff]

def canonicalMap (n : ℕ) (k l : ℤ) : E4Page n →+ E4Page n where
  toFun x := inl (eulerClass n k l * x.snd)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

def canonicalDifferential (n : ℕ) (k l : ℤ) : SerreDifferential n k l where
  toAddMonoidHom := canonicalMap n k l
  leibniz x y := by
    apply TrivSqZeroExt.ext <;>
      simp [canonicalMap, signGrad, smul_eq_mul] <;> ring
  map_base a := by simp [canonicalMap]
  transgression := by simp [canonicalMap]

lemma differential_inr {n : ℕ} {k l : ℤ} (d : SerreDifferential n k l)
    (b : CohomologyCP n) :
    d.toAddMonoidHom (inr b) = inl (eulerClass n k l * b) := by
  have hi : (inl b : E4Page n) * inr 1 = inr b := by
    rw [inl_mul_inr, smul_eq_mul, mul_one]
  have hs : signGrad (inl b : E4Page n) = inl b := by
    simp only [signGrad, fst_inl, snd_inl, inr_zero, sub_zero]
  have hd := d.leibniz (inl b) (inr 1)
  rw [hi, d.map_base, zero_mul, zero_add, hs, d.transgression,
    ← inl_mul] at hd
  simpa only [mul_comm] using hd

lemma differential_formula {n : ℕ} {k l : ℤ} (d : SerreDifferential n k l)
    (x : E4Page n) :
    d.toAddMonoidHom x = inl (eulerClass n k l * x.snd) := by
  calc
    d.toAddMonoidHom x = d.toAddMonoidHom (inl x.fst + inr x.snd) := by
      rw [inl_fst_add_inr_snd_eq]
    _ = inl (eulerClass n k l * x.snd) := by
      rw [map_add, d.map_base, zero_add, differential_inr]

lemma hyperplane_high (n r : ℕ) (hr : n < r) : hyperplaneClass n ^ r = 0 := by
  rw [hyperplaneClass, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact pow_dvd_pow _ (by omega)

lemma scalar_hyperplane_zero_iff (n r : ℕ) (hr : r ≤ n) (a : ℤ) :
    a • hyperplaneClass n ^ r = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hm : a • (Polynomial.X : Polynomial ℤ) ^ r ∈
        Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)} := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_zsmul, map_pow, hyperplaneClass] using h
    have hc := Polynomial.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hm)
      r (by omega)
    simpa [Polynomial.coeff_smul] using hc
  · rintro rfl
    simp

lemma differential_power {n : ℕ} {k l : ℤ} (d : SerreDifferential n k l)
    (j : ℕ) :
    d.toAddMonoidHom (inr (hyperplaneClass n ^ j)) =
      inl ((k * l) • hyperplaneClass n ^ (j + 2)) := by
  rw [differential_inr, euler_formula]
  congr 1
  rw [smul_mul_assoc, ← pow_add]
  simp only [Nat.add_comm 2 j]

lemma differential_scalar_power {n : ℕ} {k l : ℤ}
    (d : SerreDifferential n k l) (j : ℕ) (c : ℤ) :
    d.toAddMonoidHom (inr (c • hyperplaneClass n ^ j)) =
      inl ((c * (k * l)) • hyperplaneClass n ^ (j + 2)) := by
  rw [inr_smul, map_zsmul, differential_power, ← inl_smul, smul_smul]

end

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_278600.main := by
  intro n k l
  refine ⟨⟨OMA.Work.canonicalDifferential n k l⟩, ?_⟩
  intro d
  refine ⟨?_, OMA.Work.differential_power d, ?_, ?_⟩
  · intro x
    rw [OMA.Work.differential_formula d x, d.map_base]
  · intro j hj
    rw [OMA.Work.differential_power, OMA.Work.hyperplane_high n (j + 2) hj]
    simp
  · intro j hj c
    rw [OMA.Work.differential_scalar_power]
    constructor
    · intro h
      have hc := congrArg TrivSqZeroExt.fst h
      have hz : (c * (k * l)) • OMA.S_mo_278600.hyperplaneClass n ^ (j + 2) = 0 := by
        simpa only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero] using hc
      exact (OMA.Work.scalar_hyperplane_zero_iff n (j + 2) hj _).mp hz
    · intro h
      simp [h]
