import OMAStatements.S_mo_495001
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic

/-! A negative answer to MathOverflow 495001, as stated for matrices with all
entries units (not the stronger and classical hypothesis of invertible A).
Source: https://mathoverflow.net/questions/495001/congruence-diagonalization-of-symmetric-matrix-over-local-ring
Credit: Serge the Toaster (question). -/

namespace AstraMo495001

open Matrix

private abbrev R := TrivSqZeroExt ℚ (ℚ × ℚ)
private abbrev M := Matrix (Fin 3) (Fin 3) R

private def eps : R := ⟨0, (1, 0)⟩
private def eta : R := ⟨0, (0, 1)⟩

private def A : M :=
  !![1, 1, 1; 1, 1+eps, 1+eta; 1, 1+eta, 1]

private theorem local_R : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    by_cases h : x.fst = 0
    · right
      apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      simp [h]
    · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h))

private theorem unit_A (i j : Fin 3) : IsUnit (A i j) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  have h : (A i j).fst = 1 := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact add_zero (1 : ℚ)
  rw [h]
  exact isUnit_one

private theorem symm_A : Aᵀ = A := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private def rowSum (P : M) (i : Fin 3) := P i 0 + P i 1 + P i 2

private theorem congruence_entry (P : M) (i j : Fin 3) :
    (P * A * Pᵀ) i j = rowSum P i * rowSum P j +
      (P i 1 * P j 1)*eps + (P i 1 * P j 2 + P i 2 * P j 1)*eta := by
  simp [mul_apply, Fin.sum_univ_three, transpose_apply, A, rowSum]
  ring

private theorem mul_zero_of_zero_fst {x y : R} (hx : x.fst = 0) (hy : y.fst = 0) :
    x*y = 0 := by
  ext <;> simp [hx, hy]

private theorem mul_eps (x : R) : x*eps = ⟨0,(x.fst,0)⟩ := by
  apply TrivSqZeroExt.ext
  · change x.fst*0 = 0
    simp
  · change x.fst • ((1,0) : ℚ × ℚ) + (MulOpposite.op (0:ℚ)) • x.snd = (x.fst,0)
    ext <;> simp [smul_eq_mul]

private theorem mul_eta (x : R) : x*eta = ⟨0,(0,x.fst)⟩ := by
  apply TrivSqZeroExt.ext
  · change x.fst*0 = 0
    simp
  · change x.fst • ((0,1) : ℚ × ℚ) + (MulOpposite.op (0:ℚ)) • x.snd = (0,x.fst)
    ext <;> simp [smul_eq_mul]

private theorem congruence_obstruction (P : M) (hP : IsUnit P)
    (h : ∀ i j : Fin 3, i ≠ j → (P * A * Pᵀ) i j = 0) : False := by
  let a (i : Fin 3) := (rowSum P i).fst
  let b (i : Fin 3) := (P i 1).fst
  let c (i : Fin 3) := (P i 2).fst
  let C : Matrix (Fin 3) (Fin 3) ℚ := of fun i => ![a i, b i, c i]
  let π := (TrivSqZeroExt.fstHom ℚ ℚ (ℚ × ℚ)).toRingHom
  have heq : C.det = π P.det := by
    rw [RingHom.map_det, det_fin_three, det_fin_three]
    simp [C, a, b, c, rowSum, π]
    ring
  have hdet : C.det ≠ 0 := by
    rw [heq]
    exact (RingHom.isUnit_map π ((isUnit_iff_isUnit_det P).mp hP)).ne_zero
  have hscalar (i j : Fin 3) (hij : i ≠ j) : a i * a j = 0 := by
    have h₁ := congrArg π (h i j hij)
    rw [congruence_entry] at h₁
    simp only [map_add, map_mul, map_zero] at h₁
    have he : π eps = 0 := rfl
    have ht : π eta = 0 := rfl
    have hπ (x : R) : π x = x.fst := rfl
    simpa only [he, ht, mul_zero, add_zero, hπ, a] using h₁
  have hminor (i j : Fin 3) (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0) :
      b i*c j - c i*b j = 0 := by
    have h₁ := h i j hij
    rw [congruence_entry, mul_zero_of_zero_fst hi hj, zero_add] at h₁
    rw [mul_eps, mul_eta] at h₁
    have h₂ := congrArg (fun t : R => t.snd.1) h₁
    have h₃ := congrArg (fun t : R => t.snd.2) h₁
    change b i*b j + 0 = 0 at h₂
    change 0 + (b i*c j + c i*b j) = 0 at h₃
    rw [add_zero] at h₂
    rw [zero_add] at h₃
    rcases mul_eq_zero.mp h₂ with hb | hb
    · simpa [hb] using h₃
    · simpa [hb] using h₃
  apply hdet
  rw [det_fin_three]
  change a 0*b 1*c 2-a 0*c 1*b 2-b 0*a 1*c 2+b 0*c 1*a 2+
      c 0*a 1*b 2-c 0*b 1*a 2=0
  by_cases h0 : a 0 = 0
  · by_cases h1 : a 1 = 0
    · have hm := hminor 0 1 (by decide) h0 h1
      rw [h0, h1]
      linear_combination a 2 * hm
    · have h2 := (mul_eq_zero.mp (hscalar 1 2 (by decide))).resolve_left h1
      have hm := hminor 0 2 (by decide) h0 h2
      rw [h0, h2]
      linear_combination -a 1 * hm
  · have h1 := (mul_eq_zero.mp (hscalar 0 1 (by decide))).resolve_left h0
    have h2 := (mul_eq_zero.mp (hscalar 0 2 (by decide))).resolve_left h0
    have hm := hminor 1 2 (by decide) h1 h2
    rw [h1, h2]
    linear_combination a 0 * hm

/-- A commutative local ring with two invertible and a symmetric three by
three matrix of units for which no invertible congruence is diagonal. -/
theorem main :
    ∃ (S : Type) (cr : CommRing S),
      letI := cr
      IsLocalRing S ∧ IsUnit (2 : S) ∧
      ∃ A : Matrix (Fin 3) (Fin 3) S,
        Aᵀ = A ∧ (∀ i j, IsUnit (A i j)) ∧
        ¬ ∃ P : Matrix (Fin 3) (Fin 3) S, IsUnit P ∧
          ∀ i j : Fin 3, i ≠ j → (P * A * Pᵀ) i j = 0 := by
  refine ⟨R, inferInstance, local_R, ?_, A, symm_A, unit_A, ?_⟩
  · apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (2 : ℚ)
    norm_num
  · rintro ⟨P, hP, h⟩
    exact congruence_obstruction P hP h

end AstraMo495001

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495001.main) := by
  intro h
  obtain ⟨R, cr, hlocal, htwo, A, hsymm, hunits, hnon⟩ := AstraMo495001.main
  exact hnon (@h R cr hlocal htwo 3 A hsymm hunits)
