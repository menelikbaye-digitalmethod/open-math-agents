import OMAStatements.S_mo_282840
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

open Matrix
open OMA.S_mo_282840

namespace MatrixLogarithm

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

lemma splitPhase (x : ℝ) :
    ∃ k : ℤ, x = (phase x).arg + 2 * Real.pi * k := by
  refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
  rw [phase, Complex.arg_exp_mul_I, toIocMod]
  simp only [zsmul_eq_mul]
  ring

lemma joinPhase (z : ℂ) (hz : ‖z‖ = 1) (k : ℤ) :
    phase (z.arg + 2 * Real.pi * k) = z := by
  have hb : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  calc
    _ = Complex.exp ((z.arg : ℂ) * Complex.I) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨k, ?_⟩
      push_cast
      ring
    _ = z := hb

lemma expSpectrum {n : ℕ} (Q : Mat n) (hq : Q.conjTranspose * Q = 1) (x : Fin n → ℝ) :
    NormedSpace.exp (Complex.I • (Q * diagonal (fun j => (x j : ℂ)) * Q.conjTranspose)) =
      Q * diagonal (fun j => phase (x j)) * Q.conjTranspose := by
  have hunit : IsUnit Q := (isUnit_of_mul_isUnit_right (hq ▸ isUnit_one))
  rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul, ← Matrix.inv_eq_left_inv hq,
      Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal]
  congr 2
  congr 1
  funext j
  simp [phase, NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, mul_comm]

lemma diagNorm {n : ℕ} (Q U : Mat n) (z : Fin n → ℂ)
    (hq : Q.conjTranspose * Q = 1) (hu : U.conjTranspose * U = 1)
    (he : U = Q * diagonal z * Q.conjTranspose) (j : Fin n) : ‖z j‖ = 1 := by
  let V : unitary (Mat n) := ⟨Q, hq, mul_eq_one_comm.mp hq⟩
  let e := Unitary.conjStarAlgAut ℂ (Mat n) V
  have he' : U = e (diagonal z) := he
  have hD : star (diagonal z) * diagonal z = 1 := by
    apply e.injective
    change e (star (diagonal z) * diagonal z) = e 1
    rw [map_mul, map_star, ← he', map_one]
    exact hu
  change (diagonal z).conjTranspose * diagonal z = 1 at hD

  have h := congrArg (fun A : Mat n => ‖A j j‖) hD
  simp [Matrix.mul_apply, Matrix.diagonal_apply] at h
  nlinarith [norm_nonneg (z j)]

end MatrixLogarithm

open MatrixLogarithm

theorem OMA.solution : type_of% @OMA.S_mo_282840.main := by
  classical
  intro n m U g hu hg
  constructor
  · rintro ⟨c, hc⟩
    let A := ∑ j, (c j : ℂ) • g j
    have ha : A.IsHermitian := by
      change (∑ j, (c j : ℂ) • g j).conjTranspose = _
      simp [A, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (hg _).eq]
    let Q : Mat n := ha.eigenvectorUnitary
    let x := ha.eigenvalues
    have hq : Q.conjTranspose * Q = 1 := Unitary.coe_star_mul_self ha.eigenvectorUnitary
    have hs : A = Q * diagonal (fun j => (x j : ℂ)) * Q.conjTranspose := ha.spectral_theorem
    choose k hk using fun j => splitPhase (x j)
    refine ⟨Q, fun j => phase (x j), k, c, hq, ?_, ?_⟩
    · change NormedSpace.exp (Complex.I • A) = U at hc
      rw [← hc, hs, expSpectrum Q hq]
    · change A = _
      simpa only [← hk] using hs
  · rintro ⟨Q, z, k, c, hq, he, hs⟩
    refine ⟨c, ?_⟩
    rw [hs, expSpectrum Q hq]
    simpa only [joinPhase _ (diagNorm Q U z hq hu he _) _] using he.symm
