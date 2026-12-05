import OMAStatements.S_arxiv_2509_06715
import Mathlib

/-!
# Disproof of Conjecture 1.1 of arXiv 2509.06715

Take `n = 4`, the positive (hence primitive) stochastic matrix
`W = (1/40) [37 1 1 1; 1 1 1 37; 1 1 1 37; 37 1 1 1]`, which is not symmetric, and the orthogonal
projection `B = (1/3) [1 1 1 0; 1 1 1 0; 1 1 1 0; 0 0 0 3]`, so `B e = e` and `ϱ(B) = 1`. The
left Perron vector is `π = (176, 5, 5, 14) / 200`. At `t = 9/5 < 2` the vector
`x = (28, -19, -19, 28)` satisfies `P(t) x = (27/25) x`, so `ϱ(P(t)) ≥ 27/25 > 1`.

The example and the outline of this argument follow the kernel-checked refutation
`D5/S3/Quantum/Matrix/BanerjeeChaudhuryStabilityRefutation` in the repository
the-omega-institute/trureturing (Copyright the Omega Institute contributors, Apache-2.0),
used under Apache-2.0 and adapted to this statement.
-/

noncomputable section

namespace OMA.P_arxiv_2509_06715

open Matrix
open scoped BigOperators ENNReal NNReal Matrix.Norms.Operator
open OMA.S_arxiv_2509_06715 (rho P R)

theorem eigenpair_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ℂ) (x : ι → ℂ) (hx : x ≠ 0) (he : A *ᵥ x = r • x) :
    r ∈ spectrum ℂ A := by
  rw [← Matrix.spectrum_toLin']
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    (f := Matrix.toLin' A) ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩).mem_spectrum

/-- The spectral radius as an extended real. -/
abbrev radius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (M.map (algebraMap ℝ ℂ))

/-- The source hypotheses, bundled. -/
def Admissible {n : ℕ} (W B : Matrix (Fin n) (Fin n) ℝ) (pi : Fin n → ℝ) : Prop :=
  ¬ W.IsSymm ∧ W ∈ rowStochastic ℝ (Fin n) ∧ W.IsPrimitive ∧
  B ≠ 0 ∧ B.IsSymm ∧ B.PosSemidef ∧
  (∀ i, 0 < pi i) ∧ (∑ i, pi i) = 1 ∧ pi ᵥ* W = pi ∧
  (∀ i, (B *ᵥ 1) i ≤ rho B) ∧ 0 < dotProduct pi (B *ᵥ 1)

set_option maxHeartbeats 2000000 in
theorem radius_max {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)),
      rho A = ‖z‖ ∧ radius A = ENNReal.ofReal ‖z‖ ∧
      ∀ w ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖w‖ ≤ ‖z‖ := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional
    (𝕜 := ℂ) (A.map (algebraMap ℝ ℂ))
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hs
  have hr : radius A = (‖z‖₊ : ℝ≥0∞) := he.symm
  refine ⟨z, hz, ?_, ?_, ?_⟩
  · show (radius A).toReal = ‖z‖
    rw [hr]
    simp
  · exact hr.trans (ENNReal.ofReal_coe_nnreal (p := ‖z‖₊)).symm
  · intro w hw
    have hle : (‖w‖₊ : ℝ≥0∞) ≤ radius A := by
      unfold radius
      unfold spectralRadius
      exact le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ
        (A.map (algebraMap ℝ ℂ))) => (‖w‖₊ : ℝ≥0∞)) w hw
    rw [hr] at hle
    exact_mod_cast hle

theorem norm_le_rho {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : ‖z‖ ≤ rho A := by
  obtain ⟨w, _, hr, _, hb⟩ := radius_max hn A
  rw [hr]
  exact hb z hz

def W : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 40 : ℝ) • !![37, 1, 1, 1; 1, 1, 1, 37; 1, 1, 1, 37; 37, 1, 1, 1]

def B : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 3 : ℝ) • !![1, 1, 1, 0; 1, 1, 1, 0; 1, 1, 1, 0; 0, 0, 0, 3]

def pi : Fin 4 → ℝ := ![176 / 200, 5 / 200, 5 / 200, 14 / 200]

def x : Fin 4 → ℂ := ![28, -19, -19, 28]

theorem B_idempotent : IsIdempotentElem (B.map (algebraMap ℝ ℂ)) := by
  change B.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) = B.map (algebraMap ℝ ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.map_apply]

theorem B_one : B *ᵥ (1 : Fin 4 → ℝ) = 1 := by
  ext i
  fin_cases i <;> norm_num [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem B_radius : rho B = 1 := by
  have he : B.map (algebraMap ℝ ℂ) *ᵥ (1 : Fin 4 → ℂ) = (1 : ℂ) • 1 := by
    ext i
    fin_cases i <;> norm_num [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hz : (1 : Fin 4 → ℂ) ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num at this
  have hmem := eigenpair_mem_spectrum
    _ 1 1 hz he
  have hlo := norm_le_rho (by norm_num) B hmem
  obtain ⟨z, hz, hr, _, _⟩ := radius_max (by norm_num) B
  have hs := B_idempotent.spectrum_subset ℂ hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl <;> norm_num at hr hlo ⊢ <;> linarith

theorem admissible : Admissible W B pi := by
  have hpos : ∀ i j, 0 < W i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hsym : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.transpose_apply]
  have hgram : Bᴴ * B = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  refine ⟨?_, ?_, ⟨fun i j => (hpos i j).le, 1, by norm_num, by simpa using hpos⟩,
    ?_, hsym, hgram ▸ Matrix.posSemidef_conjTranspose_mul_self B, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hh := congrFun (congrFun h 0) 3
    simp [W, Matrix.transpose_apply] at hh
  · rw [Matrix.mem_rowStochastic]
    refine ⟨fun i j => (hpos i j).le, ?_⟩
    ext i
    fin_cases i <;> norm_num [W, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro h
    have hh := congrFun (congrFun h 0) 0
    norm_num [B] at hh
  · intro i
    fin_cases i <;> norm_num [pi]
  · norm_num [pi, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> norm_num [pi, W, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  · intro i
    rw [B_one, B_radius]
    norm_num
  · rw [B_one]
    norm_num [pi, dotProduct, Fin.sum_univ_succ]

theorem unstable_eigenpair : x ≠ 0 ∧
    (P W B (9 / 5)).map (algebraMap ℝ ℂ) *ᵥ x = (27 / 25 : ℂ) • x := by
  constructor
  · intro h
    have hh := congrFun h 0
    norm_num [x] at hh
  · ext i
    fin_cases i <;>
      norm_num [P, W, B, x, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.map_apply, Matrix.one_apply, smul_eq_mul] <;>
      norm_num [Fin.ext_iff]

end OMA.P_arxiv_2509_06715

open OMA.P_arxiv_2509_06715 OMA.S_arxiv_2509_06715 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_06715.main) := by
  intro h
  have ha := admissible
  obtain ⟨hns, hst, hprim, hB0, -, hpsd, hpos, hsum, hperron, hbe, hpb⟩ := ha
  have hb := h 4 (by norm_num) W B pi hns hst hprim hB0 hpsd hpos hsum hperron hbe hpb
    (9 / 5) (by norm_num) (by rw [B_radius]; norm_num)
  obtain ⟨hx, he⟩ := unstable_eigenpair
  have hz := eigenpair_mem_spectrum _ (27 / 25) x hx he
  have hlo := norm_le_rho (by norm_num) (P W B (9 / 5)) hz
  have hlt := hb.1
  norm_num [norm_div] at hlo
  linarith
