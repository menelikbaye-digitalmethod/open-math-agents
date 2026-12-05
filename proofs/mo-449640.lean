import OMAStatements.S_mo_449640
import Mathlib

open Matrix Set OMA.S_mo_449640

private lemma det_entire {n : ℕ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hF : entireEntries F) : Differentiable ℂ (fun z => (F z).det) := by
  simp_rw [Matrix.det_apply']
  exact Differentiable.fun_sum fun σ _ =>
    Differentiable.mul (differentiable_const _) (Differentiable.fun_finsetProd fun i _ => hF (σ i) i)

private lemma det_bounded_of_bounded {n : ℕ} {F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hF : boundedEntries F) : Bornology.IsBounded (range (fun z => (F z).det)) := by
  obtain ⟨C, hC⟩ := hF
  let K : Set (Matrix (Fin n) (Fin n) ℂ) :=
    {M | ∀ i j, M i j ∈ Metric.closedBall 0 C}
  have hK : IsCompact K :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hd : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.det) := by
    simp_rw [Matrix.det_apply']
    fun_prop
  apply (hK.image hd).isBounded.subset
  rintro _ ⟨z, rfl⟩
  refine ⟨F z, ?_, rfl⟩
  simp [K, Metric.mem_closedBall, dist_zero_right, hC]

private lemma exp_not_bounded (a : ℝ) (ha : 0 < a) :
    ¬ Bornology.IsBounded (range (fun z : ℂ => Complex.exp ((a : ℂ) * z))) := by
  intro h
  have hd : Differentiable ℂ (fun z : ℂ => Complex.exp ((a : ℂ) * z)) := by fun_prop
  have he := hd.apply_eq_apply_of_bounded h 1 0
  have hn := congrArg norm he
  simp [Complex.norm_exp] at hn
  exact ha.ne' hn

theorem OMA.solution : type_of% @OMA.S_mo_449640.main := by
  constructor
  · intro n F G hF hG hB
    have hd : Differentiable ℂ (fun z => (F z * G z).det) := by
      simp only [det_mul]
      exact (det_entire hF).mul (det_entire hG)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (det_bounded_of_bounded hB)
    have hb : Bornology.IsBounded (range (fun z => (F z * G z).det)) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨z, rfl⟩
      have hz := hC _ (mem_range_self z)
      simpa [det_mul, det_conjTranspose, norm_mul] using hz
    exact ⟨_, fun z => hd.apply_eq_apply_of_bounded hb z 0⟩
  · let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun z => !![Complex.exp z, 0; 0, Complex.exp (-z)]
    let G : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun z => !![0, Complex.exp z; Complex.exp (-z), 0]
    have hF : entireEntries F := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [F]; fun_prop
    have hG : entireEntries G := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [G]; fun_prop
    have hFG (z : ℂ) :
        F z * G z = !![0, Complex.exp z * Complex.exp z;
          Complex.exp (-z) * Complex.exp (-z), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F, G, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨F, G, hF, hG, ⟨1, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro z i j
      fin_cases i <;> fin_cases j <;>
        simp [F, G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Complex.norm_exp, ← Real.exp_add]
    · intro z
      simp [F, G, Matrix.det_fin_two, Complex.exp_ne_zero]
    · rintro ⟨C, hC⟩
      apply exp_not_bounded 1 (by norm_num)
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨z, rfl⟩
      simpa [F] using hC z 0 0
    · rintro ⟨C, hC⟩
      apply exp_not_bounded 1 (by norm_num)
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨z, rfl⟩
      simpa [G] using hC z 0 1
    · rintro ⟨C, hC⟩
      apply exp_not_bounded 2 (by norm_num)
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨z, rfl⟩
      simpa [hFG, two_mul, Complex.exp_add] using hC z 0 1
