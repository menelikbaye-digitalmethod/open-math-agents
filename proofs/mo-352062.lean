import OMAStatements.S_mo_352062
import Mathlib
open OMA.S_mo_352062 Matrix
open scoped Matrix.Norms.Elementwise

private theorem row_ne (g : G) : m g 1 0 ≠ 0 ∨ m g 1 1 ≠ 0 := by
  by_contra! h
  have he := congrArg (fun M : Mat => M 1 1) g.val.val_inv
  change (m g * g.val.inv) 1 1 = (1 : Mat) 1 1 at he
  simp [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2] at he

private theorem factor (b : G) (hb : B b) : (↑‖m b 0 0‖ : ℂ) * chi (m b 0 0) = 1 := by
  have he := congrArg (fun M : Mat => M 0 1) b.property
  change ((m b).conjTranspose * H * m b) 0 1 = H 0 1 at he
  change m b 1 0 = 0 at hb
  have ha : m b 0 0 ≠ 0 := by
    intro hz
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hb, hz] at he
  unfold chi
  exact mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr ha)

private noncomputable def q (a : Mat) : ℝ := ‖a 1 0‖ ^ 2 + ‖a 1 1‖ ^ 2
private theorem qne (g : G) : q (m g) ≠ 0 := by
  rcases row_ne g with h | h <;> unfold q <;> have hh := sq_pos_of_pos (norm_pos_iff.mpr h) <;> nlinarith [sq_nonneg ‖m g 1 0‖, sq_nonneg ‖m g 1 1‖]

private noncomputable def F (a : Mat) : ℂ := ↑(‖a 1 0‖ ^ 2 / q a : ℝ)

private theorem smooth_sq (i j : Fin 2) : ContDiff ℝ ⊤ (fun a : Mat => ‖a i j‖ ^ 2) := by
  have hh : ContDiff ℝ ⊤ (fun a : Mat => a i j) := (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
  simp only [Complex.sq_norm, Complex.normSq_apply]
  have hr := Complex.reCLM.contDiff.comp hh
  have hi := Complex.imCLM.contDiff.comp hh
  exact (hr.mul hr).add (hi.mul hi)

private theorem findind : InInd (F ∘ m) := by
  constructor
  · intro b hb g
    rw [factor b hb, one_mul]
    change m b 1 0 = 0 at hb
    have hr (j : Fin 2) : m (b * g) 1 j = m b 1 1 * m g 1 j := by
      change (m b * m g) 1 j = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
    have hd : m b 1 1 ≠ 0 := (row_ne b).resolve_left (not_not_intro hb)
    change F (m (b * g)) = F (m g)
    unfold F q
    simp only [hr, norm_mul, mul_pow]
    congr 1
    rw [← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))]
  · intro g
    refine ⟨F, ?_, Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩
    have hq : ContDiff ℝ ⊤ q := (smooth_sq 1 0).add (smooth_sq 1 1)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp (m g) ((smooth_sq 1 0).contDiffAt.div hq.contDiffAt (qne g))

private noncomputable def e : G := ⟨1, by simp⟩
private theorem HH : H * H = (1 : Mat) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
private noncomputable def w : G := ⟨Units.mkOfMulEqOne H H HH, by
  change (H.conjTranspose * H) * H = H
  have hs : H.conjTranspose = H := by ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  rw [hs, HH, one_mul]⟩

theorem OMA.solution : type_of% @OMA.S_mo_352062.main := by
  refine ⟨?_, ?_⟩
  · intro i j ε
    refine ⟨Units.mk0 (2 : ℂ) (by norm_num), ?_⟩
    cases ε <;> norm_num [chi, Complex.norm_ofNat]
  let W : Submodule ℂ (G → ℂ) := {
    carrier := {f | ∀ g h, f g = f h}
    zero_mem' := by simp
    add_mem' := by intro f k hf hk g h; change f g + k g = f h + k h; rw [hf g h, hk g h]
    smul_mem' := by intro c f hf g h; change c * f g = c * f h; rw [hf g h] }
  refine ⟨W, ?_, ?_, ?_, F ∘ m, findind, ?_⟩
  · intro he
    have hm : (fun _ : G => (1 : ℂ)) ∈ W := fun _ _ => rfl
    rw [he, Submodule.mem_bot] at hm
    have := congrFun hm e
    simp at this
  · intro f hf
    change ∀ g h : G, f g = f h at hf
    refine ⟨?_, ?_⟩
    · intro b hb g; rw [factor b hb, one_mul]; exact hf _ _
    · intro g
      exact ⟨fun _ => f g, contDiffAt_const, Set.univ, isOpen_univ, Set.mem_univ _, fun h _ => hf h g⟩
  · intro f hf g a b
    exact hf (a * g) (b * g)
  · intro hf
    have he := hf e w
    change F (1 : Mat) = F H at he
    norm_num [F, q, H, Matrix.one_apply] at he
