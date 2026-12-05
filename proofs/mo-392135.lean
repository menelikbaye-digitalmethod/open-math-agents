import OMAStatements.S_mo_392135
import Mathlib

open OMA.S_mo_392135

private theorem mul_period (a d : RMat) (t : ℂ) : period t (a * d) = act a (period t d) := by
  funext i
  simp [period, act, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem period_inj (t : ℂ) (ht : t.im ≠ 0) : Function.Injective (period t) := by
  intro a d h
  ext i j
  have hi := congrFun h i
  have him := congrArg Complex.im hi
  have hre := congrArg Complex.re hi
  simp [period, Complex.add_im, Complex.mul_im] at him
  have h0 := him.resolve_right ht
  simp [period, Complex.add_re, Complex.mul_re, h0] at hre
  fin_cases j
  · exact h0
  · exact hre

private theorem commute_scalar (O : Subring RMat)
    (hspan : Submodule.span ℝ (O : Set RMat) = ⊤) (F : CVec ≃ₗ[ℂ] CVec)
    (hcomm : ∀ a ∈ O, ∀ v, F (act a v) = act a (F v)) :
    ∃ k : ℂ, ∀ v i, F v i = k * v i := by
  have commute_all : ∀ a : RMat, ∀ v, F (act a v) = act a (F v) := by
    intro a
    have ha : a ∈ Submodule.span ℝ (O : Set RMat) := by rw [hspan]; trivial
    induction ha using Submodule.span_induction with
    | mem a ha => exact hcomm a ha
    | zero =>
      have hzero (v : CVec) : act (0 : RMat) v = 0 := by
        funext i
        simp [act, Matrix.zero_apply]
      intro v
      rw [hzero, hzero, map_zero]
    | add a d ha hd ia id =>
      intro v
      have hadd (v : CVec) : act (a + d) v = act a v + act d v := by
        funext i
        simp only [act, Pi.add_apply, Matrix.add_apply, Complex.ofReal_add, add_mul]
        ring
      rw [hadd, map_add, ia, id, hadd]
    | smul r a ha ia =>
      intro v
      have hs (v : CVec) : act (r • a) v = (r : ℂ) • act a v := by
        funext i
        simp only [act, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        ring
      rw [hs, map_smul, ia, hs]
  let e : CVec := ![0, 1]
  refine ⟨F e 1, ?_⟩
  intro v i
  let a : RMat := fun j l => if j = 1 ∧ l = i then 1 else 0
  have hv : act a v = v i • e := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [a, act, e]
  have hh := congrFun (commute_all a v) 1
  rw [hv, map_smul] at hh
  fin_cases i <;> simpa [a, act, mul_comm] using hh.symm

private theorem period_cross (w : ℂ) (b : RMat) :
    (period w b 0 * star (period w b 1)).im = b.det * w.im := by
  simp [period, Matrix.det_fin_two, Complex.mul_im, Complex.mul_re, Complex.add_im,
    Complex.add_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem denom_ne (w : ℂ) (hw : w.im ≠ 0) (b : RMat) (hb : b.det = 1) :
    period w b 1 ≠ 0 := by
  intro h
  have h' := period_cross w b
  rw [h, hb] at h'
  simp at h'
  exact hw h'.symm

private theorem period_one (z : ℂ) : period z 1 = ![z, 1] := by
  funext i
  fin_cases i
  · change period z 1 0 = z
    simp [period]
  · change period z 1 1 = 1
    simp [period]

private theorem adj_mem (O : Subring RMat)
    (hint : ∀ a ∈ O, ∃ n : ℤ, a.det = (n : ℝ)) (b : RMat) (hb : b ∈ O)
    (hdet : b.det = 1) : ∃ c ∈ O, b * c = 1 ∧ c * b = 1 := by
  obtain ⟨m, hm⟩ := hint (1 + b) (O.add_mem O.one_mem hb)
  have hn : b 0 0 + b 1 1 = ((m - 2 : ℤ) : ℝ) := by
    push_cast
    simp [Matrix.det_fin_two, Matrix.add_apply] at hm hdet
    linarith [hm, hdet]
  have he : b.adjugate = ((m - 2 : ℤ) : RMat) - b := by
    ext i j
    rw [Matrix.adjugate_fin_two, Matrix.sub_apply, Matrix.intCast_apply]
    fin_cases i <;> fin_cases j <;> simp [← hn]
  refine ⟨b.adjugate, he ▸ O.sub_mem (intCast_mem O _) hb, ?_, ?_⟩
  · rw [Matrix.mul_adjugate, hdet, one_smul]
  · rw [Matrix.adjugate_mul, hdet, one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_392135.main := by
  intro O hspan hint hneg
  have classification (z w : ℂ) (_hz : z.im ≠ 0) (hw : w.im ≠ 0) :
      QMIsomorphic O z w ↔ ∃ b ∈ O, b.det = 1 ∧ z = period w b 0 / period w b 1 := by
    constructor
    · rintro ⟨F, hF, hG, hcomm⟩
      obtain ⟨b, hb, hbF⟩ := hF (Set.mem_image_of_mem (period z) O.one_mem)
      obtain ⟨c, hc, hcF⟩ := hG (Set.mem_image_of_mem (period w) O.one_mem)
      have hcb : c * b = 1 := by
        apply period_inj w hw
        calc
          period w (c * b) = act c (period w b) := mul_period _ _ _
          _ = F (act c (period z 1)) := by rw [hbF, hcomm c hc]
          _ = F (period z c) := by rw [← mul_period, mul_one]
          _ = period w 1 := by rw [hcF, F.apply_symm_apply]
      obtain ⟨n, hn⟩ := hint b hb
      obtain ⟨m, hm⟩ := hint c hc
      have hd := congrArg Matrix.det hcb
      rw [Matrix.det_mul, Matrix.det_one, hm, hn] at hd
      have hmn : m * n = 1 := by exact_mod_cast hd
      have hdet : b.det = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm m n ▸ hmn) with h | h
        · simp [hn, h]
        · exact (hneg b hb (by simp [hn, h])).elim
      obtain ⟨k, hk⟩ := commute_scalar O hspan F hcomm
      have h0 := congrFun hbF 0
      have h1 := congrFun hbF 1
      rw [hk, period_one] at h0 h1
      simp at h0 h1
      refine ⟨b, hb, hdet, (eq_div_iff (denom_ne w hw b hdet)).2 ?_⟩
      rw [h0, h1, mul_comm]
    · rintro ⟨b, hb, hdet, hfrac⟩
      obtain ⟨c, hc, hbc, hcb⟩ := adj_mem O hint b hb hdet
      let k := period w b 1
      have hk : k ≠ 0 := denom_ne w hw b hdet
      let F := LinearEquiv.smulOfNeZero ℂ CVec k hk
      have hFunit : F (period z 1) = period w b := by
        funext i
        simp only [F, LinearEquiv.smulOfNeZero_apply, period_one, Pi.smul_apply, smul_eq_mul]
        fin_cases i
        · change k * z = period w b 0
          rw [mul_comm]
          exact (eq_div_iff hk).1 hfrac
        · change k * 1 = k
          simp
      have hcomm (a : RMat) (v : CVec) : F (act a v) = act a (F v) := by
        funext i
        simp only [F, LinearEquiv.smulOfNeZero_apply, act, Pi.smul_apply, smul_eq_mul]
        ring
      have hmap (d : RMat) : F (period z d) = period w (d * b) := by
        rw [mul_period, ← hFunit, ← hcomm, ← mul_period, mul_one]
      refine ⟨F, ?_, ?_, fun a _ v => hcomm a v⟩
      · rintro _ ⟨d, hd, rfl⟩
        exact ⟨d * b, O.mul_mem hd hb, (hmap d).symm⟩
      · rintro _ ⟨d, hd, rfl⟩
        refine ⟨d * c, O.mul_mem hd hc, F.injective ?_⟩
        rw [hmap, mul_assoc, hcb, mul_one, F.apply_symm_apply]
  refine ⟨classification, ?_⟩
  intro z w hz hw h
  obtain ⟨b, hb, hdet, hf⟩ := (classification z w hz.ne hw.ne').1 h
  have hcross := period_cross w b
  rw [hdet, one_mul] at hcross
  have hpos : 0 < Complex.normSq (period w b 1) := Complex.normSq_pos.mpr (denom_ne w hw.ne' b hdet)
  have heq : z.im = w.im / Complex.normSq (period w b 1) := by
    conv_lhs => rw [hf]
    rw [Complex.div_im, ← sub_div, ← hcross]
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  exact (not_lt_of_gt (heq.symm ▸ div_pos hw hpos)) hz
