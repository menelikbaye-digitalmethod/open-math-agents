import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1

/-! Affine restriction bounds univariate degree by the original total degree. -/

open MvPolynomial
open scoped Polynomial

private theorem substitution_degree (f : MvPolynomial (Fin 2) ℝ) (g : Fin 2 → ℝ[X])
    (hg : ∀ i, (g i).natDegree ≤ 1) :
    (f.eval₂ Polynomial.C g).natDegree ≤ f.totalDegree := by
  classical
  change (eval₂Hom Polynomial.C g f).natDegree ≤ f.totalDegree
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  change ((monomial d (f.coeff d)).eval₂ Polynomial.C g).natDegree ≤ f.totalDegree
  rw [eval₂_monomial]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  calc
    (d.prod fun i e => g i ^ e).natDegree ≤ ∑ i ∈ d.support, ((g i) ^ (d i)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ d.sum (fun _ e => e) := by
      apply Finset.sum_le_sum
      intro i _
      simpa using Polynomial.natDegree_pow_le_of_le (d i) (hg i)
    _ ≤ f.totalDegree := le_totalDegree hd

private noncomputable def line_restriction (f : MvPolynomial (Fin 2) ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ[X] :=
  f.eval₂ Polynomial.C (fun i => Polynomial.C (y i - x i) * Polynomial.X + Polynomial.C (x i))

private theorem line_restriction_degree (f : MvPolynomial (Fin 2) ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : (line_restriction f x y).natDegree ≤ f.totalDegree := by
  unfold line_restriction
  apply substitution_degree
  intro i
  apply (Polynomial.natDegree_add_le _ _).trans
  refine max_le ?_ (by simp)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private theorem line_restriction_eval (f : MvPolynomial (Fin 2) ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (line_restriction f x y).eval t = eval (fun i => (AffineMap.lineMap x y t) i) f := by
  change (Polynomial.evalRingHom t) (f.eval₂ Polynomial.C _) = _
  rw [eval₂_comp_left]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext r
    simp
  rw [hC]
  have heq : (Polynomial.evalRingHom t) ∘
      (fun i : Fin 2 => Polynomial.C (y i - x i) * Polynomial.X + Polynomial.C (x i)) =
        fun i => (AffineMap.lineMap x y t) i := by
    funext i
    rw [AffineMap.lineMap_apply_module']
    simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  rfl

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2_H2_R1.H3 := by
  classical
  intro f hf x y _ p₁ p₂ p₃ p₄ hp₁ hp₂ hp₃ hp₄ h12 h13 h14 h23 h24 h34 e₁ e₂ e₃ e₄ q hq
  obtain ⟨t₁, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp₁
  obtain ⟨t₂, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp₂
  obtain ⟨t₃, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp₃
  obtain ⟨t₄, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp₄
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have different {a b : ℝ} (h : AffineMap.lineMap x y a ≠ AffineMap.lineMap x y b) : a ≠ b :=
    fun heq => h (congrArg (fun s : ℝ => AffineMap.lineMap x y s) heq)
  let roots : Finset ℝ := {t₁, t₂, t₃, t₄}
  have hcard : roots.card = 4 := by
    simp [roots, Finset.card_insert_of_notMem, different h12, different h13, different h14,
      different h23, different h24, different h34]
  have hz : line_restriction f x y = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ roots
    · intro r hr
      simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hr
      rw [line_restriction_eval]
      rcases hr with rfl | rfl | rfl | rfl
      · exact e₁
      · exact e₂
      · exact e₃
      · exact e₄
    · rw [hcard]
      exact ((line_restriction_degree f x y).trans hf).trans_lt (by decide : 3 < 4)
  rw [← line_restriction_eval, hz, Polynomial.eval_zero]
