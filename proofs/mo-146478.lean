import OMAStatements.S_mo_146478

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def bVec (i : Fin 3) : E3 :=
  WithLp.toLp 2 fun j => if j = i then (9 : ℝ) else 1

private noncomputable def sPts : Fin 4 → E3
  | 0 => 0
  | 1 => bVec 0
  | 2 => bVec 1
  | 3 => bVec 2

private lemma bVec_linearIndependent : LinearIndependent ℝ bVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : E3 => v 0) hg
  have h1 := congrArg (fun v : E3 => v 1) hg
  have h2 := congrArg (fun v : E3 => v 2) hg
  simp [Fin.sum_univ_three, bVec] at h0 h1 h2
  intro i
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith
  · change g 2 = 0; linarith

private lemma sPts_affineIndependent : AffineIndependent ℝ sPts := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ sPts 0]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : (∑ i : {x : Fin 4 // x ≠ 0}, g i • (sPts i -ᵥ sPts 0)) =
      g ⟨1, by decide⟩ • bVec 0 + g ⟨2, by decide⟩ • bVec 1 + g ⟨3, by decide⟩ • bVec 2 := by
    have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨x, hx⟩
      fin_cases x
      · exact absurd rfl hx
      · simp
      · simp
      · simp
    rw [huniv]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, or_self, not_false_eq_true, Finset.sum_singleton,
      sPts, vsub_eq_sub, sub_zero]
    abel
  rw [hsum] at hg
  have h0 := congrArg (fun v : E3 => v 0) hg
  have h1 := congrArg (fun v : E3 => v 1) hg
  have h2 := congrArg (fun v : E3 => v 2) hg
  simp [bVec] at h0 h1 h2
  intro ⟨x, hx⟩
  fin_cases x
  · exact absurd rfl hx
  · change g ⟨1, by decide⟩ = 0; linarith
  · change g ⟨2, by decide⟩ = 0; linarith
  · change g ⟨3, by decide⟩ = 0; linarith

private noncomputable def sSimp : Affine.Simplex ℝ E3 3 :=
  ⟨sPts, sPts_affineIndependent⟩

private noncomputable def cc : E3 :=
  WithLp.toLp 2 fun _ => (83 / 22 : ℝ)

private lemma int_mul_pred_nonneg (m : ℤ) : 0 ≤ m * (m - 1) := by
  rcases le_or_gt m 0 with hm | hm
  · nlinarith
  · nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146478.main) := by
  intro hmain
  have hspan : affineSpan ℝ (Set.range sSimp.points) = ⊤ := by
    rw [sSimp.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp [E3]
  let R : ℝ := Real.sqrt (3 * (83 / 22 : ℝ) ^ 2)
  have hR_sq : R ^ 2 = 3 * (83 / 22 : ℝ) ^ 2 := Real.sq_sqrt (by norm_num)
  have hdist : ∀ i : Fin 4, dist (sSimp.points i) cc = R := by
    intro i
    have hsq : dist (sSimp.points i) cc ^ 2 = 3 * (83 / 22 : ℝ) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      fin_cases i <;>
        simp [sSimp, sPts, bVec, cc, Real.dist_eq] <;>
        norm_num
    rw [← Real.sqrt_sq dist_nonneg, hsq]
  have hcc : cc = sSimp.circumcenter :=
    sSimp.eq_circumcenter_of_dist_eq (by rw [hspan]; trivial) hdist
  have hR : R = sSimp.circumradius :=
    sSimp.eq_circumradius_of_dist_eq (by rw [hspan]; trivial) hdist
  have hdel : OMA.S_mo_146478.IsDelaunaySimplex bVec sSimp := by
    refine ⟨fun i => ?_, fun p hp hle => ?_⟩
    · fin_cases i
      · exact ⟨0, by simp [sSimp, sPts]⟩
      · exact ⟨fun j => if j = 0 then 1 else 0, by simp [sSimp, sPts]⟩
      · exact ⟨fun j => if j = 1 then 1 else 0, by simp [sSimp, sPts]⟩
      · exact ⟨fun j => if j = 2 then 1 else 0, by simp [sSimp, sPts]⟩
    · rcases hp with ⟨k, rfl⟩
      rw [← hcc, ← hR] at hle
      have hsq : dist (∑ j : Fin 3, (k j : ℝ) • bVec j) cc ^ 2 ≤ 3 * (83 / 22 : ℝ) ^ 2 := by
        rw [← hR_sq]
        exact pow_le_pow_left₀ dist_nonneg hle 2
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three] at hsq
      have hc0 : (∑ j : Fin 3, (k j : ℝ) • bVec j) 0 = (k 0 : ℝ) * 9 + (k 1 : ℝ) + (k 2 : ℝ) := by
        simp [Fin.sum_univ_three, bVec]
      have hc1 : (∑ j : Fin 3, (k j : ℝ) • bVec j) 1 = (k 0 : ℝ) + (k 1 : ℝ) * 9 + (k 2 : ℝ) := by
        simp [Fin.sum_univ_three, bVec]
      have hc2 : (∑ j : Fin 3, (k j : ℝ) • bVec j) 2 = (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) * 9 := by
        simp [Fin.sum_univ_three, bVec]
      rw [hc0, hc1, hc2] at hsq
      simp only [cc, PiLp.toLp_apply, Real.dist_eq, sq_abs] at hsq
      have hident :
          (((k 0 : ℝ) * 9 + (k 1 : ℝ) + (k 2 : ℝ) - 83 / 22) ^ 2 +
            ((k 0 : ℝ) + (k 1 : ℝ) * 9 + (k 2 : ℝ) - 83 / 22) ^ 2 +
            ((k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) * 9 - 83 / 22) ^ 2) -
          3 * (83 / 22 : ℝ) ^ 2 =
          ((64 * (k 0 * (k 0 - 1) + k 1 * (k 1 - 1) + k 2 * (k 2 - 1)) +
            19 * ((k 0 + k 1 + k 2) * (k 0 + k 1 + k 2 - 1)) : ℤ) : ℝ) := by
        push_cast
        ring
      have hint : 64 * (k 0 * (k 0 - 1) + k 1 * (k 1 - 1) + k 2 * (k 2 - 1)) +
          19 * ((k 0 + k 1 + k 2) * (k 0 + k 1 + k 2 - 1)) ≤ 0 := by
        have hreal : ((64 * (k 0 * (k 0 - 1) + k 1 * (k 1 - 1) + k 2 * (k 2 - 1)) +
            19 * ((k 0 + k 1 + k 2) * (k 0 + k 1 + k 2 - 1)) : ℤ) : ℝ) ≤ 0 := by
          linarith
        exact_mod_cast hreal
      have h0 := int_mul_pred_nonneg (k 0)
      have h1 := int_mul_pred_nonneg (k 1)
      have h2 := int_mul_pred_nonneg (k 2)
      have hs := int_mul_pred_nonneg (k 0 + k 1 + k 2)
      have hk0 : k 0 = 0 ∨ k 0 = 1 := (mul_eq_zero.mp (by nlinarith)).imp id sub_eq_zero.mp
      have hk1 : k 1 = 0 ∨ k 1 = 1 := (mul_eq_zero.mp (by nlinarith)).imp id sub_eq_zero.mp
      have hk2 : k 2 = 0 ∨ k 2 = 1 := (mul_eq_zero.mp (by nlinarith)).imp id sub_eq_zero.mp
      have hks : k 0 + k 1 + k 2 = 0 ∨ k 0 + k 1 + k 2 = 1 :=
        (mul_eq_zero.mp (by nlinarith)).imp id sub_eq_zero.mp
      rcases hk0 with e0 | e0 <;> rcases hk1 with e1 | e1 <;> rcases hk2 with e2 | e2
      · exact ⟨0, by simp [sSimp, sPts, Fin.sum_univ_three, e0, e1, e2]⟩
      · exact ⟨3, by simp [sSimp, sPts, Fin.sum_univ_three, e0, e1, e2]⟩
      · exact ⟨2, by simp [sSimp, sPts, Fin.sum_univ_three, e0, e1, e2]⟩
      · omega
      · exact ⟨1, by simp [sSimp, sPts, Fin.sum_univ_three, e0, e1, e2]⟩
      · omega
      · omega
      · omega
  have hmem := hmain 3 bVec bVec_linearIndependent sSimp hdel
  rw [← hcc] at hmem
  let H : Set E3 := {x | x 0 + x 1 + x 2 ≤ 11}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change x 0 + x 1 + x 2 ≤ 11 at hx
    change y 0 + y 1 + y 2 ≤ 11 at hy
    change (a • x + b • y) 0 + (a • x + b • y) 1 + (a • x + b • y) 2 ≤ 11
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx, hy]
  have hsub : Set.range sSimp.points ⊆ H := by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;>
      simp [H, sSimp, sPts, bVec] <;>
      norm_num
  have hcc_H : cc ∈ H := convexHull_min hsub hH_conv hmem
  simp only [H, cc, Set.mem_ofPred_eq] at hcc_H
  norm_num at hcc_H
