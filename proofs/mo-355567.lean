import OMAStatements.S_mo_355567

open OMA.S_mo_355567 NormedSpace
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_355567.main := by
  intro X Y _ _ _ _ f iso onto
  classical
  let F (x : X) := if h : x=0 then (0:Y) else ‖x‖ • (f ⟨normalize x,norm_normalize h⟩).val
  have scale (u : Sphere X) {r : ℝ} (hr : 0<r) : F (r • u.val)=r • (f u).val := by
    have nr : ‖r • u.val‖=r := by simp [norm_smul,abs_of_pos hr,u.2]
    have nz : r • u.val≠0 := norm_ne_zero_iff.mp (nr.trans_ne hr.ne')
    have unit : (⟨normalize (r • u.val),norm_normalize nz⟩ : Sphere X)=u :=
      Subtype.ext ((normalize_smul_of_pos hr _).trans (normalize_eq_self_of_norm_eq_one u.2))
    simp only [F,dif_neg nz,unit,nr]
  have normF (x : X) : ‖F x‖=‖x‖ := by
    by_cases h : x=0 <;> simp [F,h,norm_smul,(f _).property]
  have innerF (x y : X) : ⟪F x,F y⟫_ℝ=⟪x,y⟫_ℝ := by
    by_cases hx : x=0
    · simp [hx,F]
    by_cases hy : y=0
    · simp [hy,F]
    let u : Sphere X := ⟨normalize x,norm_normalize hx⟩
    let v : Sphere X := ⟨normalize y,norm_normalize hy⟩
    have hd := iso.dist_eq u v
    simp only [Subtype.dist_eq,dist_eq_norm] at hd
    have h := congrArg (· ^ 2) hd
    rw [norm_sub_sq_real,norm_sub_sq_real,(f u).2,(f v).2,u.2,v.2] at h
    have gram : ⟪(f u).val,(f v).val⟫_ℝ=⟪u.val,v.val⟫_ℝ := by linarith
    simp only [F,dif_neg hx,dif_neg hy]
    change ⟪‖x‖ • (f u).val,‖y‖ • (f v).val⟫_ℝ=⟪x,y⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right,gram,← real_inner_smul_right,← real_inner_smul_left]
    simp [u,v]
  refine ⟨F,Isometry.of_dist_eq (fun x y => ?_),fun y => ?_,fun u => ?_⟩
  · simp only [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, normF, innerF]
  · by_cases hy : y=0
    · exact ⟨0,by simp [F,hy]⟩
    obtain ⟨u,hu⟩ := onto ⟨normalize y,norm_normalize hy⟩
    exact ⟨‖y‖ • u.val,by rw [scale u (norm_pos_iff.mpr hy),hu]; exact norm_smul_normalize y⟩
  · simpa using scale u one_pos
