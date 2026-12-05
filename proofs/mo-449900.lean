import OMAStatements.S_mo_449900
import Mathlib

namespace OMA.S_mo_449900
noncomputable section
section
open scoped Quaternion
open Real

def axis (a : ℝ) : ℍ := ⟨0,-sin a,cos a,0⟩

def segment (a h : ℝ) : ℍ := (cos h : ℍ) + (sin h) • axis a

def stage : ℕ → ℝ → ℝ → ℍ
  | 0, a, h => segment a h
  | n+1, a, h => stage n a (h/3) * stage n (a+π/3) (h/3) *
      stage n (a-π/3) (h/3) * stage n a (h/3)

theorem axis_norm (a : ℝ) : ‖axis a‖ = 1 := by
  have e := Quaternion.normSq_eq_norm_mul_self (axis a)
  rw [Quaternion.normSq_def'] at e
  change (0:ℝ)^2 + (-sin a)^2 + (cos a)^2 + 0^2 = ‖axis a‖*‖axis a‖ at e
  nlinarith [norm_nonneg (axis a),sin_sq_add_cos_sq a]

theorem segment_unit (a h : ℝ) : ‖segment a h‖=1 := by
  have e := Quaternion.normSq_eq_norm_mul_self (segment a h)
  rw [Quaternion.normSq_def'] at e
  change (cos h + sin h*0)^2 + (0 + sin h*(-sin a))^2 + (0 + sin h*cos a)^2 + (0 + sin h*0)^2 = ‖segment a h‖*‖segment a h‖ at e
  nlinarith [norm_nonneg (segment a h),sin_sq_add_cos_sq h,
    congrArg (fun z : ℝ => sin h^2*z) (sin_sq_add_cos_sq a)]

theorem stage_unit (n : ℕ) (a h : ℝ) : ‖stage n a h‖=1 := by
  induction n generalizing a h with
  | zero => exact segment_unit a h
  | succ n ih => simp [stage,norm_mul,ih]

theorem axis_sum (a : ℝ) : axis a + axis (a+π/3) + axis (a-π/3) + axis a = (3:ℝ) • axis a := by
  ext
  · change (0:ℝ)+0+0+0 = 3*0; ring
  · change -sin a + -sin (a+π/3) + -sin (a-π/3) + -sin a = 3 * -sin a
    rw [sin_add,sin_sub,cos_pi_div_three];ring
  · change cos a + cos (a+π/3) + cos (a-π/3) + cos a = 3 * cos a
    rw [cos_add,cos_sub,cos_pi_div_three];ring
  · change (0:ℝ)+0+0+0 = 3*0;ring

theorem segment_err (a h : ℝ) (h0 : 0≤h) (h1 : h≤1) : ‖segment a h - 1 - h • axis a‖ ≤ h^2 := by
  have e : segment a h - 1 - h • axis a = ((cos h - 1 : ℝ) : ℍ) + (sin h-h) • axis a := by
    rw [segment,Quaternion.coe_sub,Quaternion.coe_one,sub_smul]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  rw [Quaternion.norm_coe,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,axis_norm,mul_one,
    abs_of_nonpos (sub_nonpos.mpr (cos_le_one h)),abs_of_nonpos (sub_nonpos.mpr (sin_le h0))]
  nlinarith [one_sub_sq_div_two_le_cos (x:=h),sin_ge_sub_cube h0,mul_nonneg (sq_nonneg h) (sub_nonneg.mpr h1)]

theorem segment_move (a h : ℝ) (h0 : 0≤h) (h1 : h≤1) : ‖segment a h-1‖ ≤ 2*h := by
  have e := norm_add_le (segment a h-1-h • axis a) (h • axis a)
  rw [sub_add_cancel,norm_smul,axis_norm,Real.norm_eq_abs,abs_of_nonneg h0,mul_one] at e
  nlinarith [segment_err a h h0 h1,mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem join_err (A B U V : ℍ) (hu : ‖B‖=1) :
    ‖A*B-1-(U+V)‖ ≤ ‖A-1-U‖ + ‖B-1-V‖ + ‖U‖*‖B-1‖ := by
  have e : A*B-1-(U+V) = (A-1-U)*B + (B-1-V) + U*(B-1) := by noncomm_ring
  rw [e]
  calc
    _ ≤ (‖(A-1-U)*B‖ + ‖B-1-V‖) + ‖U*(B-1)‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = _ := by simp [norm_mul,hu]
end

section
open scoped Quaternion Topology
open Real Filter

theorem four_err (a h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ‖stage 1 a h - stage 0 a h‖ ≤ 4*h^2 := by
  let s := h/3
  let F (b : ℝ) := segment b s
  let U (b : ℝ) := s • axis b
  let b := a+π/3
  let c := a-π/3
  have hs : 0 ≤ s := by dsimp [s];positivity
  have hs1 : s ≤ 1 := by dsimp [s];linarith
  have lin (j : ℝ) : ‖U j‖ = s := by simp [U,norm_smul,axis_norm,abs_of_nonneg hs]
  have err (j) : ‖F j-1-U j‖ ≤ s^2 := segment_err j s hs hs1
  have move (j) : ‖F j-1‖ ≤ 2*s := segment_move j s hs hs1
  have append (P V : ℍ) (j : ℝ) (m e : ℝ) (hne : ‖V‖ ≤ m*s) (he : ‖P-1-V‖ ≤ e*s^2) :
      ‖P*F j-1-(V+U j)‖ ≤ (e+1+2*m)*s^2 := by
    have v := join_err P (F j) V (U j) (segment_unit j s)
    have cross := mul_le_mul hne (move j) (norm_nonneg _) (le_trans (norm_nonneg _) hne)
    nlinarith [err j]
  have u1 : ‖U a‖ ≤ 1*s := by simp [lin]
  have u2 : ‖U a+U b‖ ≤ 2*s := by linarith [norm_add_le (U a) (U b),lin a,lin b]
  have u3 : ‖U a+U b+U c‖ ≤ 3*s := by linarith [norm_add_le (U a+U b) (U c),lin c]
  have e2 := append (F a) (U a) b 1 1 u1 (by simpa using err a)
  have e3 := append (F a*F b) (U a+U b) c 2 _ u2 e2
  have e4 := append (F a*F b*F c) (U a+U b+U c) a 3 _ u3 e3
  have es : U a+U b+U c+U a = h • axis a := by
    simp only [U,b,c,← smul_add,axis_sum,smul_smul]
    congr 1
    dsimp [s]; ring
  rw [es] at e4
  let P := F a*F b*F c*F a
  change ‖P-segment a h‖ ≤ _
  have e : P-segment a h = (P-1-h • axis a) - (segment a h-1-h • axis a) := by abel
  rw [e]
  apply (norm_sub_le _ _).trans
  change ‖P-1-h • axis a‖ ≤ _ at e4
  dsimp [s] at e4
  nlinarith [segment_err a h h0 h1,sq_nonneg h]

theorem mul_dist (a b c d : ℍ) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  have e : a*b-c*d = (a-c)*b + c*(b-d) := by noncomm_ring
  rw [e]
  simpa only [norm_mul,hb,hc,mul_one,one_mul] using norm_add_le ((a-c)*b) (c*(b-d))

theorem stage_diff (n : ℕ) (a h : ℝ) (h0 : 0≤h) (h1 : h≤1) :
    ‖stage (n+1) a h - stage n a h‖ ≤ 4*h^2*(4/9:ℝ)^n := by
  induction n generalizing a h with
  | zero => simpa using four_err a h h0 h1
  | succ n ih =>
    let U (b : ℝ) := stage (n+1) b (h/3)
    let V (b : ℝ) := stage n b (h/3)
    let b := a+π/3
    let c := a-π/3
    have delta (j) : ‖U j - V j‖ ≤ 4*(h/3)^2*(4/9:ℝ)^n := ih j (h/3) (by positivity) (by linarith)
    have e2 := mul_dist (U a) (U b) (V a) (V b) (stage_unit ..) (stage_unit ..)
    have e3 := mul_dist (U a*U b) (U c) (V a*V b) (V c) (stage_unit ..) (by simp [V,norm_mul,stage_unit])
    have e4 := mul_dist (U a*U b*U c) (U a) (V a*V b*V c) (V a) (stage_unit ..) (by simp [V,norm_mul,stage_unit])
    change ‖U a*U b*U c*U a - V a*V b*V c*V a‖ ≤ _
    rw [pow_succ (4/9:ℝ) n]
    linarith [delta a,delta b,delta c]

theorem koch_limit : ∃ q : ℍ, ‖q‖=1 ∧ Tendsto (fun n => stage n 0 (1/2)) atTop (𝓝 q) ∧
    ∀ n, ‖stage n 0 (1/2)-q‖ ≤ 9/5*(4/9:ℝ)^n := by
  have h (n) : dist (stage n 0 (1/2)) (stage (n+1) 0 (1/2)) ≤ 1*(4/9:ℝ)^n := by
    rw [dist_comm,dist_eq_norm]
    convert stage_diff n 0 (1/2) (by norm_num) (by norm_num) using 1 <;> ring
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) h)
  refine ⟨q,?_,hq,?_⟩
  · have hn := hq.norm
    simpa [stage_unit] using (tendsto_nhds_unique hn (by simpa only [stage_unit] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)))))
  · intro n
    have e := dist_le_of_le_geometric_of_tendsto (4/9:ℝ) 1 (by norm_num) h hq n
    rw [dist_eq_norm] at e
    convert e using 1 <;> ring
end

section
open scoped Quaternion Topology
open Matrix Real Filter

theorem special (q : ℍ) (hq : ‖q‖=1) : rotation q ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def',hq,one_mul] at h
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [rotation,Matrix.one_apply] <;>
      first | linear_combination (q.re^2+q.imI^2+q.imJ^2+q.imK^2+1)*h | ring
  · rw [det_fin_three]
    norm_num [rotation]
    linear_combination ((q.re^2+q.imI^2+q.imJ^2+q.imK^2)^2 + (q.re^2+q.imI^2+q.imJ^2+q.imK^2) + 1)*h

theorem rot_mult (p q : ℍ) : rotation (p*q) = rotation p * rotation q := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation,Matrix.mul_apply,Fin.sum_univ_three,Quaternion.re_mul,
      Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

theorem cont_rot : Continuous rotation := by
  have hr := Quaternion.continuous_re
  have hx := Quaternion.continuous_imI
  have hy := Quaternion.continuous_imJ
  have hz := Quaternion.continuous_imK
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [rotation] <;>
    fun_prop
end

section
open scoped Quaternion Topology
open Real Filter

def mirror (q : ℍ) : ℍ := ⟨q.re,-q.imI,q.imJ,q.imK⟩

theorem mirror_mul (p q : ℍ) : mirror (p*q) = mirror q * mirror p := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [mirror,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

theorem mirror_segment (a h : ℝ) : mirror (segment a h) = segment (-a) h := by
  apply Quaternion.ext
  · rfl
  · change -(0 + sin h*(-sin a)) = 0 + sin h*(-sin (-a))
    rw [sin_neg];ring
  · change 0 + sin h*cos a = 0 + sin h*cos (-a)
    rw [cos_neg]
  · rfl

theorem mirror_stage (n : ℕ) (a h : ℝ) : mirror (stage n a h) = stage n (-a) h := by
  induction n generalizing a h with
  | zero => exact mirror_segment a h
  | succ n ih =>
    simp only [stage,mirror_mul,ih,mul_assoc]
    rw [show -(a+π/3) = -a-π/3 by ring,show -(a-π/3) = -a+π/3 by ring]

theorem zero_x (n : ℕ) (h : ℝ) : (stage n 0 h).imI = 0 := by
  have e := congrArg QuaternionAlgebra.imI (mirror_stage n 0 h)
  simp only [neg_zero] at e
  change -(stage n 0 h).imI = (stage n 0 h).imI at e
  linarith
end

section
open scoped Quaternion Topology
open Matrix Real Filter

def spin (a : ℝ) : ℍ := ⟨cos (a/2),0,0,sin (a/2)⟩

theorem seg_fields (a h : ℝ) : segment a h = (⟨cos h, sin h*(-sin a), sin h*cos a, 0⟩ : ℍ) := by
  apply Quaternion.ext
  · change cos h + sin h*0 = cos h;ring
  · change 0 + sin h*(-sin a) = _;ring
  · change 0 + sin h*cos a = _;ring
  · change (0:ℝ)+sin h*0 = 0;ring

theorem product_fields (w x y z a b c d : ℝ) :
    (⟨w,x,y,z⟩ : ℍ)*(⟨a,b,c,d⟩ : ℍ) =
    ⟨w*a-x*b-y*c-z*d, w*b+x*a+y*d-z*c, w*c-x*d+y*a+z*b, w*d+x*c-y*b+z*a⟩ := by
  apply Quaternion.ext
  · exact Quaternion.re_mul (⟨w,x,y,z⟩ : ℍ) (⟨a,b,c,d⟩ : ℍ)
  · exact Quaternion.imI_mul (⟨w,x,y,z⟩ : ℍ) (⟨a,b,c,d⟩ : ℍ)
  · exact Quaternion.imJ_mul (⟨w,x,y,z⟩ : ℍ) (⟨a,b,c,d⟩ : ℍ)
  · exact Quaternion.imK_mul (⟨w,x,y,z⟩ : ℍ) (⟨a,b,c,d⟩ : ℍ)

theorem base_conj (a h : ℝ) : segment a h = spin a * segment 0 h * spin (-a) := by
  have hs := sin_two_mul (a/2)
  have hc := cos_two_mul' (a/2)
  rw [show 2*(a/2)=a by ring] at hs hc
  have hn := sin_sq_add_cos_sq (a/2)
  rw [seg_fields a h,seg_fields 0 h]
  unfold spin
  erw [product_fields]
  apply Quaternion.ext <;> dsimp <;> simp [hs,hc,neg_div] <;>
    first | linear_combination -(cos h)*hn | linear_combination (cos h)*hn | ring

theorem rot_spin (a : ℝ) : rotation (spin a) = turn a := by
  have hs := sin_two_mul (a/2)
  have hc := cos_two_mul' (a/2)
  rw [show 2*(a/2)=a by ring] at hs hc
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation,spin,turn,hs,hc] <;>
    first | nlinarith [sin_sq_add_cos_sq (a/2)] | rfl

theorem rot_forward (h : ℝ) : rotation (segment 0 h) = forward (2*h) := by
  rw [seg_fields]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation,forward,sin_two_mul,cos_two_mul'] <;>
    first | nlinarith [sin_sq_add_cos_sq h] | rfl

theorem represents (n : ℕ) (a h : ℝ) : rotation (stage n a h) = rolling n a (2*h) := by
  induction n generalizing a h with
  | zero => simp only [stage,rolling,base_conj a h,rot_mult,rot_spin,rot_forward]
  | succ n ih => simp only [stage,rolling,rot_mult,ih,show 2*(h/3)=2*h/3 by ring]
end

section
open scoped Quaternion Topology
open Matrix Real Filter

def component (q : ℍ) (i : Fin 3) : ℝ :=
  if i.val=0 then q.imI else if i.val=1 then q.imJ else q.imK

def basis (j : Fin 3) : ℍ :=
  if j.val=0 then ⟨0,1,0,0⟩ else if j.val=1 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩

theorem basis0 : basis 0 = (⟨0,1,0,0⟩ : ℍ) := rfl

theorem basis1 : basis 1 = (⟨0,0,1,0⟩ : ℍ) := rfl

theorem basis2 : basis 2 = (⟨0,0,0,1⟩ : ℍ) := rfl

theorem basis_unit (j : Fin 3) : ‖basis j‖=1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (basis j)
  rw [Quaternion.normSq_def'] at h
  have e : (basis j).re^2+(basis j).imI^2+(basis j).imJ^2+(basis j).imK^2 = 1 := by
    fin_cases j
    · change (0:ℝ)^2+1^2+0^2+0^2=1; norm_num
    · change (0:ℝ)^2+0^2+1^2+0^2=1; norm_num
    · change (0:ℝ)^2+0^2+0^2+1^2=1; norm_num
  nlinarith [norm_nonneg (basis j)]

theorem coord_le (q : ℍ) (i : Fin 3) : |component q i| ≤ ‖q‖ := by
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def'] at h
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  fin_cases i <;> norm_num [component] <;> nlinarith [sq_nonneg q.re,sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK]

theorem coord_action (q : ℍ) (i j : Fin 3) :
    rotation q i j = component (q*basis j*star q) i := by
  fin_cases j
  all_goals first | erw [basis0] | erw [basis1] | erw [basis2]
  all_goals fin_cases i <;> dsimp [component,rotation] <;>
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;>
    norm_num
  all_goals repeat first | erw [Quaternion.re_mul] | erw [Quaternion.imI_mul] | erw [Quaternion.imJ_mul] | erw [Quaternion.imK_mul]
  all_goals norm_num <;> ring

theorem matrix_error (q p : ℍ) (hq : ‖q‖=1) (hp : ‖p‖=1) (i j : Fin 3) :
    |rotation q i j - rotation p i j| ≤ 2*‖q-p‖ := by
  rw [coord_action,coord_action]
  have e (A B : ℍ) : component (A-B) i = component A i - component B i := by
    fin_cases i <;> rfl
  rw [← e]
  apply (coord_le _ _).trans
  have h := mul_dist (q*basis j) (star q) (p*basis j) (star p)
    (by rw [Quaternion.norm_star,hq]) (by rw [norm_mul,hp,basis_unit,mul_one])
  rw [← sub_mul,norm_mul,basis_unit,mul_one,← star_sub,Quaternion.norm_star] at h
  linarith

theorem answer : ∃ q : ℍ, ‖q‖=1 ∧ q.imI=0 ∧ rotation q ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
    Tendsto (fun n => rolling n 0 1) atTop (𝓝 (rotation q)) ∧
    (∀ n, ‖stage n 0 (1/2)-q‖ ≤ 9/5*(4/9:ℝ)^n) ∧
    ∀ n i j, |rolling n 0 1 i j - rotation q i j| ≤ 18/5*(4/9:ℝ)^n := by
  obtain ⟨q,hu,ht,he⟩ := koch_limit
  have eq (n) := represents n 0 (1/2)
  norm_num at eq
  refine ⟨q,hu,?_,special q hu,?_,he,?_⟩
  · apply tendsto_nhds_unique (Quaternion.continuous_imI.continuousAt.tendsto.comp ht)
    change Tendsto (fun n => (stage n 0 (1/2)).imI) atTop (𝓝 0)
    simp [zero_x]
  · simp_rw [← eq]
    exact cont_rot.continuousAt.tendsto.comp ht
  · intro n i j
    rw [← eq]
    linarith [matrix_error (stage n 0 (1/2)) q (stage_unit ..) hu i j,he n]
end

end
end OMA.S_mo_449900

open OMA.S_mo_449900 in
theorem OMA.solution : type_of% @OMA.S_mo_449900.main := by
  obtain ⟨q,hunit,haxis,hspecial,ht,_,he⟩ := answer
  exact ⟨q,hunit,haxis,hspecial,ht,he⟩
