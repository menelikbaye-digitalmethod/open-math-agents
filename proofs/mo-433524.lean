import OMAStatements.S_mo_433524

open OMA.S_mo_433524 Matrix Finset
open scoped ComplexConjugate

namespace TruncatedFourierProx
variable {n t:ℕ} [NeZero n]

private theorem char_star (u:ZMod n) : conj (ZMod.stdAddChar u)=ZMod.stdAddChar (-u) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private theorem invsum (x:ZMod n→ℂ) (i:ZMod n) :
    ∑ k:ZMod n,ZMod.stdAddChar (i*k)*ZMod.dft x k=(n:ℂ)*x i := by
  have E := congrFun (ZMod.dft.symm_apply_apply x) i
  rw [ZMod.invDFT_apply] at E
  have F := congrArg (fun z:ℂ => (n:ℂ)*z) E
  simpa only [smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (NeZero.ne (n:ℂ)),one_mul,mul_comm i] using F


private theorem parsevalC (x y:ZMod n→ℂ) :
    ∑ k,conj (ZMod.dft x k)*ZMod.dft y k=(n:ℂ)*∑ u,conj (x u)*y u := by
  have E (u:ZMod n) : ∑ k,conj (ZMod.dft x k)*ZMod.stdAddChar (-(u*k))=(n:ℂ)*conj (x u) := by
    simpa only [map_sum,map_mul,char_star,map_natCast,mul_comm (ZMod.stdAddChar _)] using congrArg (conj : ℂ→ℂ) (invsum x u)
  conv_lhs => arg 2; ext k; rw [ZMod.dft_apply y,Finset.mul_sum]
  simp only [smul_eq_mul,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,E,mul_assoc,Finset.mul_sum]

private theorem parseval (x:Sig n) : ∑ k,‖freq x k‖^2 = (n:ℝ)*∑ i,(x i)^2 := by
  have E := parsevalC (fun i => (x i:ℂ)) (fun i => (x i:ℂ))
  have h (z:ℂ) : conj z * z = ((‖z‖^2:ℝ):ℂ) := by simpa using RCLike.conj_mul z
  simp only [h,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Complex.ofReal_sum] at E
  exact_mod_cast E

private theorem shifted (x:Sig n) (i k:ZMod n) :
    freq (fun u => x (u-i)) k = ZMod.stdAddChar (-(i*k))*freq x k := by
  unfold freq
  simp only [ZMod.dft_apply,smul_eq_mul,Finset.mul_sum]
  have E := Equiv.sum_comp (Equiv.addRight i) (fun j:ZMod n => ZMod.stdAddChar (-(j*k))*(x (j-i):ℂ))
  rw [← E]
  apply Finset.sum_congr rfl
  intro j _
  change ZMod.stdAddChar (-((j+i)*k))*(x (j+i-i):ℂ)=_
  rw [add_mul,neg_add,AddChar.map_add_eq_mul,add_sub_cancel_right]
  ring

private noncomputable def colSig (x:Sig n) (Q:Ker t) (j:Fin t) : Sig n := fun i => (trunc t x*Q) i j

private theorem col_fft (x:Sig n) (Q:Ker t) (j:Fin t) (k:ZMod n) :
    freq (colSig x Q j) k=response Q j k*freq x k := by
  have E : (fun i => (colSig x Q j i:ℂ)) =
      ∑ b:Fin t,(Q b j:ℂ) • (fun u:ZMod n => (x (u-(b.val:ZMod n)):ℂ)) := by
    funext i
    simp [colSig,Matrix.mul_apply,trunc,Finset.sum_apply,mul_comm]
  unfold freq
  rw [E,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,response,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  change (Q b j:ℂ)*freq (fun u => x (u-(b.val:ZMod n))) k=_
  rw [shifted,mul_assoc]
  rfl

private theorem conj_freq (x:Sig n) (k:ZMod n) : conj (freq x k)=freq x (-k) := by
  simp [freq,ZMod.dft_apply,char_star,mul_neg,smul_eq_mul]

private theorem conj_response (Q:Ker t) (j:Fin t) (k:ZMod n) : conj (response Q j k)=response Q j (-k) := by
  simp [response,char_star,mul_neg]

private theorem weight_neg (Q:Ker t) (a:Fin t→ℝ) (k:ZMod n) : weight Q a (-k)=weight Q a k := by
  simp only [weight,← conj_response,Complex.norm_conj]

private theorem recover_fft (l:ℝ) (z:Sig n) (Q:Ker t) (a:Fin t→ℝ) :
    freq (recover l z Q a) = fun k => ((l/(l+weight Q a k):ℝ):ℂ)*freq z k := by
  let m (k:ZMod n) : ℂ := ((l/(l+weight Q a k):ℝ):ℂ)*freq z k
  have hm (k:ZMod n) : conj (m k)=m (-k) := by simp [m,conj_freq,weight_neg]
  have H (i:ZMod n) : conj (ZMod.dft.symm m i)=ZMod.dft.symm m i := by
    rw [ZMod.invDFT_apply]
    simp only [smul_eq_mul,map_mul,map_inv₀,map_natCast,map_sum,char_star,hm]
    congr 1
    have e := Equiv.sum_comp (Equiv.neg (ZMod n)) (fun k:ZMod n => ZMod.stdAddChar (k*i)*m k)
    simpa [neg_mul] using e
  have E : (fun i => (recover l z Q a i:ℂ))=ZMod.dft.symm m := by
    funext i
    exact (Complex.conj_eq_iff_re.mp (H i))
  unfold freq
  rw [E,ZMod.dft.apply_symm_apply]
  rfl

private noncomputable def power (x:Sig n) (Q:Ker t) (j:Fin t) : ℝ := ∑ i,(colSig x Q j i)^2
private noncomputable def auxiliary (x:Sig n) (Q:Ker t) (a:Fin t→ℝ) : ℝ :=
  (∑ j,(a j+power x Q j/a j))/2

private theorem basis_bound (x:Sig n) :
    (∀ Q:Ker t,Qᵀ*Q=1 → nuclear t x ≤ ∑ j,Real.sqrt (power x Q j)) ∧
    ∃ Q:Ker t,Qᵀ*Q=1 ∧ nuclear t x=∑ j,Real.sqrt (power x Q j) := by
  classical
  let M := trunc t x
  let G := Mᵀ*M
  have ps : G.PosSemidef := by simpa [G] using Matrix.posSemidef_conjTranspose_mul_self M
  let U : Ker t := ps.1.eigenvectorUnitary
  let e := ps.1.eigenvalues
  have ee (j:Fin t) : 0 ≤ e j := ps.eigenvalues_nonneg j
  have lu : Uᵀ*U=1 := by simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self ps.1.eigenvectorUnitary
  have ru := mul_eq_one_comm.mp lu
  have diag : G = U*diagonal e*Uᵀ := by
    simpa only [U,e,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id,Function.id_comp] using ps.1.spectral_theorem
  have pw (Q:Ker t) (j:Fin t) : power x Q j = ((M*Q)ᵀ*(M*Q)) j j := by
    change (∑ i,((M*Q) i j)^2)=_
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply,pow_two]
  have changeBasis (Q:Ker t) : (M*Q)ᵀ*(M*Q)=(Uᵀ*Q)ᵀ*diagonal e*(Uᵀ*Q) := by
    calc
      _ = Qᵀ*G*Q := by simp [G,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [diag]; simp [Matrix.transpose_mul,Matrix.mul_assoc]
  have ne : nuclear t x = ∑ j,Real.sqrt (e j) := rfl
  constructor
  · intro Q hQ
    let P := Uᵀ*Q
    have lP : Pᵀ*P=1 := by
      simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose]
      rw [Matrix.mul_assoc,← Matrix.mul_assoc U,ru,Matrix.one_mul,hQ]
    have rP := mul_eq_one_comm.mp lP
    have col (j:Fin t) : ∑ i,(P i j)^2=1 := by simpa [mul_apply,pow_two] using congrFun (congrFun lP j) j
    have row (i:Fin t) : ∑ j,(P i j)^2=1 := by simpa [mul_apply,pow_two] using congrFun (congrFun rP i) i
    have sumE (j:Fin t) : power x Q j=∑ i,(P i j)^2*e i := by
      rw [pw,changeBasis]
      change (Pᵀ*diagonal e*P) j j=_
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [ne]
    calc
      _ = ∑ i,∑ j,(P i j)^2*Real.sqrt (e i) := by simp_rw [← Finset.sum_mul,row,one_mul]
      _ = ∑ j,∑ i,(P i j)^2*Real.sqrt (e i) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun j _ => by
        rw [sumE]
        apply Real.le_sqrt_of_sq_le
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => P i j) (fun i => P i j*Real.sqrt (e i))
        have z (i:Fin t) : P i j*(P i j*Real.sqrt (e i)) = P i j^2*Real.sqrt (e i) := by ring
        simp_rw [z,mul_pow,Real.sq_sqrt (ee _)] at h
        rwa [col,one_mul] at h)
  · refine ⟨U,lu,?_⟩
    rw [ne]
    apply Finset.sum_congr rfl
    intro j _
    rw [pw,changeBasis,lu]
    simp

private theorem aux_lower (x:Sig n) (Q:Ker t) (a:Fin t→ℝ) (orth:Qᵀ*Q=1) (pos:∀ j,0 < a j) :
    nuclear t x ≤ auxiliary x Q a := by
  apply ((basis_bound x).1 Q orth).trans
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have g : 0 ≤ power x Q j := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have z := sq_nonneg (a j-Real.sqrt (power x Q j))
  have e : Real.sqrt (power x Q j)*2-a j ≤ power x Q j/a j :=
    (le_div_iff₀ (pos j)).mpr (by nlinarith [Real.sq_sqrt g])
  linarith

private theorem aux_approx (x:Sig n) (t:ℕ) {eps:ℝ} (pos:0 < eps) :
    ∃ (Q:Ker t) (a:Fin t→ℝ), Qᵀ*Q=1 ∧ (∀ j,0 < a j) ∧ auxiliary x Q a ≤ nuclear t x+eps := by
  obtain ⟨Q,hQ,eq⟩ := (basis_bound (t:=t) x).2
  let d := eps/((t:ℝ)+1)
  have dp : 0 < d := by dsimp [d]; positivity
  let a (j:Fin t) := Real.sqrt (power x Q j)+d
  have ap (j:Fin t) : 0 < a j := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) dp
  refine ⟨Q,a,hQ,ap,?_⟩
  have each (j:Fin t) : a j+power x Q j/a j ≤ 2*Real.sqrt (power x Q j)+d := by
    have p : 0 ≤ power x Q j := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have z : power x Q j/a j ≤ Real.sqrt (power x Q j) := by
      apply (div_le_iff₀ (ap j)).mpr
      dsimp [a]
      nlinarith [Real.sq_sqrt p,mul_nonneg (Real.sqrt_nonneg (power x Q j)) dp.le]
    dsimp [a] at *
    linarith
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  rw [eq]
  unfold auxiliary
  rw [Finset.sum_add_distrib]
  have td : (t:ℝ)*d ≤ eps := by
    have e : ((t:ℝ)+1)*d=eps := by dsimp [d]; field_simp
    linarith
  linarith

private theorem power_fft (x:Sig n) (Q:Ker t) (j:Fin t) :
    power x Q j=(∑ k:ZMod n,‖response Q j k‖^2*‖freq x k‖^2)/n := by
  have E := parseval (colSig x Q j)
  simp_rw [col_fft,norm_mul,mul_pow] at E
  exact (eq_div_iff (NeZero.ne (n:ℝ))).mpr (by simpa only [power,mul_comm (n:ℝ)] using E.symm)

private theorem dist_fft (x z:Sig n) :
    (∑ i,(x i-z i)^2) = (∑ k,‖freq x k-freq z k‖^2)/(n:ℝ) := by
  have E := parseval (x-z)
  have f : freq (x-z)=freq x-freq z := by
    change ZMod.dft (fun i => ((x i-z i:ℝ):ℂ))=_
    simp only [Complex.ofReal_sub]
    exact map_sub ZMod.dft (fun i => (x i:ℂ)) (fun i => (z i:ℂ))
  rw [f] at E
  exact (eq_div_iff (NeZero.ne (n:ℝ))).mpr (by simpa only [Pi.sub_apply,mul_comm (n:ℝ)] using E.symm)

private theorem obj_fft (x z:Sig n) (Q:Ker t) (a:Fin t→ℝ) (l:ℝ) :
    auxiliary x Q a+l/2*∑ i,(x i-z i)^2 =
      (∑ j,a j)/2 + (∑ k,(weight Q a k*‖freq x k‖^2+l*‖freq x k-freq z k‖^2))/(2*n) := by
  have e : ∑ j,power x Q j/a j = (∑ k,weight Q a k*‖freq x k‖^2)/n := by
    simp_rw [power_fft,Finset.sum_div]
    rw [Finset.sum_comm]
    unfold weight
    simp_rw [Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [auxiliary,Finset.sum_add_distrib,← Finset.mul_sum,e,dist_fft x z]
  ring

private theorem complete (l w:ℝ) (h:l+w≠0) (u z:ℂ) :
    w*‖u‖^2+l*‖u-z‖^2 =
    l*w/(l+w)*‖z‖^2+(l+w)*‖u-((l/(l+w):ℝ):ℂ)*z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  field_simp
  ring

private theorem min_quad (x z:Sig n) (Q:Ker t) (a:Fin t→ℝ) (l:ℝ)
    (pa:∀ j,0 < a j) (pl:0 < l) :
    reduced l z Q a ≤ auxiliary x Q a+l/2*∑ i,(x i-z i)^2 := by
  rw [obj_fft]
  unfold reduced
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro k _
  have wp : 0 ≤ weight Q a k := Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (pa j).le)
  rw [complete l _ (add_pos_of_pos_of_nonneg pl wp).ne']
  exact le_add_of_nonneg_right (by positivity)

private theorem attained (z:Sig n) (Q:Ker t) (a:Fin t→ℝ) (l:ℝ) (pa:∀ j,0 < a j) (pl:0 < l) :
    auxiliary (recover l z Q a) Q a+l/2*(∑ i,(recover l z Q a i-z i)^2)=reduced l z Q a := by
  rw [obj_fft]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  have wp : 0 ≤ weight Q a k := Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (pa j).le)
  rw [complete l _ (add_pos_of_pos_of_nonneg pl wp).ne',recover_fft]
  simp

end TruncatedFourierProx

open TruncatedFourierProx in
theorem OMA.solution : type_of% @OMA.S_mo_433524.main := by
  intro n t _ _ _ l hl z
  constructor
  · intro Q a hQ ha
    exact (add_le_add_left (aux_lower _ Q a hQ ha) _).trans_eq (attained z Q a l ha hl)
  · intro x eps he
    obtain ⟨Q,a,hQ,ha,good⟩ := aux_approx x t he
    refine ⟨Q,a,hQ,ha,(min_quad x z Q a l ha hl).trans ?_⟩
    unfold objective
    linarith
