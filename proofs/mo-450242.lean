import OMAStatements.S_mo_450242

open OMA.S_mo_450242 Matrix TensorProduct Module
open scoped TensorProduct
noncomputable section
namespace QuaternionicCentralizer

variable {F D : Type*} [Field F] [Ring D] [Algebra F D] {b c:F}
private abbrev A (D:Type*) [Ring D] [Algebra F D] (b c:F) := D ⊗[F] Q b c
private abbrev e (b c:F) := basisQ b c
private abbrev Tm (D:Type*) [Ring D] [Algebra F D] {b c:F} (j:Fin 4) : A D b c := 1 ⊗ₜ[F] e b c j

private theorem basis_exp (b c:F) (j:Fin 4) : e b c j =
    (QuaternionAlgebra.equivTuple b 0 c).symm (Pi.single j 1) := by
  simp [e,basisQ,QuaternionAlgebra.basisOneIJK,Module.Basis.coe_ofEquivFun]
private theorem ezero (b c:F) : e b c 0=1 := by rw [basis_exp]; ext <;> simp [QuaternionAlgebra.equivTuple]
private theorem tzero : Tm D (b:=b) (c:=c) 0=1 := by rw [Tm,ezero]; rfl

private noncomputable def Cmap (b c:F) (i:Fin 4) : A D b c →ₗ[F] D :=
  (Finsupp.lapply i).comp (TensorProduct.equivFinsuppOfBasisRight (basisQ b c)).toLinearMap

private theorem coef_tmul (a:D) (q:Q b c) (i:Fin 4) :
    coef (a ⊗ₜ[F] q) i = (e b c).repr q i • a :=
  TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply ..
private theorem coef_base (a:D) (i j:Fin 4) :
    coef (a ⊗ₜ[F] e b c j) i = if j=i then a else 0 := by
  rw [coef_tmul,Basis.repr_self,Finsupp.single_apply]
  split <;> simp_all
private theorem coef_re (a:D) (q:Q b c) : coef (a ⊗ₜ[F] q) 0 = q.re • a := by rw [coef_tmul]; rfl

private def pack (v:Fin 4→D) : A D b c := ∑ i,v i ⊗ₜ[F] e b c i
private theorem coef_pack (v:Fin 4→D) (i:Fin 4) : coef (pack (b:=b) (c:=c) v) i=v i := by
  change Cmap b c i (∑ j,_) = _
  rw [map_sum]
  change ∑ j,coef (v j ⊗ₜ[F] e b c j) i=v i
  simp [coef_base]

private theorem coef_ext {x y:A D b c} (h:∀ i,coef x i=coef y i) : x=y := by
  apply (TensorProduct.equivFinsuppOfBasisRight (e b c)).injective
  exact Finsupp.ext h

private theorem pack_coef (x:A D b c) : pack (coef x)=x :=
  coef_ext (fun i => coef_pack _ i)

private theorem rightD (x:A D b c) (a:D) (i:Fin 4) : coef (x*(a ⊗ₜ[F] 1)) i=coef x i*a := by
  induction x using TensorProduct.induction_on with
  | zero => change (Cmap b c i) (0*_)=(Cmap b c i) 0*a; simp
  | tmul p q => rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,coef_tmul,coef_tmul,smul_mul_assoc]
  | add y z hy hz =>
    change Cmap b c i ((y+z)*_) = Cmap b c i (y+z)*a
    rw [add_mul,map_add,map_add,add_mul]
    exact congrArg₂ (·+·) hy hz

private theorem act (x y:A D b c) (i:Fin 4) : coef (x*y) i=∑ k,leftMat x i k*coef y k := by
  conv_lhs => rw [← pack_coef y]
  change Cmap b c i (x*∑ k,coef y k ⊗ₜ[F] e b c k)=_
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have E : coef y k ⊗ₜ[F] e b c k=Tm D k*(coef y k ⊗ₜ[F] 1) := by simp [Tm,Algebra.TensorProduct.tmul_mul_tmul]
  change coef (x*_) i=_
  rw [E,← mul_assoc,rightD]
  rfl

private noncomputable def rho (b c:F) : A D b c →+* Mat D where
  toFun := leftMat
  map_zero' := by ext i j; change Cmap b c i (0*_) = 0; simp
  map_one' := by
    ext i j
    change coef (1*Tm D j) i=(1:Mat D) i j
    rw [one_mul, Tm,coef_base]
    simp [Matrix.one_apply,eq_comm]
  map_add' x y := by
    ext i j
    change Cmap b c i ((x+y)*_) = Cmap b c i (x*_)+Cmap b c i (y*_)
    rw [add_mul,map_add]
  map_mul' x y := by
    ext i j
    change coef ((x*y)*Tm D j) i = ∑ k,leftMat x i k*coef (y*Tm D j) k
    rw [mul_assoc,act]

private theorem rho_inj : Function.Injective (rho (D:=D) b c) := by
  intro x y he
  apply coef_ext
  intro i
  have E := congrFun (congrFun he i) 0
  change coef (x*Tm D 0) i=coef (y*Tm D 0) i at E
  simpa only [tzero,mul_one] using E

private theorem rightAct (x:A D b c) (i j:Fin 4) :
    coef (x*Tm D j) i=∑ k,rightMat D b c j i k*coef x k := by
  conv_lhs => rw [← pack_coef x]
  change Cmap b c i ((∑ k,coef x k ⊗ₜ[F] e b c k)*_) = _
  rw [Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change coef ((coef x k ⊗ₜ[F] e b c k)*(1 ⊗ₜ[F] e b c j)) i=_
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,coef_tmul,Algebra.smul_def]
  rfl

private theorem comm_right (x:A D b c) (j:Fin 4) : Commute (rho b c x) (rightMat D b c j) := by
  ext i k
  change (∑ s,leftMat x i s*rightMat D b c j s k)=(∑ s,rightMat D b c j i s*leftMat x s k)
  have E := act x (Tm D k*Tm D j) i
  have W := rightAct (x*Tm D k) i j
  rw [← mul_assoc] at E
  apply Eq.trans _ W
  apply Eq.trans _ E.symm
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  simp only [Tm,Algebra.TensorProduct.tmul_mul_tmul,one_mul,coef_tmul,Algebra.smul_def,mul_one,rightMat]

private theorem range_of_comm (M:Mat D) (h:∀ j,Commute M (rightMat D b c j)) :
    ∃ x:A D b c,rho b c x=M := by
  let x : A D b c := pack (fun i => M i 0)
  refine ⟨x,?_⟩
  ext i j
  change coef (x*Tm D j) i=M i j
  rw [rightAct]
  have E := congrFun (congrFun (h j).eq i) 0
  change (∑ k,M i k*rightMat D b c j k 0)=(∑ k,rightMat D b c j i k*M k 0) at E
  have ent (k:Fin 4) : rightMat D b c j k 0=if j=k then 1 else 0 := by
    simp [rightMat,show basisQ b c 0=1 from ezero _ _,Basis.repr_self,Finsupp.single_apply]
  simpa [x,coef_pack,ent] using E.symm


private def weights (b c:F) : Fin 4 → F := ![1,b,c,-b*c]
private theorem qdiag (i j:Fin 4) :
    ((e b c i)*(e b c j)).re = if i=j then weights b c j else 0 := by
  fin_cases i <;> fin_cases j <;> simp [basis_exp,QuaternionAlgebra.equivTuple,
    QuaternionAlgebra.re_mul,weights,Pi.single_apply] <;> ring

private theorem separate (hb:b≠0) (hc:c≠0) {x y:A D b c}
    (h:∀ j,coef (x*Tm D j) 0=coef (y*Tm D j) 0) : x=y := by
  have E (z:A D b c) (j:Fin 4) : coef (z*Tm D j) 0=weights b c j • coef z j := by
    rw [rightAct]
    have w (k:Fin 4) : rightMat D b c j 0 k=algebraMap F D (if k=j then weights b c j else 0) := by
      change algebraMap F D (((e b c k)*(e b c j)).re) = _
      rw [qdiag]
    simp [w,Algebra.smul_def,apply_ite,ite_mul]
  apply coef_ext
  intro i
  have hi : weights b c i ≠ 0 := by fin_cases i <;> simp [weights,hb,hc]
  exact (smul_right_injective _ hi) (by simpa only [E] using h i)

variable (s₁:D ≃ₗ[F] D) (s₂:Q b c ≃ₗ[F] Q b c) (s:A D b c ≃ₗ[F] A D b c)
private theorem form (hs:∀ a q,s (a ⊗ₜ[F] q)=s₁ a ⊗ₜ[F] s₂ q) (z w:A D b c) :
    coef (s z*w) 0=∑ i,∑ j,s₁ (coef z i)*gram D s₂ i j*coef w j := by
  conv_lhs => rw [← pack_coef z,← pack_coef w]
  change Cmap b c 0 (s (∑ i,_) * ∑ j,_) = _
  rw [map_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change coef (s (_ ⊗ₜ[F] _)*(_ ⊗ₜ[F] _)) 0=_
  rw [hs,Algebra.TensorProduct.tmul_mul_tmul,coef_re,Algebra.smul_def]
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (Algebra.commutes _ _))

private theorem contract (hs:∀ a q,s (a ⊗ₜ[F] q)=s₁ a ⊗ₜ[F] s₂ q) (x:A D b c) (i j:Fin 4) :
    (dagger s₁ (rho b c x)*gram D s₂*rho b c x) i j=coef (s (x*Tm D i)*(x*Tm D j)) 0 := by
  rw [form s₁ s₂ s hs]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

private theorem norm_one (hs1:s 1=1) (hs:∀ a q,s (a ⊗ₜ[F] q)=s₁ a ⊗ₜ[F] s₂ q) :
    ∃ u:Fˣ,s₁ 1=(u:F) • (1:D) := by
  have E := congrArg (fun z:A D b c => coef z 0) (hs 1 1)
  have he : (s₂ 1).re • s₁ 1=1 := by
    change coef (s (1:A D b c)) 0=coef (s₁ 1 ⊗ₜ[F] s₂ 1) 0 at E
    rw [hs1,coef_re] at E
    exact E.symm.trans (by change coef ((1:D) ⊗ₜ[F] (1:Q b c)) 0=1; rw [coef_re]; simp)
  by_cases hn : (s₂ 1).re=0
  · have h01 : (0:D)=1 := by simpa [hn] using he
    letI : Subsingleton D := subsingleton_of_zero_eq_one h01
    exact ⟨1,Subsingleton.elim _ _⟩
  · refine ⟨(Units.mk0 _ hn)⁻¹,?_⟩
    change s₁ 1=(s₂ 1).re⁻¹ • (1:D)
    conv_rhs => rw [← he,inv_smul_smul₀ hn]

private theorem at_scalar {u:Fˣ} (hu:s₁ 1=(u:F) • (1:D))
    (hs:∀ a q,s (a ⊗ₜ[F] q)=s₁ a ⊗ₜ[F] s₂ q) (l:F) (i j:Fin 4) :
    coef (s (Tm D i)*algebraMap F (A D b c) l*Tm D j) 0 =
      (l*(u:F)) • gram D s₂ i j := by
  have E : coef (s (Tm D i)*Tm D j) 0=(u:F) • gram D s₂ i j := by
    rw [Tm,hs,Tm,Algebra.TensorProduct.tmul_mul_tmul,mul_one,coef_re,hu,smul_comm]
    simp only [OMA.S_mo_450242.gram,Algebra.algebraMap_eq_smul_one,e]
  rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc]
  change Cmap b c 0 (l • _) = _
  rw [map_smul]
  change l • coef (s (Tm D i)*Tm D j) 0=_
  rw [E,mul_smul]

private theorem reverse_norm (x:(A D b c)ˣ) (z:A D b c) (l:F) :
    ↑x*z=algebraMap F _ l ↔ z*↑x=algebraMap F _ l := by
  constructor
  · intro h
    apply x.isUnit.mul_left_cancel
    rw [← mul_assoc,h,Algebra.commutes]
  · intro h
    apply x.isUnit.mul_right_cancel
    rw [mul_assoc,h,Algebra.commutes]

private theorem liftUnit (g:(Mat D)ˣ) (hg:∀ j,Commute (g:Mat D) (rightMat D b c j)) :
    ∃ x:(A D b c)ˣ,Units.map (rho b c).toMonoidHom x=g := by
  obtain ⟨x,hx⟩ := range_of_comm _ hg
  obtain ⟨y,hy⟩ := range_of_comm _ (fun j => (hg j).units_inv_left)
  have hxy : x*y=1 := rho_inj (by rw [map_mul,map_one,hx,hy]; exact g.val_inv)
  have hyx : y*x=1 := rho_inj (by rw [map_mul,map_one,hx,hy]; exact g.inv_val)
  exact ⟨⟨x,y,hxy,hyx⟩,Units.ext hx⟩

end QuaternionicCentralizer
open QuaternionicCentralizer

theorem OMA.solution : type_of% @OMA.S_mo_450242.main := by
  intro F D _ _ _ b c hb hc s₁ s₂ s hs1 hanti _ hp
  refine ⟨rho b c,fun _ => rfl,rho_inj,?_⟩
  intro g
  obtain ⟨u,hu⟩ := norm_one s₁ s₂ s hs1 hp
  have H (x:A D b c) (i j:Fin 4) :
      (dagger s₁ (rho b c x)*gram D s₂*rho b c x) i j =
      coef (s (Tm D i)*(s x*x)*Tm D j) 0 := by
    rw [contract s₁ s₂ s hp,hanti]
    simp only [mul_assoc]
  constructor
  · rintro ⟨x,rfl,l,hl⟩
    have hx := (reverse_norm x (s x) l).mp hl
    refine ⟨comm_right (x:A D b c),l*u,?_⟩
    ext i j
    change (dagger s₁ (rho b c (x:A D b c))*gram D s₂*rho b c (x:A D b c)) i j = ((l:F)*(u:F)) • gram D s₂ i j
    rw [H,hx,at_scalar s₁ s₂ s hu hp]
  · rintro ⟨hg,l,hl⟩
    obtain ⟨x,hx⟩ := liftUnit g hg
    refine ⟨x,hx,l/u,(reverse_norm _ _ _).mpr ?_⟩
    subst g
    apply separate hb hc
    intro j
    have E := congrFun (congrFun hl 0) j
    change (dagger s₁ (rho b c (x:A D b c))*gram D s₂*rho b c (x:A D b c)) 0 j = (l:F) • gram D s₂ 0 j at E
    have W := at_scalar s₁ s₂ s hu hp ((l:F)/(u:F)) 0 j
    rw [H,tzero,hs1,one_mul] at E
    rw [tzero,hs1,one_mul,div_mul_cancel₀ _ u.ne_zero] at W
    simpa only [Units.val_div_eq_div_val] using E.trans W.symm

end
