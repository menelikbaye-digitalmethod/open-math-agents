import OMAStatements.S_mo_484771

open OMA.S_mo_484771 Coalgebra TensorProduct
namespace HopfIntegralIdentity

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H]
private abbrev D (H : Type*) [Ring H] [HopfAlgebra ℂ H] := H →ₗ[ℂ] ℂ
private abbrev B (H : Type*) [Ring H] [HopfAlgebra ℂ H] := H →ₗ[ℂ] H →ₗ[ℂ] ℂ

private noncomputable def rankOne (f g : D H) : B H :=
  (LinearMap.mul ℂ ℂ).compl₁₂ f g

private noncomputable def rf (l : D H) (h : H) : D H := l.comp (LinearMap.mul ℂ H h)

private noncomputable def conv (f g : D H) : D H :=
  (TensorProduct.lift (rankOne f g)).comp (Coalgebra.comul (R:=ℂ))

private theorem leftArb (x:H) (i:H×H) : (ℛ ℂ x).left i = i.1 := rfl
private theorem rightArb (x:H) (i:H×H) : (ℛ ℂ x).right i = i.2 := rfl

private theorem eval_delta {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (F : H →ₗ[ℂ] H →ₗ[ℂ] Z)
    (x:H) : TensorProduct.lift F (Coalgebra.comul x) = ∑ t ∈ (ℛ ℂ x).index, F t.1 t.2 := by
  rw [← (ℛ ℂ x).eq,map_sum]
  rfl

private theorem conv_apply (f g : D H) (x:H) : conv f g x = sweed x (fun p q => f p * g q) :=
  eval_delta (rankOne f g) x

private theorem prod_delta {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (F : H →ₗ[ℂ] H →ₗ[ℂ] Z) (x y:H) :
    (∑ t ∈ (ℛ ℂ (x*y)).index, F t.1 t.2) =
    ∑ i ∈ (ℛ ℂ x).index, ∑ j ∈ (ℛ ℂ y).index, F (i.1*j.1) (i.2*j.2) := by
  rw [← eval_delta,Bialgebra.comul_mul,← (ℛ ℂ x).eq,← (ℛ ℂ y).eq]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.lift.tmul,leftArb,rightArb]
  exact Finset.sum_comm

private theorem assoc_delta {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (F : H →ₗ[ℂ] Z →ₗ[ℂ] ℂ) (G : H →ₗ[ℂ] H →ₗ[ℂ] Z) (x:H) :
    sweed x (fun a c => sweed a (fun p q => F p (G q c))) =
    sweed x (fun p b => sweed b (fun q c => F p (G q c))) := by
  let L := TensorProduct.lift (F.compl₂ (TensorProduct.lift G))
  have h := Coalgebra.sum_tmul_tmul_eq (ℛ ℂ x) (fun i => ℛ ℂ i.1) (fun i => ℛ ℂ i.2)
  simpa only [sweed,map_sum,L,TensorProduct.lift.tmul,LinearMap.compl₂_apply,leftArb,rightArb] using congrArg L h

private theorem product_integral (l:D H)
    (hi : ∀ a : H, ∑ i ∈ (ℛ ℂ a).index, l i.1 • i.2=l a • (1:H)) (x y:H) (f:D H) :
    sweed x (fun p q => sweed y (fun r s => l (p*r)*f (q*s))) = l (x*y)*f 1 := by
  have E := prod_delta (rankOne l f) x y
  have h := congrArg f (hi (x*y))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact E.symm.trans h

private theorem integral_scalar (l:D H)
    (hi : ∀ a : H, ∑ i ∈ (ℛ ℂ a).index, l i.1 • i.2=l a • (1:H)) (x:H) (f:D H) :
    sweed x (fun p q => l p*f q) = l x*f 1 := by
  simpa only [sweed,map_sum,map_smul,smul_eq_mul] using congrArg f (hi x)

private noncomputable def lhs (l:D H) (h k:H) : B H :=
  ∑ t ∈ (ℛ ℂ k).index,rankOne (conv (rf l h) (rf l t.1)) (rf l t.2)

private noncomputable def rhs (l:D H) (h k:H) : B H :=
  ∑ t ∈ (ℛ ℂ h).index,rankOne (rf l t.1) (conv (rf l t.2) (rf l k))

private theorem lhs_apply (l:D H) (h k x y:H) : lhs l h k x y =
    sweed x (fun p q => sweed k (fun r s => l (h*p)*l (r*q)*l (s*y))) := by
  simp only [lhs,LinearMap.sum_apply,rankOne,LinearMap.compl₁₂_apply,LinearMap.mul_apply',
    conv_apply,sweed,Finset.sum_mul,rf,LinearMap.comp_apply]
  exact Finset.sum_comm

private theorem rhs_apply (l:D H) (h k x y:H) : rhs l h k x y =
    sweed h (fun p q => sweed y (fun r s => l (p*x)*l (q*r)*l (k*s))) := by
  simp only [rhs,LinearMap.sum_apply,rankOne,LinearMap.compl₁₂_apply,LinearMap.mul_apply',
    conv_apply,sweed,Finset.mul_sum,rf,LinearMap.comp_apply,mul_assoc]

private noncomputable def shear (F : B H) (x y : H) : ℂ :=
  sweed x (fun p q => F p (q*y))

private noncomputable def multS (y:H) : H →ₗ[ℂ] H →ₗ[ℂ] H :=
  (((LinearMap.mul ℂ H).compl₂ (HopfAlgebra.antipode ℂ)).compr₂ ((LinearMap.mul ℂ H).flip y))

private theorem unshear (F:B H) (x y:H) :
    sweed x (fun p q => shear F p ((HopfAlgebra.antipode ℂ q)*y)) = F x y := by
  have A := assoc_delta F (multS y) x
  change sweed x (fun a c => sweed a (fun p q => F p ((q*HopfAlgebra.antipode ℂ c)*y))) =
    sweed x (fun p b => sweed b (fun q c => F p ((q*HopfAlgebra.antipode ℂ c)*y))) at A
  simp only [mul_assoc] at A
  change sweed x (fun a c => sweed a (fun p q => F p (q*(HopfAlgebra.antipode ℂ c*y))))=_
  rw [A]
  have B (p b : H) : sweed b (fun q c => F p (q*(HopfAlgebra.antipode ℂ c*y))) =
      Coalgebra.counit (R:=ℂ) b * F p y := by
    have e := HopfAlgebra.sum_mul_antipode_eq_smul (ℛ ℂ b)
    have h := congrArg ((F p).comp ((LinearMap.mul ℂ H).flip y)) e
    simpa only [sweed,LinearMap.comp_apply,map_sum,map_smul,LinearMap.flip_apply,LinearMap.mul_apply',
      Finset.sum_mul,smul_mul_assoc,one_mul,smul_eq_mul,mul_assoc,leftArb,rightArb] using h
  simp_rw [B]
  have E := Coalgebra.sum_tmul_counit_eq (ℛ ℂ x)
  let L := TensorProduct.lift ((LinearMap.lsmul ℂ H).flip)
  have e := congrArg ((F.flip y).comp L) E
  simpa only [sweed,L,LinearMap.comp_apply,map_sum,TensorProduct.lift.tmul,LinearMap.flip_apply,LinearMap.lsmul_apply,LinearMap.smul_apply,map_smul,smul_eq_mul,one_smul,leftArb,rightArb] using e

private theorem swap (x y:H) (F:H→H→H→H→ℂ) :
    sweed x (fun p q => sweed y (fun a b => F p q a b)) =
    sweed y (fun a b => sweed x (fun p q => F p q a b)) := Finset.sum_comm

private theorem swcongr {x:H} {f g:H→H→ℂ} (h : ∀ a b, f a b=g a b) : sweed x f=sweed x g := by
  congr 1; funext a b; exact h a b

private theorem left_factor (x:H) (d:ℂ) (f:H→H→ℂ) :
    sweed x (fun p q => d*f p q) = d*sweed x f := (Finset.mul_sum ..).symm

private theorem right_factor (x:H) (d:ℂ) (f:H→H→ℂ) :
    sweed x (fun p q => f p q*d) = sweed x f*d := (Finset.sum_mul ..).symm

private theorem reassoc (p q r : D H) (x:H) :
    sweed x (fun a c => sweed a (fun i j => p i*q j*r c)) =
    sweed x (fun i b => sweed b (fun j c => p i*q j*r c)) := by
  have E := assoc_delta ((LinearMap.mul ℂ ℂ).comp p) (rankOne q r) x
  simpa only [rankOne,LinearMap.compl₁₂_apply,LinearMap.comp_apply,LinearMap.mul_apply',mul_assoc] using E

private noncomputable def sandwich (l:D H) (a b:H) : D H :=
  (rf l a).comp ((LinearMap.mul ℂ H).flip b)

private theorem shear_left (l:D H) (hi : ∀ a : H, ∑ i ∈ (ℛ ℂ a).index, l i.1 • i.2=l a • (1:H))
    (h k x y:H) : shear (lhs l h k) x y =
      sweed x (fun p b => l (h*p)*l (k*b)*l y) := by
  let f (r s p q c:H) := l (h*p)*l (r*q)*l (s*(c*y))
  have L (a c:H) : lhs l h k a (c*y) = sweed k (fun r s => sweed a (fun p q => f r s p q c)) :=
    (lhs_apply ..).trans (swap ..)
  unfold shear
  simp_rw [L]
  rw [swap]
  have E (r s:H) : sweed x (fun a c => sweed a (fun p q => f r s p q c)) =
      sweed x (fun p b => sweed b (fun q c => f r s p q c)) :=
    reassoc (rf l h) (rf l r) (sandwich l s y) x
  simp_rw [E]
  rw [swap]
  apply swcongr
  intro p b
  let g : D H := l.comp ((LinearMap.mul ℂ H).flip y)
  have PI := product_integral l hi k b g
  change sweed k (fun r s => sweed b (fun q c => l (r*q)*l ((s*c)*y))) = l (k*b)*l (1*y) at PI
  simp only [one_mul,mul_assoc] at PI
  simp only [f,mul_assoc]
  simp_rw [left_factor, PI]

private theorem shear_right (l:D H) (hi : ∀ a : H, ∑ i ∈ (ℛ ℂ a).index, l i.1 • i.2=l a • (1:H))
    (h k x y:H) : shear (rhs l h k) x y =
      sweed x (fun p b => l (h*p)*l (k*b)*l y) := by
  let f (a b r s p q c:H) := l (a*p)*l ((b*q)*r)*l (k*(c*s))
  have R (p d:H) : rhs l h k p (d*y) =
      sweed h (fun a b => sweed y (fun r s => sweed d (fun q c => f a b r s p q c))) := by
    rw [rhs_apply]
    apply swcongr
    intro a b
    have e := prod_delta (rankOne (rf l b) (rf l k)) d y
    change sweed (d*y) (fun q c => l (b*q)*l (k*c)) =
      sweed d (fun q c => sweed y (fun r s => l (b*(q*r))*l (k*(c*s)))) at e
    unfold f
    simp only [mul_assoc]
    simp_rw [left_factor]
    rw [e,swap]
  unfold shear
  simp_rw [R]
  rw [swap]
  have trip (a b:H) : sweed x (fun p d => sweed y (fun r s => sweed d (fun q c => f a b r s p q c))) =
      sweed y (fun r s => sweed x (fun z c => sweed z (fun p q => f a b r s p q c))) := by
    rw [swap]
    apply swcongr
    intro r s
    have E := (reassoc (rf l a) (sandwich l b r) (sandwich l k s) x).symm
    simpa only [rf,sandwich,LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.mul_apply',f,mul_assoc] using E
  simp_rw [trip]
  rw [swap]
  have e1 (r s:H) : sweed h (fun a b => sweed x (fun z c => sweed z (fun p q => f a b r s p q c))) =
      sweed x (fun z c => l (h*z)*l r*l (k*(c*s))) := by
    rw [swap]
    apply swcongr
    intro z c
    let g : D H := l.comp ((LinearMap.mul ℂ H).flip r)
    have pi := product_integral l hi h z g
    change sweed h (fun a b => sweed z (fun p q => l (a*p)*l ((b*q)*r)))= l (h*z)*l (1*r) at pi
    simp only [one_mul] at pi
    simp only [f]
    simp_rw [right_factor,pi]
  simp_rw [e1]
  rw [swap]
  apply swcongr
  intro z c
  have e := integral_scalar l hi y (rf l (k*c))
  change sweed y (fun r s => l r * l ((k*c)*s)) = l y*l ((k*c)*1) at e
  simp only [mul_one,mul_assoc] at e
  simp only [mul_assoc]
  rw [left_factor,e,mul_comm (l y)]

private theorem identity (l:D H) (hi : ∀ a : H, ∑ i ∈ (ℛ ℂ a).index, l i.1 • i.2=l a • (1:H))
    (x y h k:H) : lhs l h k x y=rhs l h k x y := by
  rw [← unshear (lhs l h k) x y,← unshear (rhs l h k) x y]
  apply swcongr
  intro a b
  exact (shear_left l hi h k a _).trans (shear_right l hi h k a _).symm

end HopfIntegralIdentity

theorem OMA.solution : type_of% @OMA.S_mo_484771.main := by
  intro H _ _ _ l hi x y h k
  exact (HopfIntegralIdentity.lhs_apply ..).symm.trans
    ((HopfIntegralIdentity.identity l hi x y h k).trans (HopfIntegralIdentity.rhs_apply ..))
