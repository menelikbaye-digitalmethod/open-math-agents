import OMAStatements.S_mo_22276

namespace BasedDeterminants
open Matrix OMA.S_mo_22276

private theorem blkMul {I J K M N P:Type*} [Fintype K] [Fintype M]
    (X:Matrix (I⊕J) (K⊕M) ℂ) (Y:Matrix (K⊕M) (N⊕P) ℂ) :
    X*Y=fromBlocks (X.toBlocks₁₁*Y.toBlocks₁₁+X.toBlocks₁₂*Y.toBlocks₂₁)
    (X.toBlocks₁₁*Y.toBlocks₁₂+X.toBlocks₁₂*Y.toBlocks₂₂)
    (X.toBlocks₂₁*Y.toBlocks₁₁+X.toBlocks₂₂*Y.toBlocks₂₁)
    (X.toBlocks₂₁*Y.toBlocks₁₂+X.toBlocks₂₂*Y.toBlocks₂₂) := by
  simpa only [fromBlocks_toBlocks] using fromBlocks_multiply X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂
    Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂

private theorem detU {r h:ℕ} (X:BasisChange r h) : X.val.det≠0 :=
  isUnit_iff_ne_zero.mp (X.isUnit.map Matrix.detMonoidHom)
private theorem nonvol {r a b:ℕ} (X:BasisChange r a) (Y:BasisChange r b) : volumeRatio X Y≠0 :=
  div_ne_zero (detU X) (detU Y)
private theorem detUinv {r h:ℕ} (X:BasisChange r h) : (X⁻¹).val.det=X.val.det⁻¹ := by
  simp
private theorem vprod {r a b:ℕ} (X Y:BasisChange r a) (U V':BasisChange r b) :
    volumeRatio (X*Y) (U*V')=volumeRatio X U*volumeRatio Y V' := by
  simp [volumeRatio,Matrix.det_mul]; ring

private theorem cannon {r s a b:ℕ} (x:MapAt s r a) (y:MapAt s r b)
    (h:x*standard r a b=standard s a b*y) :
    x.toBlocks₁₁=y.toBlocks₁₁ ∧ x.toBlocks₂₁=0 ∧ y.toBlocks₁₂=0 := by
  rw [blkMul,blkMul,standard,standard] at h
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,
    Matrix.mul_one,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,fromBlocks_inj] at h
  exact ⟨h.1,h.2.2.1,h.2.1.symm⟩

private theorem transact {r s a b:ℕ} {dE:Diff r a b} {dF:Diff s a b}
    (P:Frame dE) (Q:Frame dF) (f:MapAt s r a) (g:MapAt s r b) (h:f*dE=dF*g) :
    change Q.zeroBasis P.zeroBasis f*standard r a b=standard s a b*change Q.oneBasis P.oneBasis g := by
  have E := P.compatible
  have F : (Q.zeroBasis⁻¹).val*dF=standard s a b*(Q.oneBasis⁻¹).val := by
    calc
      _ = (Q.zeroBasis⁻¹).val*(dF*Q.oneBasis.val)*(Q.oneBasis⁻¹).val := by simp [Matrix.mul_assoc]
      _ = _ := by rw [Q.compatible]; simp [←Matrix.mul_assoc]
  dsimp [change]
  calc
    _ = (Q.zeroBasis⁻¹).val*((f*dE)*P.oneBasis.val) := by rw [Matrix.mul_assoc,←E]; simp [Matrix.mul_assoc]
    _ = _ := by rw [h]; simpa [←Matrix.mul_assoc] using congrArg (fun z=>z*g*P.oneBasis.val) F

private theorem compose22 {r s t a b:ℕ} (x₀:MapAt s r a) (x₁:MapAt s r b)
    (y₀:MapAt t s a) (y₁:MapAt t s b)
    (hx:x₀*standard r a b=standard s a b*x₁) (hy:y₀*standard s a b=standard t a b*y₁) :
    (y₀*x₀).toBlocks₂₂=y₀.toBlocks₂₂*x₀.toBlocks₂₂ ∧ (y₁*x₁).toBlocks₂₂=y₁.toBlocks₂₂*x₁.toBlocks₂₂ := by
  obtain ⟨_,_,hx'⟩ := cannon _ _ hx
  obtain ⟨_,hy',_⟩ := cannon _ _ hy
  constructor <;> rw [blkMul,toBlocks_fromBlocks₂₂] <;> simp [hx',hy']

private theorem composeChange {r s t a b c:ℕ} (P:BasisChange r a) (Q:BasisChange s b) (S:BasisChange t c)
    (f:Matrix (V s b) (V r a) ℂ) (g:Matrix (V t c) (V s b) ℂ) :
    change S P (g*f)=change S Q g*change Q P f := by
  simp [change,Matrix.mul_assoc]

private theorem transit {r a b:ℕ} {d:Diff r a b} (P Q:Frame d) :
    let U := (change Q.zeroBasis P.zeroBasis 1).toBlocks₂₂.det
    let V' := (change Q.oneBasis P.oneBasis 1).toBlocks₂₂.det
    U≠0 ∧ V'≠0 ∧ U/V'=volumeRatio P.zeroBasis P.oneBasis/volumeRatio Q.zeroBasis Q.oneBasis := by
  let X := change Q.zeroBasis P.zeroBasis 1
  let Y := change Q.oneBasis P.oneBasis 1
  have compat := transact P Q 1 1 (by simp)
  obtain ⟨same,x0,y0⟩ := cannon _ _ compat
  change X.toBlocks₁₁=Y.toBlocks₁₁ at same
  change X.toBlocks₂₁=0 at x0; change Y.toBlocks₁₂=0 at y0
  have DX : X.det=X.toBlocks₁₁.det*X.toBlocks₂₂.det := by
    calc
      X.det=(fromBlocks X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂).det := by rw [fromBlocks_toBlocks]
      _ = _ := by rw [x0,det_fromBlocks_zero₂₁]
  have DY : Y.det=X.toBlocks₁₁.det*Y.toBlocks₂₂.det := by
    calc
      Y.det=(fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂).det := by rw [fromBlocks_toBlocks]
      _ = _ := by rw [y0,det_fromBlocks_zero₁₂,same]
  have valX : X.det=Q.zeroBasis.val.det⁻¹*P.zeroBasis.val.det := by simp [X,change,detUinv,Matrix.det_mul]
  have valY : Y.det=Q.oneBasis.val.det⁻¹*P.oneBasis.val.det := by simp [Y,change,detUinv,Matrix.det_mul]
  have nx := mul_ne_zero (inv_ne_zero (detU Q.zeroBasis)) (detU P.zeroBasis)
  have ny := mul_ne_zero (inv_ne_zero (detU Q.oneBasis)) (detU P.oneBasis)
  rw [←valX,DX] at nx; rw [←valY,DY] at ny
  obtain ⟨n11,nx'⟩ := mul_ne_zero_iff.mp nx
  obtain ⟨_,ny'⟩ := mul_ne_zero_iff.mp ny
  refine ⟨nx',ny',?_⟩
  change X.toBlocks₂₂.det/Y.toBlocks₂₂.det=_
  calc
    _ = X.det/Y.det := by rw [DX,DY]; field_simp
    _ = _ := by rw [valX,valY]; unfold volumeRatio; field_simp

private theorem useFrame {r s a b:ℕ} {dE:Diff r a b} {dF:Diff s a b}
    (P:Frame dE) (Q:Frame dF) (f:MapAt s r a) (g:MapAt s r b) (h:f*dE=dF*g) (z:ℂ)
    (nx:(change Q.zeroBasis P.zeroBasis f).toBlocks₂₂.det≠0)
    (ny:(change Q.oneBasis P.oneBasis g).toBlocks₂₂.det≠0)
    (eq:z*volumeRatio P.zeroBasis P.oneBasis=volumeRatio Q.zeroBasis Q.oneBasis*
     ((change Q.zeroBasis P.zeroBasis f).toBlocks₂₂.det/(change Q.oneBasis P.oneBasis g).toBlocks₂₂.det)) :
    represents dE dF f g z := by
  refine ⟨⟨P⟩,⟨Q⟩,?_⟩
  intro R S
  let x := (change Q.zeroBasis P.zeroBasis f).toBlocks₂₂.det
  let y := (change Q.oneBasis P.oneBasis g).toBlocks₂₂.det
  let l := (change S.zeroBasis Q.zeroBasis 1).toBlocks₂₂.det
  let m := (change S.oneBasis Q.oneBasis 1).toBlocks₂₂.det
  let i := (change P.zeroBasis R.zeroBasis 1).toBlocks₂₂.det
  let j := (change P.oneBasis R.oneBasis 1).toBlocks₂₂.det
  obtain ⟨hl,hm,hlm⟩ := transit Q S
  obtain ⟨hi,hj,hij⟩ := transit R P
  change l/m=_ at hlm; change i/j=_ at hij
  have I := transact R P 1 1 (by simp); have J := transact Q S 1 1 (by simp)
  have K := transact P Q f g h
  obtain ⟨p0,p1⟩ := compose22 _ _ _ _ K J
  obtain ⟨q0,q1⟩ := compose22 _ _ _ _ I (transact P S f g h)
  have c0 := composeChange P.zeroBasis Q.zeroBasis S.zeroBasis f 1
  have c1 := composeChange P.oneBasis Q.oneBasis S.oneBasis g 1
  have d0 := composeChange R.zeroBasis P.zeroBasis S.zeroBasis 1 f
  have d1 := composeChange R.oneBasis P.oneBasis S.oneBasis 1 g
  simp only [Matrix.one_mul,Matrix.mul_one] at c0 c1 d0 d1
  rw [←c0] at p0; rw [←c1] at p1; rw [←d0,p0] at q0; rw [←d1,p1] at q1
  have A := congrArg Matrix.det q0; have B := congrArg Matrix.det q1
  simp only [Matrix.det_mul] at A B
  change (change S.zeroBasis R.zeroBasis f).toBlocks₂₂.det=l*x*i at A
  change (change S.oneBasis R.oneBasis g).toBlocks₂₂.det=m*y*j at B
  change _≠0 ∧ _≠0 ∧ _
  rw [A,B]
  refine ⟨mul_ne_zero (mul_ne_zero hl nx) hi,mul_ne_zero (mul_ne_zero hm ny) hj,?_⟩
  change z*volumeRatio P.zeroBasis P.oneBasis=volumeRatio Q.zeroBasis Q.oneBasis*(x/y) at eq
  have pr := nonvol P.zeroBasis P.oneBasis
  have ss := nonvol S.zeroBasis S.oneBasis
  calc
    z*volumeRatio R.zeroBasis R.oneBasis=
        z*volumeRatio P.zeroBasis P.oneBasis*(i/j) := by rw [hij]; field_simp
    _ = volumeRatio S.zeroBasis S.oneBasis*(l/m)*(x/y)*(i/j) := by rw [eq,hlm]; field_simp
    _ = _ := by ring

private noncomputable def gauss {r a b:ℕ} (d:Diff r a b) (h:pivot d) : Frame d := by
  let A:=d.toBlocks₁₁; let B:=d.toBlocks₁₂; let C:=d.toBlocks₂₁
  have invL : A⁻¹*A=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.1)
  have invR : A*A⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1)
  let U : BasisChange r a := {
    val := fromBlocks A 0 C 1
    inv := fromBlocks A⁻¹ 0 (-(C*A⁻¹)) 1
    val_inv := by simp [fromBlocks_multiply,invR,fromBlocks_one]
    inv_val := by simp [fromBlocks_multiply,Matrix.neg_mul,Matrix.mul_assoc,invL,fromBlocks_one] }
  let W : BasisChange r b := {
    val := fromBlocks 1 (-(A⁻¹*B)) 0 1
    inv := fromBlocks 1 (A⁻¹*B) 0 1
    val_inv := by simp [fromBlocks_multiply,fromBlocks_one]
    inv_val := by simp [fromBlocks_multiply,fromBlocks_one] }
  refine ⟨U,W,?_⟩
  have e : d=fromBlocks A B C (C*A⁻¹*B) := by
    conv_lhs => rw [←fromBlocks_toBlocks d]
    rw [h.2]
  change (d*(fromBlocks 1 (-(A⁻¹*B)) 0 1:Sq (V r b)) : Diff r a b)=(fromBlocks A 0 C 1:Sq (V r a))*(fromBlocks 1 0 0 0:Diff r a b)
  rw [e]; simp [fromBlocks_multiply,Matrix.mul_neg,←Matrix.mul_assoc,invR]

private theorem gaussVol {r a b:ℕ} (d:Diff r a b) (h:pivot d) :
    volumeRatio (gauss d h).zeroBasis (gauss d h).oneBasis=d.toBlocks₁₁.det := by
  change (fromBlocks d.toBlocks₁₁ (0:Matrix (Fin r) (Fin a) ℂ) d.toBlocks₂₁ 1).det/
    (fromBlocks (1:Sq (Fin r)) (-(d.toBlocks₁₁⁻¹*d.toBlocks₁₂)) (0:Matrix (Fin b) (Fin r) ℂ) 1).det=_
  simp

private theorem gaussMap {r s a b:ℕ} (e:Diff r a b) (f:Diff s a b) (he:pivot e) (hf:pivot f)
    (x:MapAt s r a) (y:MapAt s r b) :
    (change (gauss f hf).zeroBasis (gauss e he).zeroBasis x).toBlocks₂₂=onCoker f x ∧
    (change (gauss f hf).oneBasis (gauss e he).oneBasis y).toBlocks₂₂=onKer e y := by
  constructor
  · change (((fromBlocks f.toBlocks₁₁⁻¹ 0 (-(f.toBlocks₂₁*f.toBlocks₁₁⁻¹)) 1:Sq (V s a))*x:MapAt s r a)*
      (fromBlocks e.toBlocks₁₁ 0 e.toBlocks₂₁ 1:Sq (V r a)) : MapAt s r a).toBlocks₂₂=_
    rw [blkMul,toBlocks_fromBlocks₂₂]; simp only [toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₂,Matrix.mul_zero,Matrix.mul_one,zero_add]
    rw [blkMul,toBlocks_fromBlocks₂₂]; simp [onCoker,Matrix.neg_mul,sub_eq_add_neg,add_comm]
  · change (((fromBlocks 1 (f.toBlocks₁₁⁻¹*f.toBlocks₁₂) 0 1:Sq (V s b))*y:MapAt s r b)*
      (fromBlocks 1 (-(e.toBlocks₁₁⁻¹*e.toBlocks₁₂)) 0 1:Sq (V r b)) : MapAt s r b).toBlocks₂₂=_
    rw [blkMul,toBlocks_fromBlocks₂₂]
    simp only [toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₂,Matrix.mul_one]
    rw [blkMul]; simp [onKer,Matrix.mul_neg,Matrix.mul_assoc,sub_eq_add_neg,add_comm]

private noncomputable def moveFrame {r a b:ℕ} (P:BasisChange r a) (Q:BasisChange r b)
    (d:Diff r a b) (F:Frame (change P Q d)) : Frame d where
  zeroBasis := P*F.zeroBasis
  oneBasis := Q*F.oneBasis
  compatible := by
    have H := congrArg (fun z : Diff r a b => (P.val*z : Diff r a b)) F.compatible
    simpa [change,←Matrix.mul_assoc] using H

private theorem nestedChange {r s a b:ℕ} (P R:BasisChange r b) (Q S:BasisChange s a)
    (f:Matrix (V s a) (V r b) ℂ) :
    change (Q*S) (P*R) f=change S R (change Q P f) := by simp [change,Matrix.mul_assoc]

end BasedDeterminants
open OMA.S_mo_22276 BasedDeterminants Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_22276.main := by
  constructor
  · intro r s a b dE dF x y E₀ E₁ F₀ F₁
    dsimp only
    intro chain he hf hx hy
    let e := change E₀ E₁ dE
    let f := change F₀ F₁ dF
    let P := moveFrame E₀ E₁ dE (gauss e he)
    let Q := moveFrame F₀ F₁ dF (gauss f hf)
    let A:=onCoker f (change F₀ E₀ x)
    let B:=onKer e (change F₁ E₁ y)
    obtain ⟨g0,g1⟩ := gaussMap e f he hf (change F₀ E₀ x) (change F₁ E₁ y)
    have h0 : (change Q.zeroBasis P.zeroBasis x).toBlocks₂₂=A := by
      change (change (_*_) (_*_) x).toBlocks₂₂=A
      rw [nestedChange]; exact g0
    have h1 : (change Q.oneBasis P.oneBasis y).toBlocks₂₂=B := by
      change (change (_*_) (_*_) y).toBlocks₂₂=B
      rw [nestedChange]; exact g1
    apply useFrame P Q x y chain _ (h0 ▸ hx) (h1 ▸ hy)
    rw [h0,h1]
    change _*volumeRatio (E₀*_) (E₁*_)=volumeRatio (F₀*_) (F₁*_)*(A.det/B.det)
    rw [vprod,vprod,gaussVol,gaussVol]
    change ((volumeRatio F₀ F₁/volumeRatio E₀ E₁)*(f.toBlocks₁₁.det/e.toBlocks₁₁.det)*(A.det/B.det))*_=_
    have ne := nonvol E₀ E₁; have de : e.toBlocks₁₁.det≠0 := he.1
    field_simp; ring
  · intro r s t a b dE dF dG f g u v z w h₁ h₂ A B
    obtain ⟨p,⟨Q⟩,A⟩ := A
    obtain ⟨_,q,B⟩ := B
    refine ⟨p,q,?_⟩
    intro P S
    obtain ⟨a0,a1,ea⟩ := A P Q
    obtain ⟨b0,b1,eb⟩ := B Q S
    obtain ⟨C,D⟩ := compose22 _ _ _ _ (transact P Q f g h₁) (transact Q S u v h₂)
    dsimp only
    rw [composeChange P.zeroBasis Q.zeroBasis S.zeroBasis f u,composeChange P.oneBasis Q.oneBasis S.oneBasis g v,C,D,Matrix.det_mul,Matrix.det_mul]
    refine ⟨mul_ne_zero b0 a0,mul_ne_zero b1 a1,?_⟩
    rw [mul_assoc,ea,←mul_assoc,eb]; ring
