import OMAStatements.S_mo_476154

open scoped BigOperators

open OMA.S_mo_476154

private theorem supports {R : Type} [Ring R] (U V : R) :
    relations U V ↔ ∃ P Q : R, P*P=P ∧ Q*Q=Q ∧ Commute P Q ∧
      U^2=P ∧ V^2=Q ∧ P*U=U ∧ U*P=U ∧ Q*V=V ∧ V*Q=V := by
  constructor
  · rintro ⟨hu,hv,h⟩
    have H (X : R) (hx : X^3=X) : X^2*X^2=X^2 ∧ X^2*X=X ∧ X*X^2=X := by
      have h1 : X^2*X = X := by rwa [← pow_succ]
      have h2 : X*X^2 = X := by rwa [← pow_succ']
      refine ⟨?_,h1,h2⟩
      calc
        X^2*X^2 = X^3*X := by noncomm_ring
        _ = X^2 := by rw [hx,pow_two]
    obtain ⟨hP,hPU,hUP⟩ := H U hu
    obtain ⟨hQ,hQV,hVQ⟩ := H V hv
    exact ⟨U^2,V^2,hP,hQ,h,rfl,rfl,hPU,hUP,hQV,hVQ⟩
  · rintro ⟨P,Q,_,_,h,hu,hv,hPU,_,hQV,_⟩
    exact ⟨by rw [pow_succ,hu,hPU],by rw [pow_succ,hv,hQV],hu ▸ hv ▸ h⟩

private theorem select_mul {R : Type} [Ring R] (P : R) (hP : P*P=P) (a b : Bool) :
    selectBlock P a * selectBlock P b = if a=b then selectBlock P a else 0 := by
  cases a <;> cases b <;> simp [selectBlock,sub_mul,mul_sub,hP]

private theorem select_comm {R : Type} [Ring R] (P Q : R) (h : Commute P Q) (a b : Bool) :
    Commute (selectBlock P a) (selectBlock Q b) := by
  cases a <;> cases b <;>
    simp only [selectBlock, Bool.false_eq_true, if_false, if_true]
  · exact (Commute.one_right (1-P)).sub_right ((Commute.one_left Q).sub_left h)
  · exact (Commute.one_left Q).sub_left h
  · exact (Commute.one_right P).sub_right h
  · exact h

private theorem block_product {R : Type} [Ring R] (P Q : R) (hP : P*P=P) (hQ : Q*Q=Q)
    (h : Commute P Q) (i j : BlockIndex) :
    blocks P Q i * blocks P Q j = if i=j then blocks P Q i else 0 := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  unfold blocks
  have H := (select_comm P Q h c b).symm.eq
  calc
    _ = (selectBlock P a * selectBlock P c)*(selectBlock Q b * selectBlock Q d) := by
      rw [← mul_assoc, mul_assoc (selectBlock P a) (selectBlock Q b), H,
        ← mul_assoc (selectBlock P a) (selectBlock P c), mul_assoc]
    _ = _ := by
      simp only [Prod.mk.injEq, select_mul P hP, select_mul Q hQ]
      by_cases h1 : a=c <;> by_cases h2 : b=d <;> simp [h1,h2]

private theorem block_sum {R : Type} [Ring R] (P Q : R) :
    (∑ i : BlockIndex, blocks P Q i) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,blocks,selectBlock,Bool.false_eq_true,if_true,if_false]
  noncomm_ring

private theorem block_data {R : Type} [Ring R] (P Q : R) (hP : P*P=P) (hQ : Q*Q=Q)
    (h : Commute P Q) :
    (∀ i : BlockIndex, blocks P Q i * blocks P Q i = blocks P Q i) ∧
    (∀ i j : BlockIndex, i ≠ j → blocks P Q i * blocks P Q j = 0) ∧
    (∑ i : BlockIndex, blocks P Q i) = 1 ∧
    blocks P Q (true,false)+blocks P Q (true,true)=P ∧
    blocks P Q (false,true)+blocks P Q (true,true)=Q := by
  refine ⟨fun i ↦ by rw [block_product P Q hP hQ h,if_pos rfl],
    fun i j hne ↦ by rw [block_product P Q hP hQ h,if_neg hne],block_sum P Q,?_,?_⟩
  · simp [blocks,selectBlock,mul_sub]
  · simp [blocks,selectBlock,sub_mul]

private theorem zero_block {R : Type} [Ring R] (U V : R) (h : relations U V) :
    let e := blocks (U^2) (V^2) (false,false)
    e*U=0 ∧ U*e=0 ∧ e*V=0 ∧ V*e=0 := by
  have hU₁ : U^2*U=U := by rw [← pow_succ]; exact h.1
  have hU₂ : U*U^2=U := by rw [← pow_succ']; exact h.1
  have hV₁ : V^2*V=V := by rw [← pow_succ]; exact h.2.1
  have hV₂ : V*V^2=V := by rw [← pow_succ']; exact h.2.1
  have E : (1-U^2)*(1-V^2)=(1-V^2)*(1-U^2) := (select_comm _ _ h.2.2 false false).eq
  dsimp [blocks,selectBlock]
  refine ⟨?_,?_,?_,?_⟩
  · rw [E,mul_assoc]
    simp [sub_mul,hU₁]
  · rw [← mul_assoc]
    simp [mul_sub,hU₂]
  · rw [mul_assoc]
    simp [sub_mul,hV₁]
  · rw [E,← mul_assoc]
    simp [mul_sub,hV₂]

variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]

private theorem block_split (P Q : Module.End k E) (hP : P*P=P) (hQ : Q*Q=Q) (h : Commute P Q) :
    ∃ e : E ≃ₗ[k] ((i : BlockIndex) → blockSpace P Q i),
      (∀ x i, (e x i : E) = blocks P Q i x) ∧
      (∀ y, e.symm y = ∑ i, (y i : E)) := by
  obtain ⟨hId,hO,hSum,_,_⟩ := block_data P Q hP hQ h
  let f : E →ₗ[k] ((i : BlockIndex) → blockSpace P Q i) :=
    LinearMap.pi (fun i ↦ (blocks P Q i).rangeRestrict)
  let g (y : (i : BlockIndex) → blockSpace P Q i) : E := ∑ i, (y i : E)
  have hl (x : E) : g (f x)=x := by
    change (∑ i : BlockIndex, blocks P Q i x)=x
    rw [← LinearMap.sum_apply,hSum]
    rfl
  have hr (y : (i : BlockIndex) → blockSpace P Q i) : f (g y)=y := by
    funext i
    apply Subtype.ext
    change blocks P Q i (∑ j, (y j:E)) = (y i:E)
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · obtain ⟨z,hz⟩ := (y i).property
      rw [← hz, ← Module.End.mul_apply, hId i]
    · intro j _ hj
      obtain ⟨z,hz⟩ := (y j).property
      rw [← hz, ← Module.End.mul_apply, hO i j hj.symm]
      rfl
    · simp
  let e : E ≃ₗ[k] ((i : BlockIndex) → blockSpace P Q i) :=
    { f with invFun := g, left_inv := hl, right_inv := hr }
  exact ⟨e,fun _ _ ↦ rfl,fun _ ↦ rfl⟩

private theorem range_fix (P : Module.End k E) (hP : P*P=P) (x : LinearMap.range P) : P (x:E) = x := by
  obtain ⟨z,hz⟩ := x.property
  rw [← hz, ← Module.End.mul_apply,hP]

private theorem involution_data (P : Module.End k E) (hP : P*P=P) :
    (∀ T : Module.End k (LinearMap.range P), T*T=1 →
      (extendInvolution P T)^2 = P ∧
      P*extendInvolution P T = extendInvolution P T ∧
      (extendInvolution P T)*P = extendInvolution P T) ∧
    ∀ U : Module.End k E, U^2=P → P*U=U → U*P=U →
      ∃! T : Module.End k (LinearMap.range P), T*T=1 ∧ extendInvolution P T=U := by
  have fixed (v : LinearMap.range P) : P.rangeRestrict (v:E) = v :=
    Subtype.ext (range_fix P hP v)
  constructor
  · intro T hT
    refine ⟨?_,?_,?_⟩
    · ext x
      rw [pow_two,Module.End.mul_apply]
      change (T (P.rangeRestrict (T (P.rangeRestrict x):E)):E) = P x
      rw [fixed,← Module.End.mul_apply,hT]
      rfl
    · ext x
      exact range_fix P hP (T (P.rangeRestrict x))
    · ext x
      change (T (P.rangeRestrict (P x)):E) = (T (P.rangeRestrict x):E)
      rw [show P.rangeRestrict (P x)=P.rangeRestrict x from fixed (P.rangeRestrict x)]
  · intro U hU hPU hUP
    let T : Module.End k (LinearMap.range P) :=
      P.rangeRestrict.comp (U.comp (LinearMap.range P).subtype)
    have hTx (x : LinearMap.range P) : (T x:E) = U x := by
      change (P*U) (x:E) = U x
      rw [hPU]
    have hTT : T*T=1 := by
      ext x
      change (T (T x):E) = x
      rw [hTx,hTx,← Module.End.mul_apply,← pow_two,hU,range_fix P hP]
    have hExt : extendInvolution P T=U := by
      ext x
      change (T (P.rangeRestrict x):E) = U x
      rw [hTx]
      change (U*P) x = U x
      rw [hUP]
    refine ⟨T,⟨hTT,hExt⟩,?_⟩
    intro T' h'
    ext x
    have H := congrArg (fun S : Module.End k E ↦ S (x:E)) (h'.2.trans hExt.symm)
    change (T' (P.rangeRestrict (x:E)):E) = (T (P.rangeRestrict (x:E)):E) at H
    simpa only [fixed] using H

variable {F : Type} [AddCommGroup F] [Module k F]

private theorem intertwine_one (U : Module.End k E) (U' : Module.End k F) (s : E →ₗ[k] F)
    (hu : U^3=U) (hu' : U'^3=U') :
    (∀ x, s (U x) = U' (s x)) ↔
      (∀ x, s ((U^2) x) = (U'^2) (s x)) ∧
      (∀ x ∈ LinearMap.range (U^2), s (U x) = U' (s x)) := by
  constructor
  · intro h
    exact ⟨fun x ↦ by simp only [pow_two,Module.End.mul_apply,h],fun x _ ↦ h x⟩
  · rintro ⟨hP,h⟩ x
    have h₁ : U ((U^2) x) = U x := by
      change (U*U^2) x = U x
      rw [← pow_succ',hu]
    have h₂ : U' ((U'^2) (s x)) = U' (s x) := by
      change (U'*U'^2) (s x) = U' (s x)
      rw [← pow_succ',hu']
    have H := h ((U^2) x) ⟨x,rfl⟩
    simpa only [h₁,hP,h₂] using H

private theorem algebra_data (k R : Type) [Field k] [Ring R] [Algebra k R] :
    relations (generator k false) (generator k true) ∧
    ∀ U V : R, relations U V ↔
      ∃! f : Presented k →ₐ[k] R, f (generator k false) = U ∧ f (generator k true) = V := by
  let u := FreeAlgebra.ι k false
  let v := FreeAlgebra.ι k true
  let q := RingQuot.mkAlgHom k (presentationRel k)
  have gen : relations (generator k false) (generator k true) := by
    change q u^3=q u ∧ q v^3=q v ∧ Commute (q u^2) (q v^2)
    refine ⟨?_,?_,?_⟩
    · rw [← map_pow]
      exact RingQuot.mkAlgHom_rel k (Or.inl ⟨rfl,rfl⟩)
    · rw [← map_pow]
      exact RingQuot.mkAlgHom_rel k (Or.inr (Or.inl ⟨rfl,rfl⟩))
    · change q u^2*q v^2=q v^2*q u^2
      rw [← map_pow,← map_pow,← map_mul,← map_mul]
      exact RingQuot.mkAlgHom_rel k (Or.inr (Or.inr ⟨rfl,rfl⟩))
  refine ⟨gen,fun U V ↦ ?_⟩
  constructor
  · intro h
    let a : Bool → R := fun b ↦ if b then V else U
    let f := FreeAlgebra.lift k a
    have hu : f u = U := by simp [f,u,a]
    have hv : f v = V := by simp [f,v,a]
    have rel : ∀ ⦃x y⦄, presentationRel k x y → f x=f y := by
      intro x y he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · change f (u^3)=f u
        rw [map_pow,hu,h.1]
      · change f (v^3)=f v
        rw [map_pow,hv,h.2.1]
      · change f (u^2*v^2)=f (v^2*u^2)
        simpa only [map_mul,map_pow,hu,hv] using h.2.2.eq
    let F := RingQuot.liftAlgHom k ⟨f,rel⟩
    have hf (w) : F (q w)=f w := RingQuot.liftAlgHom_mkAlgHom_apply k f rel w
    refine ⟨F,⟨(hf u).trans hu,(hf v).trans hv⟩,?_⟩
    intro G hG
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext b
    cases b
    · exact hG.1.trans ((hf u).trans hu).symm
    · exact hG.2.trans ((hf v).trans hv).symm
  · rintro ⟨f,⟨hu,hv⟩,_⟩
    refine ⟨?_,?_,?_⟩
    · simpa only [map_pow,hu] using congrArg f gen.1
    · simpa only [map_pow,hv] using congrArg f gen.2.1
    · exact (show U^2*V^2=V^2*U^2 by
        simpa only [map_mul,map_pow,hu,hv] using congrArg f gen.2.2.eq)

theorem OMA.solution : type_of% @OMA.S_mo_476154.main := by
  refine ⟨supports,block_data,zero_block,block_split,involution_data,?_,algebra_data⟩
  intro k E F _ _ _ _ _ U V U' V' s h h'
  rw [intertwine_one U U' s h.1 h'.1,intertwine_one V V' s h.2.1 h'.2.1]
  tauto
