import OMAStatements.S_mo_443636

open OMA.S_mo_443636 Matrix Filter Topology
namespace ActiveQuadratic

private abbrev V (n:ℕ) := Fin n→ℝ
variable {n:ℕ} {ι:Type*} [Fintype ι]
private abbrev Fset (R:Matrix ι (Fin n) ℝ) (b:ι→ℝ) := {x:V n | R.mulVec x≤b}
private noncomputable def quad (D:Matrix (Fin n) (Fin n) ℝ) (x:V n) := x ⬝ᵥ D.mulVec x
private theorem cq (D:Matrix (Fin n) (Fin n) ℝ) : Continuous (quad D) := by
  unfold quad Matrix.mulVec dotProduct
  fun_prop
private theorem cobj (D:Matrix (Fin n) (Fin n) ℝ) (c:V n) : Continuous (objective D c) := by
  unfold objective Matrix.mulVec dotProduct
  fun_prop
private theorem qpos {D:Matrix (Fin n) (Fin n) ℝ} (hd:D.PosDef) {x:V n} (hx:x≠0) : 0<quad D x := by
  simpa [quad] using hd.dotProduct_mulVec_pos hx
private theorem qsmul (D:Matrix (Fin n) (Fin n) ℝ) (x:V n) (r:ℝ) :
    quad D (r • x)=r^2*quad D x := by
  simp [quad,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,pow_two,mul_assoc]
private theorem qlower {D:Matrix (Fin n) (Fin n) ℝ} (hd:D.PosDef) :
    ∃ a:ℝ,0<a ∧ ∀ x:V n,a*‖x‖^2≤quad D x := by
  have H : ∃ a:ℝ,0<a ∧ ∀ v:V n,‖v‖=1 → a≤quad D v := by
    by_cases ne:(Metric.sphere (0:V n) 1).Nonempty
    · obtain ⟨v,hv,min⟩ := (isCompact_sphere _ _).exists_isMinOn ne (cq D).continuousOn
      have hh : ‖v‖=1 := by simpa using hv
      refine ⟨quad D v,qpos hd (fun h => by simp [h] at hh),?_⟩
      intro w hw; exact min (by simpa using hw)
    · exact ⟨1,zero_lt_one,fun w hw => (ne ⟨w,by simpa using hw⟩).elim⟩
  obtain ⟨a,ha,H⟩ := H
  refine ⟨a,ha,fun x => ?_⟩
  by_cases hx:x=0
  · simp [hx,quad]
  have hnorm := norm_pos_iff.mpr hx
  let v := ‖x‖⁻¹ • x
  have hv : ‖v‖=1 := by simp [v,norm_smul,abs_of_pos hnorm,hnorm.ne']
  have hvx : ‖x‖ • v=x := smul_inv_smul₀ hnorm.ne' _
  have E := mul_le_mul_of_nonneg_left (H v hv) (sq_nonneg ‖x‖)
  rw [← qsmul,hvx] at E
  simpa [mul_comm] using E

private theorem minimum (R:Matrix ι (Fin n) ℝ) (b:ι→ℝ) {D:Matrix (Fin n) (Fin n) ℝ}
    (hd:D.PosDef) (c:V n) (hne:(Fset R b).Nonempty) :
    ∃ x∈Fset R b,IsMinOn (objective D c) (Fset R b) x := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨a,ha,qa⟩ := qlower hd
  let C := ∑ j,|c j|
  let Q := objective D c u
  let B := max 1 (2*(C+|Q|)/a)
  have hclosed : IsClosed (Fset R b) := by
    change IsClosed {x:V n | ∀ i,R.mulVec x i≤b i}
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le (f:=fun x:V n => R.mulVec x i) (by unfold Matrix.mulVec dotProduct; fun_prop) continuous_const
  apply (cobj D c).continuousOn.exists_isMinOn' hclosed hu
  apply Filter.Eventually.filter_mono inf_le_left
  filter_upwards [(isCompact_closedBall (0:V n) B).compl_mem_cocompact] with x hx
  have hB : B<‖x‖ := by simpa using hx
  have h1 : 1≤‖x‖ := (le_max_left ..).trans hB.le
  have h2 : 2*(C+|Q|)≤‖x‖*a := (div_le_iff₀ ha).mp ((le_max_right ..).trans hB.le)
  have E : |c ⬝ᵥ x|≤C*‖x‖ := by
    unfold dotProduct C
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)))
  have C1 := (neg_abs_le (c ⬝ᵥ x))
  have L := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
  have J := mul_le_mul_of_nonneg_left h1 (abs_nonneg Q)
  change Q≤c ⬝ᵥ x+quad D x/2
  nlinarith [qa x,le_abs_self Q]

private theorem expansion {D:Matrix (Fin n) (Fin n) ℝ} (hd:D.PosDef) (c x d:V n) (s:ℝ) :
    objective D c (x+s • d)=objective D c x+s*((c+D.mulVec x) ⬝ᵥ d)+s^2*quad D d/2 := by
  have hh : D.transpose=D := by ext i j; simpa using congrFun (congrFun hd.1.eq i) j
  have hs := Matrix.dotProduct_transpose_mulVec D x d
  rw [hh] at hs
  unfold objective quad
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [hs,dotProduct_comm (D.mulVec x) d]
  ring

private theorem stationary (R:Matrix ι (Fin n) ℝ) (b:ι→ℝ) {D:Matrix (Fin n) (Fin n) ℝ}
    (hd:D.PosDef) (c x d:V n) (hx:x∈Fset R b) (hm:IsMinOn (objective D c) (Fset R b) x)
    (ht:∀ i,R.mulVec x i=b i → R.mulVec d i=0) :
    (c+D.mulVec x) ⬝ᵥ d=0 := by
  let l := (c+D.mulVec x) ⬝ᵥ d
  let q := quad D d
  have H (i:ι) : ∀ᶠ t:ℝ in 𝓝 0,R.mulVec x i+t*R.mulVec d i≤b i := by
    by_cases h:R.mulVec x i=b i
    · simp [ht i h,h]
    · have hcont : ContinuousAt (fun t:ℝ => R.mulVec x i+t*R.mulVec d i) 0 := by fun_prop
      exact (hcont.eventually_lt_const (by simpa using lt_of_le_of_ne (hx i) h)).mono fun _ hh => hh.le
  let f (t:ℝ) := objective D c x+t*l+t^2*q/2
  have hf : IsLocalMin f 0 := by
    filter_upwards [Filter.eventually_all.mpr H] with t hs
    have hp : x+t • d∈Fset R b := by
      change R.mulVecLin (x+t • d)≤b
      rw [map_add,map_smul]; exact hs
    simpa [f,l,q,expansion hd] using hm hp
  apply hf.hasDerivAt_eq_zero
  have hder := (((hasDerivAt_id (0:ℝ)).mul_const l).const_add (objective D c x)).add
    ((((hasDerivAt_id (0:ℝ)).pow 2).mul_const q).div_const 2)
  change HasDerivAt (fun t:ℝ => objective D c x+t*l+t^2*q/2) l 0
  simp [Function.id_def] at hder
  exact hder

private theorem splitblock {K:Type*} [Field K] {n k:ℕ} (D:Matrix (Fin n) (Fin n) K)
    (B:Matrix (Fin k) (Fin n) K) (z:Fin n ⊕ Fin k→K) (a:Fin n→K) (b:Fin k→K)
    (h:(block D B).mulVec z=Sum.elim a b) :
    D.mulVec (z ∘ Sum.inl)+B.transpose.mulVec (z ∘ Sum.inr)=a ∧ B.mulVec (z ∘ Sum.inl)=b := by
  rw [block,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,add_zero] at h
  exact ⟨funext (fun i => congrFun h (.inl i)),funext (fun j => congrFun h (.inr j))⟩

private theorem kkt_det {k:ℕ} {D:Matrix (Fin n) (Fin n) ℝ} (hd:D.PosDef)
    (B:Matrix (Fin k) (Fin n) ℝ) (hi:LinearIndependent ℝ B) : (block D B).det≠0 := by
  refine ((Matrix.isUnit_iff_isUnit_det _).mp ?_).ne_zero
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (block D B).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hz0 : (block D B).mulVec z=0 := hz
  have E := splitblock D B z 0 0 (by rw [hz0]; funext i; cases i <;> rfl)
  let x := z ∘ Sum.inl; let y := z ∘ Sum.inr
  have e1 : D.mulVec x+B.transpose.mulVec y=0 := E.1
  have e2 : B.mulVec x=0 := E.2
  have e3 := congrArg (fun v => x ⬝ᵥ v) e1
  simp only [dotProduct_add,Matrix.dotProduct_transpose_mulVec,e2,dotProduct_zero,add_zero] at e3
  have hx : x=0 := by by_contra hn; exact (qpos hd hn).ne' e3
  rw [hx,Matrix.mulVec_zero,zero_add,Matrix.mulVec_transpose,Matrix.vecMul_eq_sum] at e1
  have hy : y=0 := funext ((Fintype.linearIndependent_iff.mp hi) y e1)
  funext j
  cases j with
  | inl a => exact congrFun hx a
  | inr b => exact congrFun hy b

private def dotL (d:V n) : V n →ₗ[ℝ] ℝ where
  toFun x := x ⬝ᵥ d
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

private theorem select_rows (R:Matrix ι (Fin n) ℝ) (b:ι→ℝ) (x:V n) :
    ∃ k≤n,∃ f:Fin k→ι,Function.Injective f ∧ LinearIndependent ℝ (R ∘ f) ∧
      (∀ j,R.mulVec x (f j)=b (f j)) ∧
      ∀ d:V n,((R.submatrix f id).mulVec d=0) → ∀ i,R.mulVec x i=b i → R.mulVec d i=0 := by
  classical
  let I := {i:ι // R.mulVec x i=b i}
  let v : I→V n := fun i => R i.val
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ v
  letI : Fintype κ := Fintype.ofInjective a ha
  let k := Fintype.card κ
  let e : Fin k ≃ κ := (Fintype.equivFin κ).symm
  let f (j:Fin k) := (a (e j)).val
  have li : LinearIndependent ℝ (R ∘ f) := hi.comp e e.injective
  refine ⟨k,by simpa [k] using li.fintype_card_le_finrank,f,
    Subtype.val_injective.comp (ha.comp e.injective),li,fun j => (a (e j)).property,?_⟩
  intro d h i hi'
  have sub : Submodule.span ℝ (Set.range (v ∘ a))≤(dotL d).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨u,rfl⟩ := e.surjective j
    exact congrFun h u
  rw [hs] at sub
  exact sub (Submodule.subset_span (Set.mem_range_self (⟨i,hi'⟩:I)))

private theorem unique_min (R:Matrix ι (Fin n) ℝ) (b:ι→ℝ) {D:Matrix (Fin n) (Fin n) ℝ}
    (hd:D.PosDef) (c x:V n) (hx:x∈Fset R b) (hm:IsMinOn (objective D c) (Fset R b) x)
    (y:V n) (hy:y∈Fset R b) (he:objective D c x=objective D c y) : x=y := by
  let d := y-x
  have heq : x+d=y := add_sub_cancel .. 
  have hp : x+(1/2:ℝ) • d∈Fset R b := by
    change R.mulVecLin (x+(1/2:ℝ) • (y-x))≤b
    rw [map_add,map_smul,map_sub]
    intro i
    change R.mulVec x i+1/2*(R.mulVec y i-R.mulVec x i)≤b i
    linarith [hx i,hy i]
  have hmid : objective D c x≤objective D c (x+(1/2:ℝ) • d) := hm hp
  rw [expansion hd] at hmid
  have h1 := expansion hd c x d 1
  rw [one_smul,heq,← he] at h1
  by_contra hn
  have hp := qpos hd (show d≠0 from sub_ne_zero.mpr (Ne.symm hn))
  linarith

private theorem match_min (R:Matrix ι (Fin n) ℝ) (b:ι→ℝ) {D:Matrix (Fin n) (Fin n) ℝ}
    (hd:D.PosDef) (c x:V n) (hx:x∈Fset R b) (hm:IsMinOn (objective D c) (Fset R b) x)
    {k:ℕ} (f:Fin k→ι) (active:∀ j,R.mulVec x (f j)=b (f j))
    (span:∀ d:V n,(R.submatrix f id).mulVec d=0 → ∀ i,R.mulVec x i=b i → R.mulVec d i=0)
    (z:Fin n ⊕ Fin k→ℝ)
    (hz:(block D (R.submatrix f id)).mulVec z=Sum.elim (-c) (b ∘ f)) : z ∘ Sum.inl=x := by
  let B := R.submatrix f id
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  let d := u-x
  obtain ⟨eq₁,eq₂⟩ := splitblock D B z (-c) (b ∘ f) hz
  have Bx : B.mulVec x=b ∘ f := funext active
  have Bd : B.mulVec d=0 := by
    change B.mulVec (u-x)=0
    rw [Matrix.mulVec_sub,eq₂,Bx,sub_self]
  have atx := stationary R b hd c x d hx hm (span d Bd)
  have atm := congrArg (fun w:V n => w ⬝ᵥ d) eq₁
  have vert : B.transpose.mulVec v ⬝ᵥ d=0 := by
    rw [dotProduct_comm,Matrix.dotProduct_transpose_mulVec,Bd,dotProduct_zero]
  change (D.mulVec u+B.transpose.mulVec v) ⬝ᵥ d=(-c) ⬝ᵥ d at atm
  rw [add_dotProduct,vert,add_zero,neg_dotProduct] at atm
  rw [add_dotProduct] at atx
  by_contra hn
  have hp := qpos hd (show d≠0 from sub_ne_zero.mpr hn)
  change 0<d ⬝ᵥ D.mulVec (u-x) at hp
  rw [dotProduct_comm,Matrix.mulVec_sub,sub_dotProduct] at hp
  linarith

end ActiveQuadratic
open ActiveQuadratic

theorem OMA.solution : type_of% @OMA.S_mo_443636.main := by
  classical
  intro K _ φ m n D c A b hd
  let R := rows (A.map φ)
  let r := bound (n:=n) (φ ∘ b)
  let D' := D.map φ
  let c' := φ ∘ c
  constructor
  · intro hn
    obtain ⟨x,hx,hm⟩ := minimum R r hd c' hn
    obtain ⟨k,hk,f,hf,li,act,sp⟩ := select_rows R r x
    let B := (rows A).submatrix f id
    let M := block D B
    let C := R.submatrix f id
    have rowsMap : (rows A).map φ=R := by
      ext i j; cases i <;> simp [R,rows,apply_ite]
    have bm : B.map φ=C := by
      change ((rows A).map φ).submatrix f id=R.submatrix f id
      rw [rowsMap]
    have mm : M.map φ=block D' C := by
      change (Matrix.fromBlocks D B.transpose B 0).map φ=_
      rw [Matrix.fromBlocks_map]
      have ht : B.transpose.map φ=C.transpose := congrArg Matrix.transpose bm
      rw [ht,bm]
      congr 1
      ext; simp
    have hdet : M.det≠0 := by
      intro h
      have hh := φ.map_det M
      change φ M.det=(M.map φ).det at hh
      rw [h,map_zero,mm] at hh
      exact kkt_det hd C li hh.symm
    let a := Sum.elim (-c) (bound b ∘ f)
    let z := M⁻¹.mulVec a
    have hz : M.mulVec z=a := by
      change M.mulVec (M⁻¹.mulVec a)=a
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec]
    have hh : (block D' C).mulVec (φ ∘ z)=Sum.elim (-c') (r ∘ f) := by
      rw [← mm]
      funext i
      rw [← φ.map_mulVec,hz]
      cases i with
      | inl j => exact map_neg φ (c j)
      | inr j =>
        change φ (bound b (f j))=bound (φ ∘ b) (f j)
        cases f j <;> simp [bound]
    have opt := match_min R r hd c' x hx hm f act sp (φ ∘ z) hh
    refine ⟨k,hk,f,hf,hdet,?_⟩
    change (φ ∘ z) ∘ Sum.inl ∈ Fset R r ∧ ∀ y∈Fset R r,
      objective D' c' ((φ ∘ z) ∘ Sum.inl)≤objective D' c' y ∧
      (objective D' c' ((φ ∘ z) ∘ Sum.inl)=objective D' c' y → (φ ∘ z) ∘ Sum.inl=y)
    rw [opt]
    exact ⟨hx,fun y hy => ⟨hm hy,unique_min R r hd c' x hx hm y hy⟩⟩
  · rintro ⟨k,_,f,_,_,hp,_⟩
    exact ⟨_,hp⟩
