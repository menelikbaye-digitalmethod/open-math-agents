import OMAStatements.S_mo_349310

namespace ClosedAdjointSpectra
open OMA.S_mo_349310 Complex
open scoped LinearPMap
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem sh_apply (T:E →ₗ.[ℂ] E) (z:ℂ) (x:T.domain) :
    shifted T z x=T x-z • (x:E) := rfl

private theorem characterize (T:E →ₗ.[ℂ] E) (hd:Dense (T.domain:Set E)) (z:ℂ) (y v:E) :
    (∃ h:y∈T.adjoint.domain,shifted T.adjoint (star z) ⟨y,h⟩=v) ↔
      ∀ x:T.domain,inner ℂ y (shifted T z x)=inner ℂ v (x:E) := by
  constructor
  · rintro ⟨hy,rfl⟩ x
    have hh := LinearPMap.adjoint_isFormalAdjoint hd (⟨y,hy⟩:T.adjoint.domain) x
    simp only [sh_apply,inner_sub_right,inner_sub_left,inner_smul_right,inner_smul_left]
    simpa [hh]
  · intro h
    have hh (x:T.domain) : inner ℂ (v+star z • y) (x:E)=inner ℂ y (T x) := by
      have hh := h x
      simp only [sh_apply,inner_sub_right,inner_smul_right] at hh
      simp [inner_add_left,inner_smul_left]; linear_combination -hh
    have hy := LinearPMap.mem_adjoint_domain_of_exists (T:=T) y ⟨_,hh⟩
    refine ⟨hy,?_⟩
    rw [sh_apply,LinearPMap.adjoint_apply_eq hd _ hh]; simp

private theorem eig (T:E →ₗ.[ℂ] E) (hd:Dense (T.domain:Set E)) (z:ℂ) (y:E) :
    (∃ h:y∈T.adjoint.domain,T.adjoint ⟨y,h⟩=star z • y) ↔
      y∈(LinearMap.range (shifted T z)).orthogonal := by
  rw [Submodule.mem_orthogonal']
  have hh := characterize T hd z y 0
  simp only [sh_apply,sub_eq_zero,inner_zero_left] at hh
  constructor
  · intro hz v hv
    obtain ⟨x,rfl⟩ := hv
    exact hh.mp hz x
  · intro h
    exact hh.mpr (fun x => h _ ⟨x,rfl⟩)

private theorem left_of_right {T S:E →ₗ.[ℂ] E} (form:S.IsFormalAdjoint T)
    (z:ℂ) (R:E→L[ℂ] E) (right:∀ v:E,∃ x:T.domain,x.val=R v ∧ shifted T z x=v)
    (y:S.domain) : R.adjoint (shifted S (star z) y)=y.val := by
  apply ext_inner_right ℂ
  intro v
  obtain ⟨x,hx,hv⟩ := right v
  rw [ContinuousLinearMap.adjoint_inner_left,←hx,←hv]
  simp only [sh_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right]
  simp [form y x]

private theorem resolv (T:E →ₗ.[ℂ] E) (hd:Dense (T.domain:Set E)) (cl:T.IsClosed) (z:ℂ) :
    inverseAt T z ↔ inverseAt T.adjoint (star z) := by
  constructor
  · rintro ⟨R,left,right⟩
    refine ⟨R.adjoint,left_of_right (LinearPMap.adjoint_isFormalAdjoint hd) z R right,?_⟩
    intro v
    have h := (characterize T hd z (R.adjoint v) v).mpr (fun x => by
      rw [ContinuousLinearMap.adjoint_inner_left,left])
    obtain ⟨hy,eq⟩ := h
    exact ⟨⟨_,hy⟩,rfl,eq⟩
  · rintro ⟨R,al,ar⟩
    have left (x:T.domain) : R.adjoint (shifted T z x)=x.val := by
      simpa using left_of_right (LinearPMap.adjoint_isFormalAdjoint hd).symm (star z) R ar x
    let V := LinearMap.range (shifted T z)
    have ort : V.orthogonal=⊥ := by
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨h,eq⟩ := (eig T hd z y).mpr hy
      have hzero : shifted T.adjoint (star z) ⟨y,h⟩=0 := by rw [sh_apply,eq]; simp
      have hleft := al ⟨y,h⟩
      rw [hzero,map_zero] at hleft
      exact hleft.symm
    have gc : (V:Set E)=(fun v:E => (R.adjoint v,v+z • R.adjoint v)) ⁻¹' (T.graph:Set (E×E)) := by
      ext v; constructor
      · rintro ⟨x,rfl⟩
        change (_,_)∈T.graph
        rw [left]
        apply T.mem_graph_iff.mpr
        exact ⟨x,rfl,by rw [sh_apply]; abel⟩
      · intro hv
        obtain ⟨x,hx,hv⟩ := T.mem_graph_iff.mp hv
        refine ⟨x,?_⟩
        change (x:E)=R.adjoint v at hx
        change T x=v+z • R.adjoint v at hv
        rw [sh_apply,hv,hx]; simp
    have closed : IsClosed (V:Set E) := by
      rw [gc]; exact cl.preimage (by fun_prop)
    have Vtop : V=⊤ := by
      have hh := V.orthogonal_orthogonal_eq_closure
      have closeeq : V.topologicalClosure=V := SetLike.ext' closed.closure_eq
      rw [ort,Submodule.bot_orthogonal_eq_top,closeeq] at hh
      exact hh.symm
    refine ⟨R.adjoint,left,?_⟩
    intro v
    have mem : v∈V := Vtop ▸ Submodule.mem_top
    obtain ⟨x,hx⟩ := mem
    exact ⟨x,hx ▸ (left x).symm,hx⟩

private theorem coherent (z:ℂ) : ∃ x:ℕ→ℂ,x 0=1 ∧ sqSeq x ∧ sqSeq (lower x) ∧ ∀ n,lower x n=z*x n := by
  let x (n:ℕ) := z^n/(Real.sqrt n.factorial:ℂ)
  have fpos (n:ℕ) : 0<(n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have nrm (n:ℕ) : ‖x n‖^2=(‖z‖^2)^n/n.factorial := by
    simp [x,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (fpos n).le,←pow_mul,Nat.mul_comm]
  have sum : sqSeq x := (Real.summable_pow_div_factorial (‖z‖^2)).congr (fun n => (nrm n).symm)
  have recu (n:ℕ) : lower x n=z*x n := by
    have rr : Real.sqrt ((n+1).factorial:ℝ)=Real.sqrt (n+1:ℝ)*Real.sqrt n.factorial := by
      rw [Nat.factorial_succ,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]; norm_cast
    have hn : (Real.sqrt (n+1:ℝ):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<(n:ℝ)+1)).ne'
    have hfac : (Real.sqrt n.factorial:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (fpos n)).ne'
    dsimp [lower,x]
    rw [rr,Complex.ofReal_mul,pow_succ]; field_simp
  refine ⟨x,by simp [x],sum,?_,recu⟩
  have mul := (show Summable (fun n => ‖x n‖^2) from sum).mul_left (‖z‖^2)
  exact mul.congr (fun n => by simp [recu,norm_mul,mul_pow])

private theorem no_raise (z:ℂ) (x:ℕ→ℂ) (h:∀ n,raiseOp x n=z*x n) : x=0 := by
  have nz (n:ℕ) : (Real.sqrt (n+1:ℝ):ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<(n:ℝ)+1)).ne'
  funext n
  change x n=0
  by_cases hz:z=0
  · have hh := h (n+1); simp only [raiseOp,hz,zero_mul,mul_eq_zero] at hh
    exact hh.resolve_left (nz n)
  · induction n with
    | zero => exact (mul_eq_zero.mp (h 0).symm).resolve_left hz
    | succ n ih =>
      have hh := h (n+1)
      simp only [raiseOp,ih,mul_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hz

private theorem not_onto (z:ℂ) :
    ¬∃ x:ℕ→ℂ,sqSeq x ∧ ∀ n,raiseOp x n-z*x n=if n=0 then 1 else 0 := by
  rintro ⟨x,hs,h⟩
  have h0 := h 0
  simp only [raiseOp,if_true,zero_sub] at h0
  have hz : z≠0 := by rintro rfl; simp at h0
  have hx0 : x 0≠0 := by intro hh; simp [hh] at h0
  have rel (n:ℕ) : (Real.sqrt (n+1:ℝ):ℂ)*x n=z*x (n+1) := by
    have he := h (n+1); simpa [raiseOp,sub_eq_zero] using he
  have nz (n:ℕ) : x n≠0 := by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      intro e
      have hh := rel n
      rw [e,mul_zero] at hh
      exact (mul_ne_zero (show (Real.sqrt (n+1:ℝ):ℂ)≠0 by
        exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<(n:ℝ)+1)).ne') ih) hh
  obtain ⟨N,hN⟩ := exists_nat_ge (‖z‖^2)
  have step (n:ℕ) (hn:N≤n) : ‖x n‖≤‖x (n+1)‖ := by
    have hh := congrArg norm (rel n)
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
    have hle : ‖z‖≤Real.sqrt (n+1:ℝ) := (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by
      have cast : (N:ℝ)≤n := by exact_mod_cast hn
      linarith)
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz)).mp
    nlinarith [mul_le_mul_of_nonneg_right hle (norm_nonneg (x n))]
  have ev : ∀ᶠ n:ℕ in Filter.atTop,‖x N‖^2≤‖x n‖^2 := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hle : ‖x N‖≤‖x n‖ := by
      induction n,hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ih.trans (step n hn)
    exact pow_le_pow_left₀ (norm_nonneg _) hle _
  have bad := le_of_tendsto_of_tendsto tendsto_const_nhds (show Summable (fun n => ‖x n‖^2) from hs).tendsto_atTop_zero ev
  exact (not_le_of_gt (sq_pos_of_pos (norm_pos_iff.mpr (nz N)))) bad

private theorem generalized (V:Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (b:ℕ→V) (A:V→ₗ[ℂ]V)
    (dense:Dense (Submodule.span ℂ (Set.range b):Set V)) (h0:A (b 0)=0)
    (succ:∀ n,A (b (n+1))=(Real.sqrt (n+1:ℝ):ℂ) • b n)
    (z:ℂ) (F:V→L[ℂ]ℂ) (hf:∀ x,F (A x)=z*F x) : F=0 := by
  have he (n:ℕ) : raiseOp (fun j => F (b j)) n=z*F (b n) := by
    rw [←hf]
    cases n with
    | zero => simp [raiseOp,h0]
    | succ n => simp [raiseOp,succ]
  have zero := no_raise z _ he
  have inKer : Submodule.span ℂ (Set.range b)≤F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩; exact congrFun zero n
  have all := (F.isClosed_ker.closure_subset_iff).mpr (show (Submodule.span ℂ (Set.range b):Set V)⊆(F.ker:Set V) from inKer)
  ext x
  exact all (dense x)

end ClosedAdjointSpectra

open ClosedAdjointSpectra in
theorem OMA.solution : type_of% @OMA.S_mo_349310.main := by
  exact ⟨fun _ _ _ _ T hd z => ⟨eig T hd z,fun hc => resolv T hd hc z⟩,
    fun z => ⟨coherent z,no_raise z,not_onto z⟩,generalized⟩
