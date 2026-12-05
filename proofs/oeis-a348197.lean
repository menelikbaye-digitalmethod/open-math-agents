import OMAStatements.S_oeis_a348197

open PowerSeries Finset OMA.S_oeis_a348197
open scoped PowerSeries
private abbrev PS := PowerSeries ℚ
private noncomputable def catS : PS := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries
private lemma cat_coeff (n : ℕ) : coeff n catS = (catalan n:ℚ) := by simp [catS]
private lemma cat_eq : catS^2*X+1=catS := by
  simpa [catS] using congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
private noncomputable def dyck : PS := X*subst (X^2 : PS) catS
private lemma dyck_eq : dyck=X+X*dyck^2 := by
  have h : HasSubst (X^2:PS) := .X_pow (by decide)
  have e := congrArg (substAlgHom (R:=ℚ) h) cat_eq
  simp only [map_add,map_pow,map_mul,map_one,substAlgHom_X] at e
  simp only [coe_substAlgHom] at e
  change (subst (X^2:PS) catS)^2*X^2+1=subst (X^2:PS) catS at e
  unfold dyck
  linear_combination -X*e
private lemma dyck_coeff (n : ℕ) :
    coeff (n+1) dyck = if 2∣n then (catalan (n/2):ℚ) else 0 := by
  simp [dyck,coeff_succ_X_mul,coeff_subst_X_pow (by decide : 2≠0),cat_coeff]
private noncomputable def geom : PS := (invOneSubPow ℚ 1).val
private noncomputable def tser : PS := X*geom
private lemma sub_t : HasSubst tser := .of_constantCoeff_zero (by change PowerSeries.constantCoeff tser=0; simp [tser])
private lemma t_identity : (1-X)*tser=(X:PS) := by
  have h : geom*(1-X)=1 := by
    change (invOneSubPow ℚ 1).val*(1-X)=1
    have e := (invOneSubPow ℚ 1).val_inv
    rw [invOneSubPow_inv_eq_one_sub_pow,pow_one] at e
    exact e
  unfold tser
  linear_combination X*h
private lemma geom_pow_coeff (m k : ℕ) :
    coeff m (geom^(k+1))= ((k+m).choose k:ℚ) := by
  have eq : (invOneSubPow ℚ 1)^(k+1)=invOneSubPow ℚ (k+1) := by
    simp [invOneSubPow_eq_inv_one_sub_pow]
  change coeff m ((invOneSubPow ℚ 1).val^(k+1))=_
  rw [←Units.val_pow_eq_pow_val,eq,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk]
private lemma t_coeff (n k : ℕ) :
    coeff (n+1) (tser^(k+1))=(n.choose k:ℚ) := by
  simp only [tser,mul_pow,coeff_X_pow_mul']
  split_ifs with hk
  · rw [geom_pow_coeff,show k+(n+1-(k+1))=n by omega]
  · simp [Nat.choose_eq_zero_of_lt (by omega : n<k)]
private lemma subst_dyck_coeff (n : ℕ) :
    coeff (n+1) (subst tser dyck) = (motzkin n:ℚ) := by
  classical
  rw [coeff_subst' sub_t]
  let s := (range (n/2+1)).image (fun j => 2*j+1)
  rw [finsum_eq_sum_of_support_subset _ (s:=s)]
  · rw [Finset.sum_image (by intro x _ y _ e; dsimp at e; omega)]
    unfold motzkin
    push_cast
    apply sum_congr rfl
    intro j _
    rw [dyck_coeff,t_coeff,if_pos (dvd_mul_right 2 j)]
    simp [smul_eq_mul,mul_comm]
  · intro k hk
    change coeff k dyck • coeff (n+1) (tser^k) ≠ 0 at hk
    obtain _|k := k
    · simp [dyck] at hk
    rw [dyck_coeff,t_coeff] at hk
    by_cases he : 2∣k
    · apply mem_image.mpr
      refine ⟨k/2,mem_range.mpr ?_,by omega⟩
      by_contra! lt
      have : n<k := by omega
      simp [Nat.choose_eq_zero_of_lt this] at hk
    · simp [he] at hk
private lemma F_repr : F = (X:PS)+X*subst tser dyck := by
  ext n
  match n with
  | 0 => simp [F]
  | 1 =>
    have e : coeff 0 (subst tser dyck)=0 := by
      rw [coeff_subst' sub_t]
      apply finsum_eq_zero_of_forall_eq_zero
      intro k
      cases k <;> simp [dyck,tser,pow_succ]
    simp [F,coeff_succ_X_mul,e]
  | k+2 => simp [F,coeff_X,coeff_succ_X_mul,subst_dyck_coeff]
private noncomputable def U : PS := F-X
private lemma U_quad : U=X^2+X*U+U^2 := by
  let D := subst tser dyck
  have hD := congrArg (substAlgHom (R:=ℚ) sub_t) dyck_eq
  simp only [map_add,map_mul,map_pow,substAlgHom_X] at hD
  simp only [coe_substAlgHom] at hD
  change D=tser+tser*D^2 at hD
  have u : U=X*D := by simp [U,F_repr,D]
  rw [u]
  linear_combination X*(1-X)*hD + X*(1+D^2)*t_identity

/-- Coefficientwise nonnegativity is used for formal series without an analytic convergence assumption. -/
private def NN (f : PS) := ∀ n, 0≤ coeff n f
private lemma nn_add {f g : PS} (hf : NN f) (hg : NN g) : NN (f+g) :=
  fun n => by rw [map_add]; exact add_nonneg (hf n) (hg n)
private lemma nn_mul {f g : PS} (hf : NN f) (hg : NN g) : NN (f*g) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)
private lemma nn_one : NN 1 := fun n => by rw [coeff_one]; split <;> norm_num
private lemma nn_X : NN X := fun n => by rw [coeff_X]; split <;> norm_num
private lemma nn_pow {f : PS} (hf : NN f) (k : ℕ) : NN (f^k) := by
  induction k with
  | zero => simpa using nn_one
  | succ k ih => rw [pow_succ]; exact nn_mul ih hf
private lemma nn_subst {f g : PS} (hf : NN f) (hg : NN g) (hs : HasSubst g) : NN (subst g f) := by
  intro n
  rw [coeff_subst' hs]
  exact finsum_nonneg fun k => mul_nonneg (hf k) (nn_pow hg k n)
private lemma positive_solution {v w e : PS} (idn : v*(1-w)=e)
    (hw : NN w) (h0 : coeff 0 w=0) (he : NN e) :
    ∀ n, coeff n e ≤ coeff n v := by
  have eq : v=e+v*w := by linear_combination idn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have c := congrArg (coeff n) eq
    rw [map_add,coeff_mul] at c
    have z : 0 ≤ ∑ p ∈ antidiagonal n, coeff p.1 v*coeff p.2 w := by
      apply sum_nonneg
      intro p hp
      have s : p.1+p.2=n := mem_antidiagonal.mp hp
      by_cases hz : p.2=0
      · simp [hz,h0]
      · exact mul_nonneg ((he _).trans (ih p.1 (by omega))) (hw _)
    linarith
private noncomputable def A : PS := X*catS
private lemma aequ : (X:PS)=A-A^2 := by
  unfold A
  linear_combination X*cat_eq
private lemma nA : NN A := nn_mul nn_X (fun n => by rw [cat_coeff]; positivity)
private lemma nF : NN F := by
  intro n
  simp only [F,coeff_mk]
  split_ifs <;> positivity
private lemma nU : NN U := by
  intro n
  rw [U,map_sub,coeff_X]
  cases n with
  | zero => simp [F]
  | succ n =>
    cases n with
    | zero => simp [F]
    | succ n => simp [F]
private lemma u0 : coeff 0 U=0 := by simp [U,F]
private lemma a0 : coeff 0 A=0 := by simp [A]
private lemma f0 : PowerSeries.constantCoeff F=0 := by rw [←coeff_zero_eq_constantCoeff_apply]; simp [F]
private lemma sf : HasSubst F := .of_constantCoeff_zero f0
private noncomputable def H : PS := subst F F
private lemma fquad : F^2-(1+X)*F+X+X^2=0 := by
  have e := U_quad
  unfold U at e
  linear_combination -e
private lemma hquad : H^2-(1+F)*H+F+F^2=0 := by
  have e := congrArg (substAlgHom (R:=ℚ) sf) fquad
  simpa only [map_add,map_sub,map_mul,map_one,map_pow,map_zero,substAlgHom_X,coe_substAlgHom,H] using e
private lemma hu : H-F=subst F U := by
  simp only [H,U,subst_sub sf,subst_X sf]
private lemma Vpos : NN (X*A-U) := by
  let w : PS := X+X*A+U
  have e : (X*A-U)*(1-w)=X*A^4 := by
    have h := U_quad
    unfold w
    rw [aequ] at h ⊢
    linear_combination -h
  have p := positive_solution e (nn_add (nn_add nn_X (nn_mul nn_X nA)) nU)
    (show coeff 0 w=0 by simp [w,U,f0]) (nn_mul nn_X (nn_pow nA 4))
  exact fun n => (nn_mul nn_X (nn_pow nA 4) n).trans (p n)

/-- Eliminate the inner quadratic first. Its residual is exactly the eighth power of A. -/
private noncomputable def dser : PS := (1-A^2)*F-(A-2*A^3)
private lemma d_lower (n : ℕ) : coeff n (A^8) ≤ coeff n dser := by
  let w : PS := X+U+X*A+X*(X+X*A)+A^2*(X*A-U)
  have hw : NN w := nn_add (nn_add (nn_add (nn_add nn_X nU) (nn_mul nn_X nA))
    (nn_mul nn_X (nn_add nn_X (nn_mul nn_X nA)))) (nn_mul (nn_pow nA 2) Vpos)
  have e : dser*(1-w)=A^8 := by
    have e1 := fquad
    unfold dser w U
    rw [aequ] at e1 ⊢
    linear_combination -(1-A^2)^2*e1
  apply positive_solution e hw _ (nn_pow nA 8) n
  simp [w,U,f0,A]
private noncomputable def target : PS := A+A^2
private lemma excess (n : ℕ) : 2*coeff n (A^8) ≤ coeff n (H-target) := by
  let w : PS := (H-F)+target
  have tpos : NN target := nn_add nA (nn_pow nA 2)
  have nHF : NN (H-F) := hu ▸ nn_subst nU nF sf
  have e : (H-target)*(1-w)=dser+dser := by
    have h := hquad
    have f := fquad
    unfold w target dser
    rw [aequ] at f
    linear_combination -h + f
  have nd : NN dser := fun m => (nn_pow nA 8 m).trans (d_lower m)
  have w0 : coeff 0 w=0 := by
    have z : PowerSeries.constantCoeff H=0 := constantCoeff_subst_eq_zero f0 F f0
    simp [w,z,target,A,f0]
  have h := positive_solution e (nn_add nHF tpos) w0 (nn_add nd nd) n
  rw [map_add] at h
  linarith [d_lower n]
private lemma catpos (n : ℕ) : 0<catalan n := by
  by_contra! z
  have e := succ_mul_catalan_eq_centralBinom n
  have c := Nat.centralBinom_pos n
  rw [Nat.eq_zero_of_le_zero z,mul_zero] at e
  omega
private lemma A8pos {n : ℕ} (hn : 7<n) : 0<coeff n (A^8) := by
  rw [A,mul_pow,coeff_X_pow_mul',if_pos (show 8≤n by omega)]
  let m := n-8
  have p : 0<coeff m catS := by rw [cat_coeff]; exact_mod_cast catpos m
  have c0 : PowerSeries.constantCoeff catS=1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, cat_coeff, catalan_zero, Nat.cast_one]
  have c : coeff 0 (catS^7)=1 := by simp [c0]
  have term := single_le_sum (s:=antidiagonal m)
    (f:=fun i : ℕ×ℕ => coeff i.1 (catS^7)*coeff i.2 catS)
    (fun i _ => mul_nonneg (nn_pow (show NN catS by intro k; rw [cat_coeff]; positivity) 7 i.1)
      (by rw [cat_coeff]; positivity))
    (show (0,m)∈antidiagonal m from mem_antidiagonal.mpr (by simp))
  change 0<coeff m (catS^8)
  rw [show (8:ℕ)=7+1 by decide,pow_succ,coeff_mul]
  simpa [c] using lt_of_lt_of_le (show 0<coeff (0,m).1 (catS^7)*coeff (0,m).2 catS by simpa [c] using p) term

theorem OMA.solution : type_of% @OMA.S_oeis_a348197.main := by
  intro n hn
  have low := excess n
  have pos := A8pos hn
  have te : target = A+A-X := by unfold target; linear_combination aequ
  rw [te,map_sub,map_sub,map_add,coeff_X,if_neg (by omega : n≠1)] at low
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rw [A] at pos
  rw [A,coeff_succ_X_mul,cat_coeff] at low
  change 2*(catalan (k+1-1):ℚ) < coeff (k+1) H
  simp only [Nat.add_sub_cancel]
  linarith
