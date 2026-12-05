import OMAStatements.S_mo_211323

/-! Base expansion transforms the bounded parametric problem into one about
semilinear sets of digit vectors. A finite Horner comparison eliminates a
multiplication by the parameter at each step. An unbounded linear component
of the optimum graph progresses along a fixed additive direction. On a
common residue class, a single such ray provides a polynomial formula. -/
namespace ParametricOpt
open Set Polynomial Filter
open scoped Pointwise BigOperators
noncomputable section

private abbrev Pred {M : Type*} [AddCommMonoid M] (P : M→Prop) := IsSemilinearSet {x | P x}
private theorem predAnd {M : Type*} [AddCommMonoid M] {P Q : M→Prop}
    (h : Pred P) (k : Pred Q) : Pred fun x => P x ∧ Q x := h.inter k
private theorem predOr {M : Type*} [AddCommMonoid M] {P Q : M→Prop}
    (h : Pred P) (k : Pred Q) : Pred fun x => P x ∨ Q x := h.union k
private theorem predNot {M : Type*} [AddCommMonoid M] [AddMonoid.FG M] {P : M→Prop}
    (h : Pred P) : Pred fun x => ¬P x := h.compl
private theorem predAll {M I : Type*} [AddCommMonoid M] [AddMonoid.FG M] [Finite I]
    {P : I→M→Prop} (h : ∀ i, Pred (P i)) : Pred fun x => ∀ i, P i x := by
  unfold Pred at *
  convert IsSemilinearSet.iInter h using 1; ext x; simp
private theorem predAny {M I : Type*} [AddCommMonoid M] [Finite I]
    {P : I→M→Prop} (h : ∀ i, Pred (P i)) : Pred fun x => ∃ i, P i x := by
  unfold Pred at *
  convert IsSemilinearSet.iUnion h using 1; ext x; simp
private theorem predEx {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {P : M×N→Prop} (h : Pred P) : Pred fun x => ∃ y:N, P (x,y) := by
  unfold Pred at *
  convert h.image (AddMonoidHom.fst M N) using 1; ext x; simp
private theorem substPred {M N : Type*} [AddCommMonoid M] [AddMonoid.FG M] [AddCommMonoid N]
    {P : N→Prop} (f : M→+N) (h : Pred P) : Pred fun x => P (f x) := h.preimage f

private theorem linGe {M : Type*} [AddCommMonoid M] [AddMonoid.FG M]
    (k : ℤ) (f : M→+ℤ) : Pred fun x => k≤f x := by
  have H := (IsSemilinearSet.univ (M:=ℕ)).image Int.ofNatHom
  have S := (IsSemilinearSet.vadd k H).preimage f
  unfold Pred
  convert S using 1; ext x
  simp only [Set.mem_setOf_eq,Set.mem_preimage,Set.mem_vadd_set,Set.mem_image,Set.mem_univ,true_and,
    vadd_eq_add]
  constructor
  · intro h
    exact ⟨(f x-k:ℤ),⟨(f x-k).toNat,Int.toNat_of_nonneg (by omega)⟩,by abel⟩
  · rintro ⟨_,⟨n,rfl⟩,e⟩; change k+(n:ℤ)=f x at e; omega

private def LocalP {M : Type*} [AddCommMonoid M] (D : M→Prop) (P : M→Prop) :=
  ∃ S : M→Prop, Pred S ∧ ∀ x, D x → (S x ↔ P x)

private theorem locFull {M : Type*} [AddCommMonoid M] {D P : M→Prop} (h : Pred P) : LocalP D P :=
  ⟨P,h,fun _ _ => Iff.rfl⟩
private theorem locIff {M : Type*} [AddCommMonoid M] {D P Q : M→Prop}
    (h : LocalP D P) (e : ∀ x,D x→(P x↔Q x)) : LocalP D Q := by
  obtain ⟨S,hS,k⟩ := h; exact ⟨S,hS,fun x hx => (k x hx).trans (e x hx)⟩
private theorem locAnd {M : Type*} [AddCommMonoid M] {D P Q : M→Prop}
    (h : LocalP D P) (k : LocalP D Q) : LocalP D fun x => P x ∧ Q x := by
  obtain ⟨S,hS,e⟩ := h; obtain ⟨T,hT,f⟩ := k
  exact ⟨_,predAnd hS hT,fun x hx => and_congr (e x hx) (f x hx)⟩
private theorem locOr {M : Type*} [AddCommMonoid M] {D P Q : M→Prop}
    (h : LocalP D P) (k : LocalP D Q) : LocalP D fun x => P x ∨ Q x := by
  obtain ⟨S,hS,e⟩ := h; obtain ⟨T,hT,f⟩ := k
  exact ⟨_,predOr hS hT,fun x hx => or_congr (e x hx) (f x hx)⟩
private theorem locNot {M : Type*} [AddCommMonoid M] [AddMonoid.FG M] {D P : M→Prop}
    (h : LocalP D P) : LocalP D fun x => ¬P x := by
  obtain ⟨S,hS,e⟩ := h; exact ⟨_,predNot hS,fun x hx => not_congr (e x hx)⟩
private theorem locAny {M I : Type*} [AddCommMonoid M] [Finite I] {D : M→Prop}
    {P : I→M→Prop} (h : ∀ i, LocalP D (P i)) : LocalP D fun x => ∃ i,P i x := by
  choose S hs e using h
  exact ⟨_,predAny hs,fun x hx => exists_congr fun i => e i x hx⟩
private theorem locAll {M I : Type*} [AddCommMonoid M] [AddMonoid.FG M] [Finite I] {D : M→Prop}
    {P : I→M→Prop} (h : ∀ i, LocalP D (P i)) : LocalP D fun x => ∀ i,P i x := by
  choose S hs e using h
  exact ⟨_,predAll hs,fun x hx => forall_congr' fun i => e i x hx⟩
private theorem locRestrict {M : Type*} [AddCommMonoid M] {D P : M→Prop}
    (hD : Pred D) (h : LocalP D P) : Pred fun x => D x ∧ P x := by
  obtain ⟨S,hS,e⟩ := h; convert predAnd hD hS using 1; ext x
  change (D x ∧ P x) ↔ (D x ∧ S x)
  exact and_congr_right fun hx => (e x hx).symm

private def asInt {M : Type*} [AddCommMonoid M] (f : M→+ℕ) : M→+ℤ := Int.ofNatHom.toAddMonoidHom.comp f
private def affineLin {M I : Type*} [AddCommMonoid M] [Fintype I] (v : I→M→+ℕ)
    (a : I→ℤ) : M→+ℤ := ∑ i,a i • asInt (v i)
private theorem affineLin_apply {M I : Type*} [AddCommMonoid M] [Fintype I] (v : I→M→+ℕ)
    (a : I→ℤ) (x : M) : affineLin v a x=∑ i,a i*(v i x:ℤ) := by
  simp [affineLin,asInt,AddMonoidHom.finset_sum_apply,zsmul_eq_mul]

private def polyVal {M I : Type*} [AddCommMonoid M] [Fintype I] (t : M→+ℕ) (v : I→M→+ℕ)
    (b : ℤ[X]) (a : I→ℤ[X]) (x : M) : ℤ :=
  b.eval (t x:ℤ) + ∑ i,(a i).eval (t x:ℤ)*(v i x:ℤ)

private theorem horner {M I : Type*} [AddCommMonoid M] [Fintype I] (t : M→+ℕ) (v : I→M→+ℕ)
    (b : ℤ[X]) (a : I→ℤ[X]) (x : M) :
    polyVal t v b a x = (t x:ℤ)*polyVal t v b.divX (fun i => (a i).divX) x +
      (b.coeff 0 + affineLin v (fun i => (a i).coeff 0) x) := by
  have E (p : ℤ[X]) : p.eval (t x:ℤ)=(t x:ℤ)*p.divX.eval (t x:ℤ)+p.coeff 0 := by
    simpa [mul_comm] using congrArg (Polynomial.eval (t x:ℤ)) p.divX_mul_X_add.symm
  unfold polyVal; rw [E b,affineLin_apply]
  simp_rw [show ∀ i,(a i).eval (t x:ℤ)*(v i x:ℤ) =
      (t x:ℤ)*((a i).divX.eval (t x:ℤ)*(v i x:ℤ))+(a i).coeff 0*(v i x:ℤ) by
        intro i; rw [E (a i)]; ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]; ring

private theorem boundedAffine {M I : Type*} [AddCommMonoid M] [Fintype I] (t : M→+ℕ) (v : I→M→+ℕ)
    (b : ℤ) (a : I→ℤ) (x : M) (ht : 1≤t x) (hv : ∀ i,v i x≤t x) :
    |b+affineLin v a x|≤(|b|+∑ i,|a i|)*(t x:ℤ) := by
  rw [affineLin_apply,add_mul,Finset.sum_mul]
  calc
    _ ≤ |b| + ∑ i,|a i*(v i x:ℤ)| := (abs_add_le b _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs (fun i => a i*(v i x:ℤ)) Finset.univ) |b|)
    _ ≤ _ := by
      apply add_le_add
      · exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast ht)
      · apply Finset.sum_le_sum; intro i _
        rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv i) (abs_nonneg _)

private theorem polynomialTest {M I : Type*} [AddCommMonoid M] [AddMonoid.FG M] [Fintype I]
    (D : M→Prop) (t : M→+ℕ) (v : I→M→+ℕ)
    (small : ∀ x, D x→1≤t x ∧ ∀ i,v i x≤t x)
    (b : ℤ[X]) (a : I→ℤ[X]) (q : ℤ) : LocalP D fun x => q≤polyVal t v b a x := by
  classical
  suffices H : ∀ (d : ℕ) (b : ℤ[X]) (a : I→ℤ[X]), b.natDegree≤d → (∀ i,(a i).natDegree≤d) →
      ∀ q : ℤ, LocalP D fun x => q≤polyVal t v b a x by
    apply H (b.natDegree+Finset.univ.sup (fun i => (a i).natDegree)) b a (by omega)
    exact fun i => (Finset.le_sup (f:=fun i => (a i).natDegree) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
    intro b a hb ha q
    have B := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hb)
    have A i := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (ha i))
    apply locIff (locFull (linGe (q-b.coeff 0) (affineLin v fun i => (a i).coeff 0)))
    intro x _
    have c0 (p : ℤ[X]) (h : p.natDegree=0) : p.eval (t x:ℤ)=p.coeff 0 := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero h]
      simp
    simp only [polyVal,c0 b (Nat.le_zero.mp hb),fun i => c0 (a i) (Nat.le_zero.mp (ha i)),affineLin_apply]
    omega
  | succ d ih =>
    intro b a hb ha q
    let V := polyVal t v b.divX (fun i => (a i).divX)
    have H (k : ℤ) : LocalP D fun x => k≤V x := ih _ _ (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
      (fun i => by have := ha i; rw [natDegree_divX_eq_natDegree_tsub_one]; omega) k
    let u := affineLin v (fun i => (a i).coeff 0)
    let C : ℤ := |b.coeff 0| + ∑ i,|(a i).coeff 0|
    let K := C+|q|+1
    let S := Finset.Icc (-K) K
    have eqTest (k : ℤ) : LocalP D fun x => V x=k := by
      apply locIff (locAnd (H k) (locNot (H (k+1)))); intros; omega
    have aff (k : ℤ) : LocalP D fun x => q≤k*(t x:ℤ)+b.coeff 0+u x := by
      apply locIff (locFull (linGe (q-b.coeff 0) (k • asInt t+u)))
      intro x _
      change q-b.coeff 0≤k • (t x:ℤ)+u x ↔ _
      simp only [zsmul_eq_mul,Int.cast_id]; omega
    apply locIff (locOr (H (K+1)) (locAny fun k : S => locAnd (eqTest k) (aff k)))
    intro x hx
    have s := small x hx
    have ht : (1:ℤ)≤t x := by exact_mod_cast s.1
    have cpos : 0≤C := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have bound := boundedAffine t v (b.coeff 0) (fun i => (a i).coeff 0) x s.1 s.2
    change |b.coeff 0+u x|≤C*(t x:ℤ) at bound
    obtain ⟨dn,up⟩ := abs_le.mp bound
    have qp := le_abs_self q; have qm := neg_le_abs q
    rw [horner]; change (K+1≤V x ∨ ∃ k:S,V x=k.val ∧ q≤k.val*(t x:ℤ)+b.coeff 0+u x) ↔
      q≤(t x:ℤ)*V x+(b.coeff 0+u x)
    constructor
    · rintro (large|⟨k,e,h⟩)
      · have tmp := mul_le_mul_of_nonneg_left large (show (0:ℤ)≤t x by omega)
        have tmp' := mul_le_mul_of_nonneg_left ht (abs_nonneg q)
        dsimp [K] at tmp; nlinarith
      · rw [e]; linarith only [h, mul_comm (k:ℤ) (t x:ℤ)]
    · intro goal
      by_cases g : K<V x
      · exact Or.inl (by omega)
      · right
        have lower : -K≤V x := by
          by_contra! h
          have tmp := mul_le_mul_of_nonneg_left (show V x≤ -K-1 by omega) (show (0:ℤ)≤t x by omega)
          have tmp' := mul_le_mul_of_nonneg_left ht (abs_nonneg q)
          dsimp [K] at tmp; nlinarith
        exact ⟨⟨V x,Finset.mem_Icc.mpr ⟨lower,by omega⟩⟩,rfl,by linarith only [goal,mul_comm (V x) (t x:ℤ)]⟩

private abbrev Dig (d : ℕ) := Fin d→ℕ
private def value {d : ℕ} (t : ℕ) (u : Dig d) : ℕ := ∑ j,u j*t^(j:ℕ)

private theorem encode {t : ℕ} (ht : 0<t) (d x : ℕ) (hx : x<t^d) :
    ∃ u : Dig d, (∀ j,u j<t) ∧ value t u=x := by
  induction d generalizing x with
  | zero =>
    exact ⟨0,fun j => Fin.elim0 j,by simpa [value,eq_comm] using hx⟩
  | succ d ih =>
    have e : x/t<t^d := (Nat.div_lt_iff_lt_mul ht).mpr (by simpa [pow_succ] using hx)
    obtain ⟨u,hu,eu⟩ := ih _ e
    refine ⟨Fin.cons (x%t) u,Fin.forall_fin_succ.mpr ⟨Nat.mod_lt _ ht,hu⟩,?_⟩
    unfold value; rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.cons_succ,Fin.val_succ,pow_succ,
      ←mul_assoc,←Finset.sum_mul]
    change x%t+value t u*t=x; rw [eu]; exact Nat.mod_add_div' _ _

private theorem linearMove {d : ℕ} {S : Set (ℕ×Dig d)} (h : IsLinearSet S) :
    ∃ (B p : ℕ) (v : Dig d), 0<p ∧
      ∀ a∈S,B≤a.1 → ∀ n : ℕ,(a.1+n*p,fun j => a.2 j+n*v j)∈S := by
  obtain ⟨a,P,_,rfl⟩ := isLinearSet_iff_exists_fg_eq_vadd.mp h
  by_cases H : ∃ p∈P,0<p.1
  · obtain ⟨p,hp,pos⟩ := H
    refine ⟨0,p.1,p.2,pos,?_⟩
    intro x hx _ n
    obtain ⟨b,hb,rfl⟩ := hx
    apply Set.mem_vadd_set.mpr
    refine ⟨b+n•p,P.add_mem hb (P.nsmul_mem hp n),?_⟩
    ext j <;> simp [vadd_eq_add,add_assoc,nsmul_eq_mul]
  · push_neg at H
    refine ⟨a.1+1,1,0,by decide,?_⟩
    rintro x ⟨b,hb,rfl⟩ large
    have := H b hb
    change a.1+1≤a.1+b.1 at large
    omega

private theorem graphQuasi {d : ℕ} (S : Set (ℕ×Dig d)) (h : IsSemilinearSet S)
    (F : ℤ→ℤ) (B : ℕ)
    (existsPt : ∀ t : ℕ, B≤t → ∃ q,(t,q)∈S)
    (correct : ∀ t : ℕ,B≤t → ∀ q,(t,q)∈S → F t=value t q) :
    OMA.S_mo_211323.EventuallyQuasiPolynomial F := by
  classical
  obtain ⟨sets,linear,es⟩ := isSemilinearSet_iff.mp h
  choose b p v pos run using fun s : sets => linearMove (linear _ s.2)
  let N := B + ∑ s : sets,b s + 1
  let P := ∏ s : sets,p s
  have Ppos : 0<P := Finset.prod_pos fun i _ => pos i
  have BP : B≤N*P := by
    have := Nat.le_mul_of_pos_right N Ppos
    dsimp [N] at *; omega
  have bP (s : sets) : b s ≤ N*P := by
    have sum := Finset.single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    have := Nat.le_mul_of_pos_right N Ppos
    dsimp [N] at *; omega
  let start (r : ℕ) := N*P+r
  have startPt (r : ℕ) : ∃ (s : sets) (q : Dig d), (start r,q)∈s.val := by
    obtain ⟨q,hq⟩ := existsPt (start r) (by dsimp [start]; omega)
    rw [es] at hq
    obtain ⟨s,hs,hq⟩ := hq
    exact ⟨⟨s,hs⟩,q,hq⟩
  choose s q member using startPt
  let pol (r : ℕ) : ℝ[X] := ∑ j : Fin d, (C (q r j : ℝ) +
    (X-C (start r:ℝ))*C ((v (s r) j:ℝ)/(p (s r):ℝ)))*X^(j:ℕ)
  refine ⟨P,Ppos,(N*P+P:ℕ),pol,?_⟩
  intro t large ht
  lift t to ℕ using ht.le
  let r := t%P
  let m := t/P-N
  have Nt : N*P+P<t := by exact_mod_cast large
  have Nle : N≤t/P := (Nat.le_div_iff_mul_le Ppos).mpr (by omega)
  have et : t=start r + m*P := by
    have hp := Nat.mod_add_div t P
    dsimp [start,r,m]; rw [Nat.sub_mul]; have H := Nat.mul_le_mul_right P Nle
    rw [mul_comm P (t/P)] at hp; omega
  have dvd : p (s r) ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ (s r))
  let k := m*(P/p (s r))
  have ek : t=start r+k*p (s r) := by
    calc t=start r+m*P := et
         _ = _ := by dsimp only [k]; rw [mul_assoc,Nat.div_mul_cancel dvd]
  let w (j : Fin d) := q r j+k*v (s r) j
  have hw : (t,w)∈S := by
    rw [es]; apply Set.mem_sUnion_of_mem _ (s r).2
    have V := run (s r) (start r,q r) (member r) ((bP _).trans (Nat.le_add_right ..)) k
    change (start r+k*p (s r),w)∈(s r).val at V; rwa [←ek] at V
  have hF := correct t (by omega) w hw
  change (F t : ℝ)=(pol ((↑t % (P:ℤ)).toNat)).eval (t:ℝ)
  rw [←Int.natCast_mod,Int.toNat_natCast,hF]
  change ((value t w:ℕ):ℝ) = (pol r).eval _
  simp only [value,pol,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,eval_finset_sum,eval_mul,eval_add,
    eval_sub,eval_X,eval_C,eval_pow]
  apply Finset.sum_congr rfl; intro j _
  apply congrArg (·*(t:ℝ)^(j:ℕ))
  change ((q r j+k*v (s r) j:ℕ):ℝ)=_
  push_cast
  have E : (t:ℝ)=(start r:ℝ)+(k:ℝ)*(p (s r):ℝ) := by exact_mod_cast ek
  rw [E]; field_simp [Nat.ne_of_gt (pos (s r))]; ring

section Expressions
variable {M I : Type*} [AddCommMonoid M] [AddMonoid.FG M] [Fintype I]
private def Rep (t : M→+ℕ) (v : I→M→+ℕ) (f : M→ℤ) :=
  ∃ (b : ℤ[X]) (a : I→ℤ[X]), ∀ x,f x=polyVal t v b a x
variable {t : M→+ℕ} {v : I→M→+ℕ} {f g : M→ℤ}

private theorem repP (p : ℤ[X]) : Rep t v fun x => p.eval (t x:ℤ) :=
  ⟨p,0,by simp [polyVal]⟩
private theorem repV (i : I) : Rep t v fun x => (v i x:ℤ) := by
  classical
  refine ⟨0,fun j => if i=j then 1 else 0,?_⟩
  intro x; simp [polyVal,apply_ite,ite_mul]
private theorem repAdd (h : Rep t v f) (k : Rep t v g) : Rep t v fun x => f x+g x := by
  obtain ⟨b,a,e⟩ := h; obtain ⟨c,d,l⟩ := k
  exact ⟨b+c,fun i => a i+d i,fun x => by
    change f x+g x=_; rw [e,l]; simp [polyVal,add_mul,Finset.sum_add_distrib]; ring⟩
private theorem repMul (p : ℤ[X]) (h : Rep t v f) : Rep t v fun x => p.eval (t x:ℤ)*f x := by
  obtain ⟨b,a,e⟩ := h
  exact ⟨p*b,fun i => p*a i,fun x => by simp [e,polyVal,mul_add,Finset.mul_sum,mul_assoc]⟩
private theorem repNeg (h : Rep t v f) : Rep t v fun x => -f x := by
  simpa using repMul (-1) h
private theorem repSum {J : Type*} [Fintype J] (f : J→M→ℤ) (h : ∀j,Rep t v (f j)) :
    Rep t v fun x => ∑ j,f j x := by
  classical
  suffices H : ∀ s : Finset J,Rep t v fun x => ∑ j∈s,f j x from H _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (repP (t:=t) (v:=v) 0)
  | insert j s hj ih => simpa [Finset.sum_insert hj] using repAdd (h j) ih
private theorem repLE {D : M→Prop} (small : ∀ x,D x→1≤t x ∧ ∀ i,v i x≤t x)
    (h : Rep t v f) (k : Rep t v g) (q : ℤ) : LocalP D fun x => f x+q≤g x := by
  obtain ⟨b,a,e⟩ := repAdd k (repNeg h)
  apply locIff (polynomialTest D t v small b a q)
  intro x _; rw [←e]; dsimp only; omega
private theorem repEq {D : M→Prop} (small : ∀ x,D x→1≤t x ∧ ∀ i,v i x≤t x)
    (h : Rep t v f) (k : Rep t v g) : LocalP D fun x => f x=g x := by
  simpa [le_antisymm_iff] using locAnd (repLE small h k 0) (repLE small k h 0)

private def coord {J : Type*} (i : J) : (J→ℕ) →+ ℕ where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
private def allDigits {d : ℕ} (u : I→M→+Dig d) (ij : I×Fin d) : M→+ℕ :=
  (coord ij.2).comp (u ij.1)

private theorem repValue {d : ℕ} (u : I→M→+Dig d) (i : I) :
    Rep t (allDigits u) fun x => (value (t x) (u i x):ℤ) := by
  have H (j : Fin d) := repMul (t:=t) (X^(j:ℕ)) (repV (v:=allDigits u) (i,j))
  have K := repSum _ H
  convert K using 1
  funext x; simp [value,allDigits,coord,mul_comm]

private def digOK {d : ℕ} (t : M→+ℕ) (u : I→M→+Dig d) (x : M) :=
  1≤t x ∧ ∀ ij : I×Fin d, allDigits u ij x≤t x
private theorem digSemi {d : ℕ} (t : M→+ℕ) (u : I→M→+Dig d) : Pred (digOK t u) := by
  apply predAnd
  · simpa [asInt] using linGe 1 (asInt t)
  · apply predAll; intro ij
    have H := linGe 0 (asInt t-asInt (allDigits u ij))
    simpa [asInt,sub_nonneg] using H

end Expressions

private def feasibility {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m→ℤ[X])
    (P : Fin n→ℤ[X]) (t : ℤ) (x : Fin n→ℤ) :=
  (∀ i, 0≤x i ∧ x i≤(P i).eval t) ∧ (∀ j,∑ i,(A j i).eval t*x i≤(b j).eval t)
private def cost {n : ℕ} (Q : Fin n→ℤ[X]) (t : ℤ) (x : Fin n→ℤ) :=
  ∑ i,(Q i).eval t*x i

private abbrev Input (n d : ℕ) := (ℕ×Dig d) × (Fin n→Dig d)
private def sel {n d : ℕ} (i : Option (Fin n)) : Input n d →+ Dig d where
  toFun x := match i with | none => x.1.2 | some j => x.2 j
  map_zero' := by cases i <;> rfl
  map_add' _ _ := by cases i <;> rfl
private def timeArg {n d : ℕ} : Input n d →+ ℕ := (AddMonoidHom.fst ..).comp (AddMonoidHom.fst ..)
private def raw {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m→ℤ[X])
    (P Q : Fin n→ℤ[X]) (x : Input n d) : Prop :=
  digOK timeArg sel x ∧
  feasibility A b P x.1.1 (fun i => value x.1.1 (x.2 i)) ∧
  (value x.1.1 x.1.2:ℤ)=cost Q x.1.1 (fun i => value x.1.1 (x.2 i))

private theorem rawSemi {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m→ℤ[X])
    (P Q : Fin n→ℤ[X]) : Pred (raw (d:=d) A b P Q) := by
  let t := timeArg (n:=n) (d:=d); let u := sel (n:=n) (d:=d)
  let D := digOK t u
  let w (i : Fin n) (x : Input n d) := (value x.1.1 (x.2 i):ℤ)
  have ws (i : Fin n) : Rep t (allDigits u) (w i) := repValue u (.some i)
  have wu : Rep t (allDigits u) (fun x : Input n d => (value x.1.1 x.1.2:ℤ)) := repValue u none
  have sumRep (p : Fin n→ℤ[X]) : Rep t (allDigits u) (fun x => ∑ i,(p i).eval (t x:ℤ)*w i x) :=
    repSum _ fun i => repMul (p i) (ws i)
  have sm (x : Input n d) : D x→1≤t x ∧ ∀ i, allDigits u i x≤t x := id
  apply locRestrict (digSemi t u)
  apply locAnd
  · apply locAnd
    · apply locAll; intro i
      apply locAnd
      · simpa [D,w,t,timeArg] using repLE sm (repP 0) (ws i) 0
      · simpa [D,w,t,timeArg] using repLE sm (ws i) (repP (P i)) 0
    · apply locAll; intro j
      simpa [D,w,t,timeArg] using repLE sm (sumRep (A j)) (repP (b j)) 0
  · exact repEq sm wu (sumRep Q)

private def candidate {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m→ℤ[X])
    (P Q : Fin n→ℤ[X]) (x : ℕ×Dig d) :=
  (1≤x.1 ∧ x.2=0) ∨ ∃ w,raw A b P Q (x,w)
private theorem candSemi {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m→ℤ[X])
    (P Q : Fin n→ℤ[X]) : Pred (candidate (d:=d) A b P Q) := by
  apply predOr _ (predEx (rawSemi A b P Q))
  apply predAnd
  · simpa [asInt] using linGe 1 (asInt (AddMonoidHom.fst ℕ (Dig d)))
  · exact (IsSemilinearSet.singleton (0:Dig d)).preimage (AddMonoidHom.snd ℕ (Dig d))

private theorem candSize {m n d : ℕ} {A : Matrix (Fin m) (Fin n) ℤ[X]} {b : Fin m→ℤ[X]}
    {P Q : Fin n→ℤ[X]} {x : ℕ×Dig d} (h : candidate A b P Q x) : 1≤x.1 ∧ ∀ j,x.2 j≤x.1 := by
  rcases h with ⟨h,e⟩|⟨w,H⟩
  · exact ⟨h,by simp [e]⟩
  · exact ⟨H.1.1,fun j => H.1.2 (none,j)⟩

private def opt {d : ℕ} (C : ℕ×Dig d→Prop) (x : ℕ×Dig d) :=
  C x ∧ ¬∃ w, C (x.1,w) ∧ value x.1 x.2<value x.1 w

private theorem optSemi {d : ℕ} {C : ℕ×Dig d→Prop} (hC : Pred C)
    (size : ∀ x, C x → 1≤x.1 ∧ ∀ j,x.2 j≤x.1) : Pred (opt C) := by
  let M := (ℕ×Dig d)×Dig d
  let a := AddMonoidHom.fst (ℕ×Dig d) (Dig d)
  let t := (AddMonoidHom.fst ℕ (Dig d)).comp a
  let f : M→+ℕ×Dig d := t.prod (AddMonoidHom.snd ..)
  let u : Bool→M→+Dig d := fun i => if i then AddMonoidHom.snd .. else (AddMonoidHom.snd ..).comp a
  let D (x : M) := C (a x) ∧ C (f x)
  have dS : Pred D := predAnd (substPred a hC) (substPred f hC)
  have sm (x : M) (hx : D x) : 1≤t x ∧ ∀ i,allDigits u i x≤t x := by
    refine ⟨(size _ hx.1).1,?_⟩
    rintro ⟨i,j⟩
    cases i
    · exact (size _ hx.1).2 j
    · exact (size _ hx.2).2 j
  have big : Pred (fun x : M => D x ∧ value (t x) (a x).2<value (t x) (f x).2) := by
    apply locRestrict dS
    apply locIff (repLE sm (repValue u false) (repValue u true) 1)
    intro x _
    change (value (t x) (a x).2:ℤ)+1≤(value (t x) (f x).2:ℤ) ↔ _
    omega
  convert predAnd hC (predNot (predEx big)) using 1
  ext x
  change (C x ∧ ¬∃ w,C (x.1,w) ∧ _) ↔ (C x ∧ ¬∃ w,(C x ∧ C (x.1,w)) ∧ _)
  constructor
  · rintro ⟨hc,hn⟩; exact ⟨hc,fun ⟨w,hw,lt⟩ => hn ⟨w,hw.2,lt⟩⟩
  · rintro ⟨hc,hn⟩; exact ⟨hc,fun ⟨w,hw,lt⟩ => hn ⟨w,⟨hc,hw⟩,lt⟩⟩

private theorem positiveEval (p : ℤ[X]) (hp : 0<p.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, 0<p.eval (n:ℤ) := by
  let c := Int.castRingHom ℝ
  let q := p.map c
  have hc : 0<q.leadingCoeff := by
    change 0<(p.map c).leadingCoeff
    rw [leadingCoeff_map_of_injective (Int.cast_injective (α:=ℝ))]
    change (0:ℝ)<(p.leadingCoeff:ℝ); exact_mod_cast hp
  have L : ∀ᶠ x : ℝ in atTop,0<q.eval x := by
    by_cases h : 0<q.degree
    · exact (q.tendsto_atTop_of_leadingCoeff_nonneg h hc.le).eventually_gt_atTop 0
    · have eq := eq_C_of_degree_le_zero (not_lt.mp h)
      have deg := natDegree_eq_zero_iff_degree_le_zero.mpr (not_lt.mp h)
      filter_upwards with x
      have hx : q.eval x=q.coeff 0 := by conv_lhs => rw [eq,eval_C]
      rw [hx]; simpa [leadingCoeff,deg] using hc
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually L)] with n hn
  have E : q.eval (n:ℝ)=c (p.eval (n:ℤ)) := by
    simpa [q,c] using (eval_map_apply (f:=c) (p:=p) (n:ℤ))
  rw [E] at hn
  change (0:ℝ)<((p.eval (n:ℤ):ℤ):ℝ) at hn; exact_mod_cast hn

private theorem smallerPow (p : ℤ[X]) (d : ℕ) (h : p.natDegree<d) :
    ∀ᶠ t : ℕ in atTop,p.eval (t:ℤ)<(t:ℤ)^d := by
  have deg : p.degree < (X^d : ℤ[X]).degree := by
    rw [degree_X_pow]; exact degree_le_natDegree.trans_lt (by exact_mod_cast h)
  have hc : 0<(X^d-p).leadingCoeff := by rw [leadingCoeff_sub_of_degree_lt deg]; simp
  filter_upwards [positiveEval _ hc] with t ht
  simpa [sub_pos] using ht

private theorem encodeInt {t d : ℕ} (ht : 0<t) (x : ℤ) (hx : 0≤x) (bound : x<(t:ℤ)^d) :
    ∃ u : Dig d,(∀ j,u j≤t) ∧ (value t u:ℤ)=x := by
  have cast : (x.toNat:ℤ)=x := Int.toNat_of_nonneg hx
  have hn : x.toNat<t^d := by exact_mod_cast (show (x.toNat:ℤ)<(t:ℤ)^d by rwa [cast])
  obtain ⟨u,sm,e⟩ := encode ht d x.toNat hn
  exact ⟨u,fun j => (sm j).le,by rw [e,cast]⟩

private def boundPoly {n : ℕ} (P Q : Fin n→ℤ[X]) := ∑ i,Q i*P i

private theorem best {m n d t : ℕ} (A : Matrix (Fin m) (Fin n) ℤ[X]) (b : Fin m→ℤ[X])
    (P Q : Fin n→ℤ[X]) (ht : 1≤t) (sm : ∀i,(P i).eval (t:ℤ)<(t:ℤ)^d)
    (qpos : ∀i,0<(Q i).eval (t:ℤ)) (bd : (boundPoly P Q).eval (t:ℤ)<(t:ℤ)^d) :
    ∃ y : Dig d,candidate A b P Q (t,y) ∧ (value t y:ℤ)=OMA.S_mo_211323.f A b P Q t ∧
      ∀ w : Dig d, candidate A b P Q (t,w)→value t w≤value t y := by
  classical
  let S : Set ℤ := {v | ∃ x : Fin n→ℤ, feasibility A b P t x ∧ v=cost Q t x}
  have eqF : OMA.S_mo_211323.f A b P Q t=sSup S := by
    unfold OMA.S_mo_211323.f; congr 1; ext v; simp [S,feasibility,cost,and_assoc]
  have bounds (v : ℤ) (h : v∈S) : 0≤v ∧ v≤(boundPoly P Q).eval (t:ℤ) := by
    obtain ⟨x,h,rfl⟩ := h
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (qpos i).le (h.1 i).1
    · simp only [cost,boundPoly,eval_finset_sum,eval_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.1 i).2 (qpos i).le
  have B : BddAbove S := ⟨_,fun x hx => (bounds x hx).2⟩
  have realize (v : ℤ) (h : v∈S) : ∃ y : Dig d,candidate A b P Q (t,y) ∧ (value t y:ℤ)=v := by
    obtain ⟨nonneg,upper⟩ := bounds v h
    obtain ⟨y,hy,ey⟩ := encodeInt (by omega : 0<t) v nonneg (upper.trans_lt bd)
    obtain ⟨x,hx,e⟩ := h
    choose w hw ew using fun i => encodeInt (by omega : 0<t) (x i) (hx.1 i).1 ((hx.1 i).2.trans_lt (sm i))
    refine ⟨y,Or.inr ⟨w,?_,?_,?_⟩,ey⟩
    · refine ⟨ht,?_⟩
      rintro ⟨i,j⟩
      cases i with
      | none => exact hy j
      | some i => exact hw i j
    · simpa only [ew] using hx
    · change (value t y:ℤ)=cost Q t (fun i => (value t (w i):ℤ))
      simpa only [ew,ey] using e
  have classify (w : Dig d) (h : candidate A b P Q (t,w)) : value t w=0 ∨ (value t w:ℤ)∈S := by
    obtain ⟨_,e⟩|⟨u,H⟩ := h
    · left; change w=0 at e; simp [e,value]
    · exact Or.inr ⟨_,H.2.1,H.2.2⟩
  rw [eqF]
  rcases S.eq_empty_or_nonempty with emp|ne
  · have sup : sSup S=0 := by rw [emp,Int.csSup_empty]
    refine ⟨0,Or.inl ⟨ht,rfl⟩,by simp [value,sup],?_⟩
    intro w hw; rcases classify w hw with h|h
    · simp [h]
    · simp [emp] at h
  · have mem := Int.csSup_mem ne B
    obtain ⟨y,hy,e⟩ := realize _ mem
    refine ⟨y,hy,e,?_⟩
    intro w hw
    rcases classify w hw with h|h
    · simp [h]
    · exact_mod_cast (show (value t w:ℤ)≤(value t y:ℤ) by rw [e]; exact le_csSup B h)

end
end ParametricOpt

open ParametricOpt Polynomial Filter in
theorem OMA.solution : type_of% @OMA.S_mo_211323.main := by
  classical
  intro m n A b P Q _ hQ
  let d := (boundPoly P Q).natDegree + Finset.univ.sup (fun i => (P i).natDegree) + 1
  let C := candidate (d:=d) A b P Q
  have small : ∀ᶠ t : ℕ in atTop,∀i,(P i).eval (t:ℤ)<(t:ℤ)^d := by
    apply Filter.eventually_all.mpr; intro i; apply smallerPow
    have := Finset.le_sup (f:=fun i => (P i).natDegree) (Finset.mem_univ i)
    dsimp [d]; omega
  have pos : ∀ᶠ t : ℕ in atTop,∀i,0<(Q i).eval (t:ℤ) :=
    Filter.eventually_all.mpr fun i => positiveEval _ (hQ i)
  have bound := smallerPow (boundPoly P Q) d (by dsimp [d]; omega)
  have H : ∀ᶠ t : ℕ in atTop,∃ y : Dig d,C (t,y) ∧
      (value t y:ℤ)=OMA.S_mo_211323.f A b P Q t ∧ ∀ w : Dig d,C (t,w)→value t w≤value t y := by
    filter_upwards [small,pos,bound,eventually_ge_atTop 1] with t sm po bd ht
    exact best A b P Q ht sm po bd
  obtain ⟨B,H⟩ := eventually_atTop.mp H
  apply graphQuasi {p | opt C p} (optSemi (candSemi A b P Q) (fun _ => candSize)) _ B
  · intro t ht
    obtain ⟨y,hy,_,maximal⟩ := H t ht
    exact ⟨y,hy,fun ⟨w,hw,lt⟩ => (not_lt_of_ge (maximal w hw)) lt⟩
  · intro t ht q hq
    obtain ⟨y,hy,e,maximal⟩ := H t ht
    have le := maximal q hq.1
    have ge : value t y≤value t q := le_of_not_gt fun lt => hq.2 ⟨y,hy,lt⟩
    rw [←e,le_antisymm ge le]
