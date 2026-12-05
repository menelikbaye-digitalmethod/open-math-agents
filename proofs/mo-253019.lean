import OMAStatements.S_mo_253019

/-! Introduce the common parameter u = (1 - x_ℓ^r)/z_ℓ. The first ℓ radicals
become roots of the affine functions 1-z_i*u. Power series at their distinct
branch points provide independent Eisenstein tests. -/
namespace SeparateBranches
open Polynomial
noncomputable section
abbrev PS := PowerSeries ℂ
private abbrev PC := PowerSeries.C (R:=ℂ)
private abbrev PX := (PowerSeries.X : PS)

private theorem binPow (s : ℚ) (n : ℕ) :
    (PowerSeries.binomialSeries ℂ s)^n=PowerSeries.binomialSeries ℂ (n*s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,PowerSeries.binomialSeries_add]

private theorem affineRoot (r : ℕ) (hr : 0<r) (A B : ℂ) (hA : A ≠ 0) :
    ∃ x : PS, x^r=PC A+PC B*PX := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq A hr
  let f := PowerSeries.rescale (B/A)
  have ex : (PowerSeries.binomialSeries ℂ (r:ℚ)⁻¹)^r=1+PX := by
    rw [binPow,mul_inv_cancel₀ (by exact_mod_cast hr.ne')]
    simpa using PowerSeries.binomialSeries_nat (R:=ℚ) (A:=ℂ) 1
  refine ⟨PC c * f (PowerSeries.binomialSeries ℂ (r:ℚ)⁻¹),?_⟩
  rw [mul_pow,←map_pow,←map_pow,hc,ex,map_add,map_one]
  change PC A*(1+PowerSeries.rescale (B/A) PX)=_
  rw [PowerSeries.rescale_X,mul_add,mul_one,←mul_assoc,←map_mul]
  field_simp

private def bin {R : Type*} [CommRing R] (n : ℕ) (a : R) : Polynomial R := X^n-C a

private theorem rootPow {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    AdjoinRoot.root (bin n a)^n = AdjoinRoot.of (bin n a) a := by
  have h := AdjoinRoot.eval₂_root (bin n a)
  change (X^n-C a).eval₂ (AdjoinRoot.of (bin n a)) (AdjoinRoot.root (bin n a))=0 at h
  simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using h

private theorem binEval {R S : Type*} [CommRing R] [CommRing S] (n : ℕ)
    (a : R) (f : R →+* S) (x : S) (h : x^n=f a) : (bin n a).eval₂ f x=0 := by
  simp [bin,h]

private theorem seriesPrime (n : ℕ) (hn : 0<n) (U : PS) (hu : PowerSeries.constantCoeff U ≠ 0) :
    Prime (bin n (U*PX)) := by
  let J : Ideal PS := Ideal.span {PX}
  have jp : J.IsPrime := PowerSeries.span_X_isPrime
  have hm := Polynomial.monic_X_pow_sub_C (U*PX) hn.ne'
  have deg := Polynomial.degree_X_pow_sub_C hn (U*PX)
  apply Irreducible.prime
  apply Polynomial.irreducible_of_eisenstein_criterion (P:=J) jp
  · rw [show (bin n (U*PX)).leadingCoeff=1 from hm.leadingCoeff]
    exact jp.one_notMem
  · intro j hj
    change (j:WithBot ℕ) < (X^n-C (U*PX)).degree at hj
    rw [deg,Nat.cast_lt] at hj
    rcases eq_or_ne j 0 with rfl|e
    · simp [bin,coeff_X_pow,hn.ne,NeZero.ne, J,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    · simp [bin,coeff_X_pow,hj.ne,e,coeff_C]
  · change 0<(X^n-C (U*PX)).degree; rw [deg]; exact_mod_cast hn
  · change (X^n-C (U*PX)).coeff 0 ∉ Ideal.span {PX} ^ 2
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
    intro H
    have e := H 1 (by decide)
    simp [coeff_X_pow,hn.ne,PowerSeries.coeff_one_mul,PowerSeries.coeff_X] at e
    exact hu e
  · exact hm.isPrimitive

private theorem binDomain {R : Type*} [CommRing R] [IsDomain R] (n : ℕ) (hn : 0<n) (a : R)
    (f : R →+* PS) (inj : Function.Injective f) (U : PS)
    (hU : PowerSeries.constantCoeff U ≠ 0) (e : f a=U*PX) : IsDomain (AdjoinRoot (bin n a)) := by
  have hp : Prime ((bin n a).map f) := by simpa [bin,e] using seriesPrime n hn U hU
  have hm : (bin n a).Monic := monic_X_pow_sub_C _ hn.ne'
  apply AdjoinRoot.isDomain_of_prime
  refine ⟨hm.ne_zero,fun h => hp.not_isUnit (h.map (mapRingHom f)),?_⟩
  intro b c h
  have d := Polynomial.map_dvd f h
  rw [Polynomial.map_mul] at d
  exact (hp.dvd_or_dvd d).imp (map_dvd_map f inj hm).mp (map_dvd_map f inj hm).mp

private theorem liftInj {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    {p : Polynomial R} [IsDomain (AdjoinRoot p)] (hm : p.Monic) (f : R →+* S)
    (inj : Function.Injective f) (x : S) (e : p.eval₂ f x=0) :
    Function.Injective (AdjoinRoot.lift f x e) := by
  letI : Module.Finite R (AdjoinRoot p) := hm.finite_adjoinRoot
  letI : Algebra.IsIntegral R (AdjoinRoot p) := Algebra.IsIntegral.of_finite ..
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply Ideal.eq_bot_of_comap_eq_bot (R:=R)
  have H := (RingHom.injective_iff_ker_eq_bot f).mp inj
  convert H using 1
  ext a
  change AdjoinRoot.lift f x e (AdjoinRoot.of p a)=0 ↔ f a=0
  rw [AdjoinRoot.lift_of]

private structure Stage {T : Type} [CommRing T] (n r : ℕ) (z : ℕ→ℂ)
    (cT : ℂ →+* T) (uT : T) (vT : ℕ→T) where
  R : Type
  [ringInst : CommRing R]
  [domInst : IsDomain R]
  coeff : ℂ →+* R
  u : R
  v : ℕ → R
  rel : ∀ i, 1 ≤ i → i ≤ n → v i^r=1-coeff (z i)*u
  g : R →+* T
  gc : ∀ a, g (coeff a)=cT a
  gu : g u=uT
  gv : ∀ i, 1 ≤ i → i ≤ n → g (v i)=vT i
  branch : ∀ t : ℂ, (∀ i, 1 ≤ i → i ≤ n → 1-z i*t ≠ 0) →
    ∃ f : R →+* PS, Function.Injective f ∧ (∀ a, f (coeff a)=PC a) ∧ f u=PC t+PX

private instance {T : Type} [CommRing T] {n r : ℕ} {z : ℕ→ℂ}
    {cT : ℂ →+* T} {uT : T} {vT : ℕ→T} (s : Stage n r z cT uT vT) : CommRing s.R := s.ringInst

private instance {T : Type} [CommRing T] {n r : ℕ} {z : ℕ→ℂ}
    {cT : ℂ →+* T} {uT : T} {vT : ℕ→T} (s : Stage n r z cT uT vT) : IsDomain s.R := s.domInst

private def start {T : Type} [CommRing T] (r : ℕ) (z : ℕ→ℂ)
    (cT : ℂ →+* T) (uT : T) (vT : ℕ→T) : Stage 0 r z cT uT vT where
  R := Polynomial ℂ
  coeff := C
  u := X
  v := fun _ => 0
  rel := by omega
  g := eval₂RingHom cT uT
  gc := by simp
  gu := by simp
  gv := by omega
  branch := by
    intro t _
    refine ⟨Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom t).toRingHom,
        (coe_injective ℂ).comp (taylor_injective t),?_,?_⟩
    · intro a; change ((taylor t (C a) : Polynomial ℂ) : PS)=PC a; simp
    · change ((taylor t X : Polynomial ℂ) : PS)=PC t+PX; simp [add_comm]

private def step {T : Type} [CommRing T] {n r : ℕ} {z : ℕ→ℂ}
    {cT : ℂ →+* T} {uT : T} {vT : ℕ→T} (s : Stage n r z cT uT vT)
    (hr : 0<r) (hn : z (n+1) ≠ 0)
    (distinct : ∀ i, 1 ≤ i → i ≤ n → z i ≠ z (n+1))
    (nextRel : vT (n+1)^r=1-cT (z (n+1))*uT) : Stage (n+1) r z cT uT vT := by
  classical
  apply Classical.choice
  let a := 1-s.coeff (z (n+1))*s.u
  let p := bin r a
  let o := AdjoinRoot.of p
  let x := AdjoinRoot.root p
  have simple (i : ℕ) (hi : 1 ≤ i) (le : i ≤ n) : 1-z i*(z (n+1))⁻¹ ≠ 0 := by
    intro h; apply distinct i hi le
    field_simp [hn] at h; linear_combination -h
  obtain ⟨f,inj,fc,fu⟩ := s.branch _ simple
  have fa : f a=PC (-(z (n+1)))*PX := by
    simp only [a,map_sub,map_one,map_mul,fc,fu,map_neg,mul_add]
    rw [←map_mul,mul_inv_cancel₀ hn,map_one]; ring
  letI : IsDomain (AdjoinRoot p) := binDomain r hr a f inj _ (by simpa using neg_ne_zero.mpr hn) fa
  have rootRel : x^r=o a := rootPow r a
  have eqT : vT (n+1)^r=s.g a := by simpa [a,s.gc,s.gu] using nextRel
  let g := AdjoinRoot.lift s.g (vT (n+1)) (binEval r a s.g _ eqT)
  have go (y : s.R) : g (o y)=s.g y := AdjoinRoot.lift_of ..
  let v (i : ℕ) : AdjoinRoot p := if i=n+1 then x else o (s.v i)
  refine ⟨{
    R := AdjoinRoot p
    coeff := o.comp s.coeff
    u := o s.u
    v := v
    g := g
    gc := ?_
    gu := ?_
    gv := ?_
    rel := ?_
    branch := ?_ }⟩
  · intro i hi le
    by_cases h : i=n+1
    · subst i; simpa [v,a] using rootRel
    · simpa only [v,if_neg h,←map_pow,s.rel i hi (by omega),map_sub,map_one,map_mul,RingHom.comp_apply]
  · intro y; exact (go _).trans (s.gc y)
  · exact (go _).trans s.gu
  · intro i hi le
    by_cases h : i=n+1
    · subst i; simp only [v,if_pos rfl]; exact AdjoinRoot.lift_root (binEval r a s.g _ eqT)
    · simpa only [v,if_neg h,go] using s.gv i hi (by omega)
  · intro t avoid
    obtain ⟨φ,hφ,φc,φu⟩ := s.branch t (fun i hi le => avoid i hi (by omega))
    obtain ⟨y,hy⟩ := affineRoot r hr (1-z (n+1)*t) (-z (n+1)) (avoid _ (by omega) (by omega))
    have eval : y^r=φ a := by
      rw [hy]; simp only [a,map_sub,map_one,map_mul,map_neg,φc,φu]; ring
    let ψ := AdjoinRoot.lift φ y (binEval r a φ _ eval)
    have ψo (k : s.R) : ψ (o k)=φ k := AdjoinRoot.lift_of ..
    exact ⟨ψ,liftInj (p:=p) (monic_X_pow_sub_C _ hr.ne') φ hφ _ _,fun k => (ψo _).trans (φc k),(ψo _).trans φu⟩

private def allStages {T : Type} [CommRing T] (n r : ℕ) (z : ℕ→ℂ)
    (cT : ℂ →+* T) (uT : T) (vT : ℕ→T) (hr : 0<r)
    (nz : ∀ i, 1 ≤ i → i ≤ n → z i ≠ 0)
    (dist : ∀ i j, 1 ≤ i → i<j → j ≤ n → z i ≠ z j)
    (rel : ∀ i, 1 ≤ i → i ≤ n → vT i^r=1-cT (z i)*uT) : Stage n r z cT uT vT := by
  induction n with
  | zero => exact start r z cT uT vT
  | succ n ih =>
    exact step (ih (fun i h l => nz i h (by omega))
      (fun i j h l m => dist i j h l (by omega)) (fun i h l => rel i h (by omega))) hr
      (nz _ (by omega) (by omega)) (fun i hi le => dist i _ hi (by omega) (by omega))
      (rel _ (by omega) (by omega))

private theorem lastBranch {T : Type} [CommRing T] {l r : ℕ} {z : ℕ→ℂ}
    {cT : ℂ →+* T} {uT : T} {vT : ℕ→T} (s : Stage l r z cT uT vT)
    (k : ℕ) (hk : k ≤ l) (hr : 0<r) :
    IsDomain (AdjoinRoot (bin (r+k) (s.u*∏ i ∈ Finset.Icc 1 k, s.v i))) := by
  obtain ⟨f,inj,fc,fu⟩ := s.branch 0 (by simp)
  have f0 : f s.u=PX := by simpa using fu
  let U := ∏ i ∈ Finset.Icc 1 k, f (s.v i)
  have unit : PowerSeries.constantCoeff U ≠ 0 := by
    dsimp [U]; rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
    have H := congrArg (fun t => PowerSeries.constantCoeff (f t)) (s.rel i lo (up.trans hk))
    simp [map_pow,fc,f0] at H
    intro e; simpa [e,zero_pow hr.ne'] using H
  exact binDomain _ (by omega) _ f inj U unit (by simp [U,f0,mul_comm])

end
end SeparateBranches

open OMA.S_mo_253019 SeparateBranches in
theorem OMA.solution : type_of% @OMA.S_mo_253019.main := by
  classical
  intro l r k z hl hr hk hk' nz distinct
  let J := I l r k z
  let T := MvPolynomial (Fin (l+1)) ℂ ⧸ J
  let m := Ideal.Quotient.mk J
  let cT : ℂ →+* T := m.comp MvPolynomial.C
  let vT (i : ℕ) := m (xv l i)
  let uT := cT (z l)⁻¹*(1-vT l^r)
  have nZ := nz l (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have inv : cT (z l)⁻¹ * cT (z l)=1 := by rw [←map_mul,inv_mul_cancel₀ nZ,map_one]
  have qall (i : ℕ) (hi : 1 ≤ i) (le : i ≤ l) : vT i^r=1-cT (z i)*uT := by
    have eq : cT (z l)*vT i^r=cT (z l)-cT (z i)*(1-vT l^r) := by
      rcases le.eq_or_lt with rfl|lt
      · ring
      · have d : q l r z i ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i,⟨hi,lt⟩,rfl⟩)
        have h := (Ideal.Quotient.eq_zero_iff_mem).mpr d
        change m (q l r z i)=0 at h
        simp only [q,map_sub,map_mul,map_pow] at h
        change cT (z l)*vT i^r-cT (z i)*vT l^r-(cT (z l)-cT (z i))=0 at h
        linear_combination h
    dsimp only [uT]
    calc
      _ = cT (z l)⁻¹ * (cT (z l)*vT i^r) := by rw [←mul_assoc,inv,one_mul]
      _ = _ := by rw [eq,mul_sub,inv]; ring
  have pRel : vT 0^(r+k)=uT*∏ i ∈ Finset.Icc 1 k, vT i := by
    have d : p l r k z ∈ J := Ideal.subset_span (Set.mem_insert ..)
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr d
    change m (p l r k z)=0 at h
    simp only [p,map_sub,map_mul,map_pow,map_one,map_prod] at h
    change cT (z l)*vT 0^(r+k)-(∏ i ∈ Finset.Icc 1 k, vT i)*(1-vT l^r)=0 at h
    calc
      _ = cT (z l)⁻¹ * (cT (z l)*vT 0^(r+k)) := by rw [←mul_assoc,inv,one_mul]
      _ = _ := by rw [sub_eq_zero.mp h]; dsimp only [uT]; ring
  let s := allStages l r z cT uT vT (by omega)
    (fun i a b => nz i (Finset.mem_Icc.mpr ⟨a,b⟩))
    (fun i j a b h => distinct _ (Finset.mem_Icc.mpr ⟨a,by omega⟩)
      _ (Finset.mem_Icc.mpr ⟨by omega,h⟩) (by omega)) qall
  let a := s.u*∏ i ∈ Finset.Icc 1 k,s.v i
  let b := bin (r+k) a
  let A := AdjoinRoot b
  letI : IsDomain A := lastBranch s k (by omega) (by omega)
  let o := AdjoinRoot.of b
  let x := AdjoinRoot.root b
  let c := o.comp s.coeff
  let v (i : ℕ) : A := if i=0 then x else o (s.v i)
  have vr (i : ℕ) (hi : 1 ≤ i) (le : i ≤ l) : v i^r=1-c (z i)*o s.u := by
    simp only [v,if_neg (by omega : i ≠ 0),←map_pow,s.rel i hi le,map_sub,map_one,map_mul,c,RingHom.comp_apply]
  have prodv : ∏ i ∈ Finset.Icc 1 k,v i = o (∏ i ∈ Finset.Icc 1 k,s.v i) := by
    rw [map_prod]; apply Finset.prod_congr rfl; intro i hi
    have := (Finset.mem_Icc.mp hi).1
    simp [v,show i ≠ 0 by omega]
  have vx : v 0^(r+k)=o s.u * ∏ i ∈ Finset.Icc 1 k,v i := by
    rw [prodv,←map_mul]; exact rootPow (r+k) a
  have ga : vT 0^(r+k)=s.g a := by
    rw [pRel]; simp only [a,map_mul,s.gu,map_prod]; congr 1
    apply Finset.prod_congr rfl; intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
    exact (s.gv i lo (by omega)).symm
  let g := AdjoinRoot.lift s.g (vT 0) (binEval _ a s.g _ ga)
  have gc (y : ℂ) : g (c y)=cT y := (AdjoinRoot.lift_of ..).trans (s.gc y)
  have gv (i : ℕ) (hi : i ≤ l) : g (v i)=vT i := by
    by_cases h : i=0
    · subst i; exact AdjoinRoot.lift_root _
    · change g (if i=0 then x else o (s.v i))=_
      rw [if_neg h]; exact (AdjoinRoot.lift_of ..).trans (s.gv i (by omega) hi)
  let ev := MvPolynomial.eval₂Hom c (fun j : Fin (l+1) => v j.val)
  have evC (t : ℂ) : ev (MvPolynomial.C t)=c t := by simp [ev]
  have evX (i : ℕ) (hi : i ≤ l) : ev (xv l i)=v i := by
    simp [ev,xv,show i<l+1 by omega]
  have eq : J = RingHom.ker ev := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro f hf; rcases hf with rfl|⟨i,hi,rfl⟩
      · have E : ev (∏ i ∈ Finset.Icc 1 k,xv l i)=∏ i ∈ Finset.Icc 1 k,v i := by
          rw [map_prod]; apply Finset.prod_congr rfl; intro i hi
          have := (Finset.mem_Icc.mp hi).2
          exact evX _ (by omega)
        change ev (p l r k z)=0
        simp only [p,map_sub,map_mul,map_pow,map_one,evC,evX 0 (by omega),evX l le_rfl,E,vx,
          vr l (by omega) le_rfl]; ring
      · change ev (q l r z i)=0
        obtain ⟨lo,up⟩ := hi
        simp only [q,map_sub,map_mul,map_pow,evC,evX i up.le,evX l le_rfl,vr i lo up.le,
                   vr l (by omega) le_rfl]; ring
    · have eq : g.comp ev=m := by
        apply MvPolynomial.ringHom_ext
        · intro y; change g (ev (MvPolynomial.C y))=cT y; rw [evC,gc]
        · intro i
          have hx : xv l i.val=MvPolynomial.X i := by simp [xv,i.isLt]
          change g (ev (MvPolynomial.X i))=_
          rw [←hx,evX i.val (by omega)]; exact gv i.val (by omega)
      intro f hf
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      change m f=0; rw [←eq]; change g (ev f)=0
      rw [show ev f=0 from hf,map_zero]
  change J.IsPrime; rw [eq]; exact RingHom.ker_isPrime _
